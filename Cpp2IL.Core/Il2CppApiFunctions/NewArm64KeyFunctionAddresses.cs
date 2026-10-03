using System.Collections.Generic;
using System.Linq;
using Disarm;
using Disarm.InternalDisassembly;
using Cpp2IL.Core.Logging;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Il2CppApiFunctions;

public class NewArm64KeyFunctionAddresses : BaseKeyFunctionAddresses
{
    private List<Arm64Instruction>? _cachedDisassembledBytes;

    private List<Arm64Instruction> DisassembleTextSection()
    {
        if (_cachedDisassembledBytes == null)
        {
            var binary = _appContext.Binary;
            var toDisasm = binary.GetEntirePrimaryExecutableSection();
            _cachedDisassembledBytes = Disassembler.Disassemble(toDisasm, binary.GetVirtualAddressOfPrimaryExecutableSection(), new(true, true, false)).ToList();
        }

        return _cachedDisassembledBytes;
    }

    private HashSet<ulong> CallTargets => field ??=
    [
        .. DisassembleTextSection()
            .Where(i => i.Mnemonic == Arm64Mnemonic.BL)
            .Select(i => i.BranchTarget)
    ];

    private bool IsFunctionStart(List<Arm64Instruction> disassembly, int index)
    {
        if (CallTargets.Contains(disassembly[index].Address))
            return true;

        if (index == 0)
            return true;

        // it's a function start if the previous instruction can't fall through into it
        var previous = disassembly[index - 1];
        return previous.Mnemonic is Arm64Mnemonic.RET or Arm64Mnemonic.RETAA or Arm64Mnemonic.RETAB or Arm64Mnemonic.BR or Arm64Mnemonic.BRK or Arm64Mnemonic.INVALID
               || (previous.Mnemonic == Arm64Mnemonic.B && previous.MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL);
    }

    protected override IEnumerable<ulong> FindAllThunkFunctions(ulong addr, uint maxBytesBack = 0, params ulong[] addressesToIgnore)
    {
        //Disassemble .text
        var disassembly = DisassembleTextSection();

        for (var index = 0; index < disassembly.Count; index++)
        {
            var instruction = disassembly[index];

            // a thunk ends by tail-calling the real function
            if (instruction.Mnemonic != Arm64Mnemonic.B || instruction.MnemonicConditionCode is not (Arm64ConditionCode.NONE or Arm64ConditionCode.AL) || instruction.BranchTarget != addr)
                continue;

            if (addressesToIgnore.Contains(instruction.Address))
                continue;

            // walk back over any setup instructions to the start of the function containing the branch,
            // bailing if it's too far away to be a thunk
            var maxInstructionsBack = (int)(maxBytesBack / 4);
            for (var back = 0; back <= maxInstructionsBack && index - back >= 0; back++)
            {
                if (!IsFunctionStart(disassembly, index - back))
                    continue;

                var start = disassembly[index - back].Address;
                if (!addressesToIgnore.Contains(start))
                    yield return start;

                break;
            }
        }
    }

    protected override ulong FindFirstCallTargetInMethod(ulong methodVa)
    {
        var instructions = NewArm64Utils.GetArm64MethodBodyAtVirtualAddress(_appContext, methodVa, false);
        var call = instructions.FirstOrDefault(i => i.Mnemonic == Arm64Mnemonic.BL);
        return call.Mnemonic == Arm64Mnemonic.BL ? call.BranchTarget : 0;
    }

    protected override ulong GetObjectIsInstFromSystemType()
    {
        Logger.Verbose("\tTrying to use System.Type::IsInstanceOfType to find il2cpp::vm::Object::IsInst...");
        var typeIsInstanceOfType = ReflectionCache.GetType("Type", "System")?.Methods?.FirstOrDefault(m => m.Name == "IsInstanceOfType");
        if (typeIsInstanceOfType == null)
        {
            Logger.VerboseNewline("Type or method not found, aborting.");
            return 0;
        }

        //IsInstanceOfType is a very simple ICall, that looks like this:
        //  Il2CppClass* klass = vm::Class::FromIl2CppType(type->type.type);
        //  return il2cpp::vm::Object::IsInst(obj, klass) != NULL;
        //The last call is to Object::IsInst

        Logger.Verbose($"IsInstanceOfType found at 0x{typeIsInstanceOfType.MethodPointer:X}...");
        // It's a metadata-named method, so the boundary prober knows its real extent; the class-init and metadata-init
        // calls it may also make are already-known key functions and must not be mistaken for IsInst
        var instructions = NewArm64Utils.GetArm64MethodBodyAtVirtualAddress(_appContext, typeIsInstanceOfType.MethodPointer);

        var lastCall = instructions.LastOrDefault(i => i.Mnemonic == Arm64Mnemonic.BL && !IsKeyFunctionAddress(i.BranchTarget)
            && i.BranchTarget != il2cpp_codegen_runtime_class_init && i.BranchTarget != il2cpp_codegen_initialize_runtime_metadata
            && i.BranchTarget != il2cpp_codegen_initialize_method && i.BranchTarget != il2cpp_runtime_class_init_actual);

        if (lastCall.Mnemonic == Arm64Mnemonic.INVALID)
        {
            Logger.VerboseNewline("Method does not match expected signature. Aborting.");
            return 0;
        }

        Logger.VerboseNewline($"Success. IsInst found at 0x{lastCall.BranchTarget:X}");
        return lastCall.BranchTarget;
    }

    protected override ulong FindMemoryBarrier()
    {
        // dmb ish ; ret  - and managed code calls it through a single-branch thunk, which the alias pass picks up
        var disassembly = DisassembleTextSection();
        var first = 0UL;
        for (var index = 0; index + 1 < disassembly.Count; index++)
        {
            // no function-start check: a branch to exactly "dmb; ret" is a barrier call whether or not the pair is
            // also the tail of some larger function
            if (disassembly[index].Mnemonic != Arm64Mnemonic.DMB || disassembly[index + 1].Mnemonic != Arm64Mnemonic.RET)
                continue;

            if (first == 0)
                first = disassembly[index].Address;
            else
                AddThunkAlias(disassembly[index].Address, first); // identical copies in other translation units
        }

        return first;
    }

    protected override ulong FindNullCheck()
    {
        // cbz x0, raise ; ret ; raise: str x30, [sp, #-16]! ; bl <noreturn>
        var noReturn = Cpp2IL.Core.Utils.Arm64FunctionBoundaryProber.GetOrCreate(_appContext).NoReturnTargets;
        var disassembly = DisassembleTextSection();

        for (var index = 0; index + 3 < disassembly.Count; index++)
        {
            var test = disassembly[index];
            if (test.Mnemonic != Arm64Mnemonic.CBZ || test.Op0Reg != Arm64Register.X0 || (ulong)((long)test.Address + test.Op1Imm) != disassembly[index + 2].Address)
                continue;

            if (disassembly[index + 1].Mnemonic != Arm64Mnemonic.RET)
                continue;

            var raise = disassembly[index + 3];
            if (raise.Mnemonic == Arm64Mnemonic.BL && noReturn.Contains(raise.BranchTarget) && IsFunctionStart(disassembly, index))
                return test.Address;
        }

        return 0;
    }

    protected override ulong FindAtomicCompareExchange()
    {
        // mov x8, x0 ; ldaxr x0, [x8] ; cmp x0, x2 ; b.ne ; stlxr w9, x1, [x8] ; cbnz w9 ; ... ; ret
        var disassembly = DisassembleTextSection();

        for (var index = 0; index + 4 < disassembly.Count; index++)
        {
            if (disassembly[index].Mnemonic != Arm64Mnemonic.MOV || disassembly[index + 1].Mnemonic != Arm64Mnemonic.LDAXR)
                continue;

            if (disassembly[index + 2].Mnemonic != Arm64Mnemonic.CMP || disassembly[index + 4].Mnemonic != Arm64Mnemonic.STLXR)
                continue;

            if (disassembly[index + 1].Op0Reg is not (Arm64Register.X0 or Arm64Register.W0) || !IsFunctionStart(disassembly, index))
                continue;

            return disassembly[index].Address;
        }

        return 0;
    }

    protected override void FindThunkAliases()
    {
        // the inline class initializer (Class::Init + exception check) is what most managed bodies actually call
        var catalog = Utils.Arm64RuntimeHelperCatalog.GetOrCreate(_appContext);
        if (catalog.ClassInitInline != 0)
            AddAlias(catalog.ClassInitInline, il2cpp_codegen_runtime_class_init != 0 ? il2cpp_codegen_runtime_class_init : il2cpp_runtime_class_init_actual);
        if (catalog.ClassInit != 0)
            AddAlias(catalog.ClassInit, il2cpp_codegen_runtime_class_init != 0 ? il2cpp_codegen_runtime_class_init : il2cpp_runtime_class_init_actual);

        var disassembly = DisassembleTextSection();
        var known = ResolvedAddresses;

        for (var index = 0; index < disassembly.Count; index++)
        {
            var instruction = disassembly[index];

            if (instruction.Mnemonic != Arm64Mnemonic.B || instruction.MnemonicConditionCode is not (Arm64ConditionCode.NONE or Arm64ConditionCode.AL))
                continue;

            var canonical = CanonicalAddress(instruction.BranchTarget);
            if (!known.Contains(canonical) || !IsFunctionStart(disassembly, index))
                continue;

            AddThunkAlias(instruction.Address, canonical);
        }

        // A guarded wrapper has no unconditional forwarding entry. Its complete
        // CFG must prove that the known initializer is called exactly when the
        // validated runtime layout says there is constructor work remaining.
        if (RuntimeLayoutContract.Get(_appContext)?.Offsets.TryGetValue("Il2CppClass.cctor_finished_or_no_cctor", out var finishedOffset) == true)
        {
            bool KnownInitializer(ulong address)
            {
                var target = CanonicalAddress(address);
                return target != 0 && (il2cpp_codegen_runtime_class_init != 0 && target == CanonicalAddress(il2cpp_codegen_runtime_class_init)
                    || il2cpp_runtime_class_init_actual != 0 && target == CanonicalAddress(il2cpp_runtime_class_init_actual));
            }
            for (var index = 0; index + 3 < disassembly.Count; index++)
            {
                if (disassembly[index].Mnemonic != Arm64Mnemonic.LDR || !IsFunctionStart(disassembly, index)) continue;
                var target = Arm64GuardedClassInit.Target(disassembly[index], disassembly[index + 1], disassembly[index + 2], disassembly[index + 3],
                    finishedOffset, KnownInitializer);
                if (target != 0) AddThunkAlias(disassembly[index].Address, CanonicalAddress(target));
            }
        }
    }

    protected override ulong GetObjectIsInstFromCastPattern()
    {
        // bl X ; cbz/cbnz x0 ... ; bl <noreturn>   within a few instructions: X is IsInst and the noreturn is the raiser
        var noReturn = Cpp2IL.Core.Utils.Arm64FunctionBoundaryProber.GetOrCreate(_appContext).NoReturnTargets;
        if (noReturn.Count == 0)
            return 0;

        var disassembly = DisassembleTextSection();
        var counts = new Dictionary<ulong, int>();

        for (var i = 0; i + 1 < disassembly.Count; i++)
        {
            var call = disassembly[i];
            if (call.Mnemonic != Arm64Mnemonic.BL)
                continue;

            var test = disassembly[i + 1];
            if (test.Mnemonic is not (Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ) || test.Op0Reg is not (Arm64Register.X0 or Arm64Register.W0))
                continue;

            var raises = false;
            for (var j = i + 2; j < disassembly.Count && j <= i + 8; j++)
            {
                var insn = disassembly[j];
                if (insn.Mnemonic == Arm64Mnemonic.BL && noReturn.Contains(insn.BranchTarget))
                {
                    raises = true;
                    break;
                }
            }

            if (raises)
                counts[call.BranchTarget] = counts.GetValueOrDefault(call.BranchTarget) + 1;
        }

        if (counts.Count == 0)
            return 0;

        var best = counts.MaxBy(kv => kv.Value);
        Logger.VerboseNewline($"\tIsInst by castclass pattern: 0x{best.Key:X} ({best.Value} sites)");
        return best.Value >= 10 ? best.Key : 0;
    }

    protected override ulong FindFunctionThisIsAThunkOf(ulong thunkPtr, bool prioritiseCall = false)
    {
        var instructions = NewArm64Utils.GetArm64MethodBodyAtVirtualAddress(_appContext, thunkPtr, false);

        var target = prioritiseCall ? Arm64Mnemonic.BL : Arm64Mnemonic.B;
        var matchingCall = instructions.FirstOrDefault(i => i.Mnemonic == target);

        if (matchingCall.Mnemonic == Arm64Mnemonic.INVALID)
        {
            target = target == Arm64Mnemonic.BL ? Arm64Mnemonic.B : Arm64Mnemonic.BL;
            matchingCall = instructions.FirstOrDefault(i => i.Mnemonic == target);
        }

        return matchingCall.Mnemonic != Arm64Mnemonic.INVALID ? matchingCall.BranchTarget : 0;
    }

    protected override int GetCallerCount(ulong toWhere)
    {
        //Disassemble .text
        var disassembly = DisassembleTextSection();

        //Find all jumps to the target address
        return disassembly.Count(i => i.Mnemonic is Arm64Mnemonic.B or Arm64Mnemonic.BL && i.BranchTarget == toWhere);
    }
}
