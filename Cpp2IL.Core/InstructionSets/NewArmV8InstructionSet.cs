using System;
using System.Collections.Generic;
using System.Linq;
using Disarm;
using Cpp2IL.Core.Api;
using Cpp2IL.Core.Il2CppApiFunctions;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.InstructionSets;

public class NewArmV8InstructionSet : Cpp2IlInstructionSet
{
    [ThreadStatic]
    private static Dictionary<string, ulong>? adrpOffsets;

    private static readonly Arm64CallingConventionResolver CallingConventions = new();

    public override BaseCallingConventionResolver CallingConventionResolver => CallingConventions;

    private static Immediate Imm(long value) => new(value);
    private static Immediate Imm(ulong value) => new(unchecked((long)value));

    // While an outlined callee is being inlined: its clobbered callee-saved registers get fresh names (the caller's
    // values live on in the originals, as the stripped prologue/epilogue would have restored them), and its returns
    // become jumps to the continuation after the call.
    [ThreadStatic] private static Dictionary<int, string>? _inlineRenames;
    [ThreadStatic] private static ulong? _inlineReturnTarget;
    [ThreadStatic] private static int _inlineDepth;
    // the inlined callee's sp relative to the caller's (its stripped prologue moved sp down by this much)
    [ThreadStatic] private static long _inlineSpBias;
    // the inlined body's extent: a branch that stays inside it is a jump, not a tail call out of the caller
    [ThreadStatic] private static ulong _inlineBodyStart;
    [ThreadStatic] private static ulong _inlineBodyEnd;

    private static bool IsOutsideCurrentCode(ulong target, MethodAnalysisContext context) =>
        _inlineDepth > 0
            ? target < _inlineBodyStart || target >= _inlineBodyEnd
            : target < context.UnderlyingPointer || target >= context.UnderlyingPointer + (ulong)context.RawBytes.Length;

    private static string NormalizeRegister(Arm64Register reg) => reg switch
    {
        >= Arm64Register.W0 and <= Arm64Register.W31 when _inlineRenames != null && _inlineRenames.TryGetValue(reg - Arm64Register.W0, out var renamedW) => renamedW,
        >= Arm64Register.X0 and <= Arm64Register.X31 when _inlineRenames != null && _inlineRenames.TryGetValue(reg - Arm64Register.X0, out var renamedX) => renamedX,
        >= Arm64Register.W0 and <= Arm64Register.W31 => "X" + (reg - Arm64Register.W0),
        >= Arm64Register.X0 and <= Arm64Register.X31 => "X" + (reg - Arm64Register.X0),
        >= Arm64Register.V0 and <= Arm64Register.V31 => "V" + (reg - Arm64Register.V0),
        >= Arm64Register.D0 and <= Arm64Register.D31 => "V" + (reg - Arm64Register.D0),
        >= Arm64Register.S0 and <= Arm64Register.S31 => "V" + (reg - Arm64Register.S0),
        >= Arm64Register.H0 and <= Arm64Register.H31 => "V" + (reg - Arm64Register.H0),
        >= Arm64Register.B0 and <= Arm64Register.B31 => "V" + (reg - Arm64Register.B0),
        _ => reg.ToString()
    };

    private static Register Reg(Arm64Register reg) => new(null, NormalizeRegister(reg));

    private static bool IsQuadRegister(Arm64Register reg) => reg >= Arm64Register.V0 && reg <= Arm64Register.V31;

    // the two pointer-sized halves of a 128-bit vector register, tracked as separate values
    private static Register QuadHalf(Arm64Register reg, int half) => new(null, $"{NormalizeRegister(reg)}_{(half == 0 ? "L" : "H")}");

    // integer register 31 is SP or ZR depending on context, callers must decide which
    private static bool IsReg31(Arm64Register reg) => reg is Arm64Register.X31 or Arm64Register.W31;

    // the numeric type of a conversion operand by the register's width alone: 32-bit (W/S/H) or 64-bit (X/D), float
    // or integer as the instruction family says
    private static TypeAnalysisContext NumericTypeOfWidth(Arm64Register reg, bool isFloat, bool unsignedInteger, MethodAnalysisContext context)
    {
        var types = context.AppContext.SystemTypes;
        var wide = reg.ToString()[0] is 'X' or 'D';
        if (isFloat)
            return wide ? types.SystemDoubleType : types.SystemSingleType;
        return wide ? (unsignedInteger ? types.SystemUInt64Type : types.SystemInt64Type) : (unsignedInteger ? types.SystemUInt32Type : types.SystemInt32Type);
    }

    // W/X are 32/64-bit integers, S/D are float/double (H, a half, is widened to float): the numeric type a register
    // class carries in a conversion
    private static TypeAnalysisContext? NumericTypeOfRegister(Arm64Register reg, bool unsignedInteger, MethodAnalysisContext context)
    {
        var types = context.AppContext.SystemTypes;
        return reg.ToString()[0] switch
        {
            'W' => unsignedInteger ? types.SystemUInt32Type : types.SystemInt32Type,
            'X' => unsignedInteger ? types.SystemUInt64Type : types.SystemInt64Type,
            'S' or 'H' => types.SystemSingleType,
            'D' => types.SystemDoubleType,
            _ => null,
        };
    }

    public override BinarySlice GetRawBytesForMethod(MethodAnalysisContext context, bool isAttributeGenerator)
    {
        var binary = context.AppContext.Binary;

        // Metadata-sorted starts give the candidate range, then the prober cuts it at the first interior function
        // (see Arm64FunctionBoundaryProber for why the gap to the next known method is not a safe answer).
        var boundary = Arm64FunctionBoundaryProber.GetOrCreate(context.AppContext).Probe(context.UnderlyingPointer);
        context.NativeUnwindInfo = boundary.Unwind;
        context.NativeUnwindIssue = boundary.UnwindIssue;

        if (boundary.Length <= 0)
            throw new Exception($"Failed to map virtual address 0x{context.UnderlyingPointer:X} to raw address for method {context.DeclaringType?.FullName}/{context.Name}.");

        var startRaw = (int)binary.MapVirtualAddressToRaw(context.UnderlyingPointer);
        var count = (int)Math.Min(boundary.Length, binary.RawLength - startRaw);

        return new BinarySlice(binary, startRaw, count);
    }

    public override List<IOperand> GetParameterOperandsFromMethod(MethodAnalysisContext context)
    {
        return CallingConventions.ResolveForNativeBody(context).ToList();
    }

    public override (IReadOnlyList<ulong> DataReferences, IReadOnlyList<ulong> CallTargets) InspectPotentialThrowHelper(ApplicationAnalysisContext context, ulong address)
    {
        //Deliberately not calling NewArm64Utils here, it's too slow
        const int maxInstructions = 48;

        var binary = context.Binary;
        var rawStart = (int)binary.MapVirtualAddressToRaw(address);
        if (rawStart <= 0)
            return ([], []);

        var content = binary.GetRawBinaryContent();
        var window = System.Math.Min(maxInstructions * 4, content.Length - rawStart);
        window = BoundThrowHelperWindow(ElfUnwindIndex.GetOrCreate(context), address, window);
        if (window < 4)
            return ([], []);

        List<Arm64Instruction> body;
        try
        {
            body = Disassembler.Disassemble(content.Slice(rawStart, window), address, new Disassembler.Options(true, true, false)).ToList();
        }
        catch
        {
            return ([], []);
        }

        var dataReferences = new List<ulong>();
        var callTargets = new List<ulong>();
        var pages = new Dictionary<string, ulong>();

        foreach (var insn in body)
        {
            switch (insn.Mnemonic)
            {
                case Arm64Mnemonic.ADRP:
                    pages[NormalizeRegister(insn.Op0Reg)] = (ulong)((long)(insn.Address & ~0xFFFUL) + insn.Op1Imm);
                    break;
                case Arm64Mnemonic.ADD when insn.Op2Kind == Arm64OperandKind.Immediate && pages.TryGetValue(NormalizeRegister(insn.Op1Reg), out var page):
                    var combined = unchecked(page + (ulong)insn.Op2Imm);
                    dataReferences.Add(IsWRegister(insn.Op0Reg) ? unchecked((uint)combined) : combined);
                    break;
                case Arm64Mnemonic.ADR:
                    dataReferences.Add((ulong)((long)insn.Address + insn.Op1Imm));
                    break;
                case Arm64Mnemonic.BL:
                    callTargets.Add(insn.BranchTarget);
                    break;
                case Arm64Mnemonic.B when insn.MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL:
                    // a tail call: the helper is a thunk for whatever it jumps to
                    callTargets.Add(insn.BranchTarget);
                    break;
            }

            // A call that never returns ends the helper; the words after it belong to the next one
            if (insn.Mnemonic == Arm64Mnemonic.BL && Arm64FunctionBoundaryProber.GetOrCreate(context).IsNoReturnTarget(insn.BranchTarget))
                break;

            if (insn.Mnemonic != Arm64Mnemonic.ADRP && insn.Op0Kind == Arm64OperandKind.Register)
                pages.Remove(NormalizeRegister(insn.Op0Reg));
            if (insn.Mnemonic is Arm64Mnemonic.LDP or Arm64Mnemonic.LDNP or Arm64Mnemonic.LDPSW)
                pages.Remove(NormalizeRegister(insn.Op1Reg));
            if (insn.MemIndexMode is Arm64MemoryIndexMode.PreIndex or Arm64MemoryIndexMode.PostIndex)
                pages.Remove(NormalizeRegister(insn.MemBase));
            if (Arm64CallPreanalysis.IsBoundary(insn)) pages.Clear();
            
            if (insn.Mnemonic is Arm64Mnemonic.RET or Arm64Mnemonic.RETAA or Arm64Mnemonic.RETAB or Arm64Mnemonic.BR or Arm64Mnemonic.INVALID
                || (insn.Mnemonic == Arm64Mnemonic.B && insn.MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL))
                break;
        }

        return (dataReferences, callTargets);
    }

    internal static int BoundThrowHelperWindow(ElfUnwindIndex unwind, ulong address, int window)
    {
        // Tiny noreturn wrappers can be adjacent with no RET between them. Scanning through
        // the next wrapper can name its exception instead of the one raised by this helper.
        // Only an unambiguous exact FDE entry supplies this cap; interior/shared entries do not.
        var frame = unwind.Select(address, ulong.MaxValue, out _);
        return frame == null ? window : (int)Math.Min((ulong)window, frame.End - address);
    }

    public override List<Instruction> GetIsilFromMethod(MethodAnalysisContext context)
    {
        var boundary = Arm64FunctionBoundaryProber.GetOrCreate(context.AppContext).Probe(context.UnderlyingPointer);
        context.NativeUnwindInfo = boundary.Unwind;
        context.NativeUnwindIssue = boundary.UnwindIssue;
        var insns = NewArm64Utils.GetArm64MethodBodyAtVirtualAddress(context.AppContext, context.UnderlyingPointer);

        if (adrpOffsets == null) // initializers for ThreadStatic fields only run on the first thread
            adrpOffsets = new();
        else
            adrpOffsets.Clear();

        CombinedInstructionPrepass(insns, context);
        var callEvidence = Arm64CallPreanalysis.For(context.AppContext, insns, context);
        context.NativeExceptionFlow = NativeExceptionFlow.Capture(context, insns, callEvidence);

        var instructions = new List<Instruction>();
        var addresses = new List<ulong>();

        for (var index = 0; index < insns.Count; index++)
            ConvertInstructionStatement(insns[index], insns, index, instructions, addresses, context);

        // Add return if the function doesn't end with one already
        if (instructions.Count > 0 && instructions[^1].OpCode != OpCode.Return)
        {
            var index = instructions[^1].Index + 1;

            if (context.IsVoid)
                instructions.Add(new Instruction(index, OpCode.Return));
            else if (Arm64FullySharedBody.Find(context) != null && CallingConventions.NativeBodyReturnBuffer(context) is { } sharedBuffer)
                instructions.Add(new Instruction(index, OpCode.Return, sharedBuffer));
            else if ((Arm64HfaLayout.Get(context.ReturnType) ?? Analysis.NativeGenericHfaLayout.Get(context, context.ReturnType)) is { } layout)
            {
                var returned = new Register(null, "HFARESULT");
                instructions.Add(new Instruction(index++, OpCode.PackFloatAggregate,
                    new List<IOperand> { returned, context.ReturnType }.Concat(Enumerable.Range(0, layout.Count).Select(i => (IOperand)new Register(null, $"V{i}"))).ToList()));
                instructions.Add(new Instruction(index, OpCode.Return, returned));
            }
            else
                instructions.Add(new Instruction(index, OpCode.Return, CallingConventions.ReturnRegister(context)));
        }

        // fix branches
        for (var i = 0; i < instructions.Count; i++)
        {
            var instruction = instructions[i];

            if (instruction.OpCode != OpCode.Jump && instruction.OpCode != OpCode.ConditionalJump)
                continue;

            // Intrinsic-local labels are instruction identities. They remain unique
            // when an outlined body is expanded more than once at the same native VA.
            if (instruction.Operands[0] is Instruction)
                continue;

            var targetAddress = ((Immediate)instruction.Operands[0]).UnsignedValue;
            var targetIndex = addresses.FindIndex(addr => addr == targetAddress);

            if (targetIndex == -1)
            {
                instruction.OpCode = OpCode.Invalid;
                instruction.SetOperands(new StringLiteral($"Jump target not found in method: 0x{targetAddress:X4}"));
                continue;
            }

            var targetInstruction = instructions[targetIndex];

            instruction.SetOperand(0, targetInstruction);
        }

        adrpOffsets.Clear();
        return instructions;
    }

    /// <param name="siteAddress">
    /// When set, the instruction is one displaced into an erratum patch island and is being lifted as if it sat at
    /// this address (the branch site) so the ISIL stays contiguous. PC-relative operands still use the island's
    /// real address, which is where the hardware executes them.
    /// </param>
    // Combined-instruction pairing: an adrp only means something together with the add/ldr that finishes the address,
    // and the compiler schedules that partner anywhere later in the straight-line code (several adrps are often issued
    // back to back). When an adrp is met, a probe walks forward by register and records each `add xd, xpage, #off`
    // partner; those adds are then lifted as the complete address rather than on their own.
    // Runs first, once per method body, before any instruction is lifted (the instruction set instance is shared
    // between the analysis threads, so the tables are per thread like the inline renames).
    [ThreadStatic] private static List<Arm64Instruction>? _pairedBody;
    [ThreadStatic] private static HashSet<ulong>? _constantFlowEntries;
    [ThreadStatic] private static Dictionary<ulong, long>? _pairedAddsStorage;
    [ThreadStatic] private static Dictionary<ulong, long>? _foldedConstantsStorage;
    [ThreadStatic] private static Dictionary<ulong, IOperand>? _fmovLiteralsStorage;
    private static Dictionary<ulong, long> _pairedAdds => _pairedAddsStorage ??= new Dictionary<ulong, long>();
    // Constant value at each MOVK, preserving every intermediate producer and its native address.
    private static Dictionary<ulong, long> _foldedConstants => _foldedConstantsStorage ??= new Dictionary<ulong, long>();
    // fmov s/d, w/x of a register holding a known constant: the float literal
    private static Dictionary<ulong, IOperand> _fmovLiterals => _fmovLiteralsStorage ??= new Dictionary<ulong, IOperand>();

    private static bool IsWRegister(Arm64Register reg) => reg is >= Arm64Register.W0 and <= Arm64Register.W31;

    private static void CombinedInstructionPrepass(List<Arm64Instruction> all, MethodAnalysisContext context)
    {
        if (ReferenceEquals(_pairedBody, all))
            return;
        _pairedBody = all;
        _constantFlowEntries = new HashSet<ulong>();
        for (var n = 0; n < all.Count; n++)
        {
            var item = all[n];
            if (item.Mnemonic is Arm64Mnemonic.B)
                _constantFlowEntries.Add(item.BranchTarget);
            else if(item.Mnemonic==Arm64Mnemonic.BC)
                _constantFlowEntries.Add(item.Op0PcRelImm);
            else if (item.Mnemonic is Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ)
                _constantFlowEntries.Add((ulong)((long)item.Address + item.Op1Imm));
            else if (item.Mnemonic is Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ)
                _constantFlowEntries.Add((ulong)((long)item.Address + item.Op2Imm));
            if (item.Mnemonic is Arm64Mnemonic.B or Arm64Mnemonic.BC or Arm64Mnemonic.BR or Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ
                or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ or Arm64Mnemonic.RET or Arm64Mnemonic.RETAA or Arm64Mnemonic.RETAB)
                if (n + 1 < all.Count) _constantFlowEntries.Add(all[n + 1].Address);
        }
        _pairedAdds.Clear();
        _foldedConstants.Clear();
        _fmovLiterals.Clear();

        // constant chains: walk the straight-line code with the constant each register was last given
        var known = new Dictionary<string, long>();
        foreach (var insn in all)
        {
            if (_constantFlowEntries.Contains(insn.Address)) known.Clear();
            if (Arm64CallPreanalysis.IsBoundary(insn))
            {
                known.Clear();
                continue;
            }
            if (insn.MemIndexMode is Arm64MemoryIndexMode.PreIndex or Arm64MemoryIndexMode.PostIndex)
                known.Remove(NormalizeRegister(insn.MemBase));
            if (insn.Op0Kind != Arm64OperandKind.Register)
                continue;
            var dest = NormalizeRegister(insn.Op0Reg);
            switch (insn.Mnemonic)
            {
                case Arm64Mnemonic.MOVZ or Arm64Mnemonic.MOV or Arm64Mnemonic.MOVN when insn.Op1Kind == Arm64OperandKind.Immediate && !IsReg31(insn.Op0Reg):
                {
                    var value = insn.Mnemonic == Arm64Mnemonic.MOVN ? ~insn.Op1Imm : insn.Op1Imm;
                    if (IsWRegister(insn.Op0Reg))
                        value = unchecked((uint)value);
                    known[dest] = value;
                    continue;
                }
                case Arm64Mnemonic.MOVK when insn.Op1Kind == Arm64OperandKind.Immediate && known.TryGetValue(dest, out var chain):
                {
                    if (!TryReadNativeWord(insn,context,out var nativeWord)
                        || !Arm64MoveWide.TryDecode(nativeWord,out var operation,out var width,out var lane,out var chunk) || operation!=3)
                    {
                        known.Remove(dest);
                        continue;
                    }
                    var folded = Arm64MoveWide.Replace(chain,width,lane,chunk);
                    _foldedConstants[insn.Address] = folded;
                    known[dest] = folded;
                    continue;
                }
                case Arm64Mnemonic.FMOV when insn.Op1Kind == Arm64OperandKind.Register && (IsWRegister(insn.Op1Reg) || insn.Op1Reg is >= Arm64Register.X0 and <= Arm64Register.X30)
                                            && known.TryGetValue(NormalizeRegister(insn.Op1Reg), out var bits):
                    _fmovLiterals[insn.Address] = IsWRegister(insn.Op1Reg)
                        ? new FloatLiteral(BitConverter.Int32BitsToSingle(unchecked((int)bits)))
                        : new DoubleLiteral(BitConverter.Int64BitsToDouble(bits));
                    known.Remove(dest);
                    continue;
            }
            // any other write to a register ends its chain (reads are fine: the constant stays what it is)
            if (insn.Mnemonic is not (Arm64Mnemonic.STR or Arm64Mnemonic.STRB or Arm64Mnemonic.STRH or Arm64Mnemonic.STUR or Arm64Mnemonic.STURB or Arm64Mnemonic.STURH or Arm64Mnemonic.STP or Arm64Mnemonic.STNP or Arm64Mnemonic.CMP or Arm64Mnemonic.CMN or Arm64Mnemonic.TST))
                known.Remove(dest);
            if (insn.Mnemonic is Arm64Mnemonic.LDP or Arm64Mnemonic.LDNP or Arm64Mnemonic.LDPSW)
                known.Remove(NormalizeRegister(insn.Op1Reg));
        }

        for (var i = 0; i < all.Count; i++)
        {
            var adrp = all[i];
            if (adrp.Mnemonic != Arm64Mnemonic.ADRP || adrp.Op0Kind != Arm64OperandKind.Register)
                continue;
            var page = (long)(adrp.Address & ~0xFFFUL) + adrp.Op1Imm;
            var register = NormalizeRegister(adrp.Op0Reg);
            for (var j = i + 1; j < all.Count && j <= i + 64; j++)
            {
                var insn = all[j];
                if (_constantFlowEntries.Contains(insn.Address)) break;
                if (Arm64CallPreanalysis.IsBoundary(insn))
                    break;
                var writes = insn.Op0Kind == Arm64OperandKind.Register && NormalizeRegister(insn.Op0Reg) == register && insn.Mnemonic is not (Arm64Mnemonic.STR or Arm64Mnemonic.STRB or Arm64Mnemonic.STRH or Arm64Mnemonic.STUR or Arm64Mnemonic.STURB or Arm64Mnemonic.STURH or Arm64Mnemonic.STP or Arm64Mnemonic.STNP or Arm64Mnemonic.CMP or Arm64Mnemonic.CMN or Arm64Mnemonic.TST);
                writes |= insn.Mnemonic is Arm64Mnemonic.LDP or Arm64Mnemonic.LDNP or Arm64Mnemonic.LDPSW && NormalizeRegister(insn.Op1Reg) == register;
                writes |= insn.MemIndexMode is Arm64MemoryIndexMode.PreIndex or Arm64MemoryIndexMode.PostIndex
                    && NormalizeRegister(insn.MemBase)==register;
                if (insn.Mnemonic == Arm64Mnemonic.ADD && insn.Op1Kind == Arm64OperandKind.Register && NormalizeRegister(insn.Op1Reg) == register
                    && insn.Op2Kind == Arm64OperandKind.Immediate && insn.Op3Kind == Arm64OperandKind.None && !IsReg31(insn.Op0Reg))
                {
                    var combined = unchecked(page + insn.Op2Imm);
                    _pairedAdds[insn.Address] = IsWRegister(insn.Op0Reg) ? unchecked((uint)combined) : combined;
                    if (writes)
                        break; // add xp, xp, #off: the page register now holds the full address
                    continue;
                }
                if (writes)
                    break;
            }
        }
    }

    internal void ConvertInstructionStatement(Arm64Instruction instruction, List<Arm64Instruction> all, int index, List<Instruction> instructions, List<ulong> addresses, MethodAnalysisContext context, ulong? siteAddress = null)
    {
        adrpOffsets ??= new();
        CombinedInstructionPrepass(all, context);
        // These are linear-lifting facts, not CFG dataflow facts. A different
        // predecessor can still hold an object in the register that this path
        // used for an ADRP page. Let SSA resolve values at control-flow joins.
        if (index == 0 || _constantFlowEntries!.Contains(instruction.Address)) adrpOffsets.Clear();
        var callPreanalysis = Arm64CallPreanalysis.For(context.AppContext, all, _inlineDepth == 0 ? context : null);
        var address = siteAddress ?? instruction.Address;
        var prober = Arm64FunctionBoundaryProber.GetOrCreate(context.AppContext);

        // A compact jump table reads its entry with the case index register, which the compiler is then free to
        // reuse before the br: the index is snapshotted at the load and compared at the br (computed once per method)
        var jumpTables = JumpTableSnapshots.For(context, all, prober);
        var jumpTableIndexAtBranch = jumpTables.AtBranch;
        if (jumpTables.AtLoad.TryGetValue(index, out var indexSnapshot))
        {
            if (siteAddress == null)
                Add(address, OpCode.Move, indexSnapshot.Snapshot, Reg(indexSnapshot.IndexRegister));
            Logging.Logger.VerboseNewline($"jump table in {context.FullName}: snapshot {indexSnapshot.Snapshot} at index {index} 0x{address:X} site={siteAddress?.ToString("X") ?? "-"} emitted={siteAddress == null}", "JT");
        }

        Instruction Add(ulong address, OpCode opCode, params List<IOperand> operands)
        {
            if (opCode is OpCode.NotImplemented or OpCode.Invalid) adrpOffsets!.Clear();
            addresses.Add(address);
            var newInstruction = new Instruction(instructions.Count, opCode, operands) { Address = address };
            if (opCode is OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.Divide or OpCode.Negate
                && instruction.Mnemonic is Arm64Mnemonic.FADD or Arm64Mnemonic.FSUB or Arm64Mnemonic.FMUL or Arm64Mnemonic.FDIV or Arm64Mnemonic.FNEG
                && instruction.Op0Kind == Arm64OperandKind.Register)
                newInstruction.FloatingArithmeticWidth = instruction.Op0Reg is >= Arm64Register.S0 and <= Arm64Register.S31 ? 32
                    : instruction.Op0Reg is >= Arm64Register.D0 and <= Arm64Register.D31 ? 64 : 0;
            if (opCode == OpCode.Move && instruction.Mnemonic is Arm64Mnemonic.MOV or Arm64Mnemonic.MOVZ or Arm64Mnemonic.MOVN or Arm64Mnemonic.MOVK or Arm64Mnemonic.CSEL
                    or Arm64Mnemonic.CSINC or Arm64Mnemonic.CSINV or Arm64Mnemonic.CSNEG
                    or Arm64Mnemonic.CINC or Arm64Mnemonic.CINV or Arm64Mnemonic.CNEG or Arm64Mnemonic.CSETM or Arm64Mnemonic.EXTR
                && instruction.Op0Kind == Arm64OperandKind.Register && instruction.Op1Kind is Arm64OperandKind.Register or Arm64OperandKind.Immediate
                && operands is [Register integerDestination, _] && integerDestination.Name == NormalizeRegister(instruction.Op0Reg)
                && instruction.Op0Reg is >= Arm64Register.W0 and <= Arm64Register.W31 or >= Arm64Register.X0 and <= Arm64Register.X31)
                newInstruction.IntegerMoveWidth = instruction.Op0Reg is >= Arm64Register.W0 and <= Arm64Register.W31 ? 32 : 64;
            if (opCode == OpCode.Move && instruction.Mnemonic == Arm64Mnemonic.MOV
                && instruction.Op0Kind == Arm64OperandKind.Register && instruction.Op1Kind == Arm64OperandKind.Register
                && instruction.Op0Arrangement == instruction.Op1Arrangement
                && operands is [Register vectorDestination, Register vectorSource]
                && vectorDestination.Name == NormalizeRegister(instruction.Op0Reg) && vectorSource.Name == NormalizeRegister(instruction.Op1Reg))
                newInstruction.SimdMoveWidth = instruction.Op0Arrangement switch
                {
                    Arm64ArrangementSpecifier.SixteenB => 128,
                    Arm64ArrangementSpecifier.EightB => 64,
                    _ => 0
                };
            if (opCode == OpCode.Move && instruction.Mnemonic == Arm64Mnemonic.FMOV
                && operands is [Register moveDestination, Register] && moveDestination.Name == NormalizeRegister(instruction.Op0Reg)
                && instruction.Op0Kind == Arm64OperandKind.Register && instruction.Op1Kind == Arm64OperandKind.Register)
            {
                if (instruction.Op0Reg is >= Arm64Register.S0 and <= Arm64Register.S31
                    && instruction.Op1Reg is >= Arm64Register.S0 and <= Arm64Register.S31) newInstruction.FloatingMoveWidth = 32;
                if (instruction.Op0Reg is >= Arm64Register.D0 and <= Arm64Register.D31
                    && instruction.Op1Reg is >= Arm64Register.D0 and <= Arm64Register.D31) newInstruction.FloatingMoveWidth = 64;
                if (instruction.Op0Reg is >= Arm64Register.S0 and <= Arm64Register.S31
                    && instruction.Op1Reg is >= Arm64Register.W0 and <= Arm64Register.W31) newInstruction.IntegerToFloatBitMoveWidth = 32;
                if (instruction.Op0Reg is >= Arm64Register.D0 and <= Arm64Register.D31
                    && instruction.Op1Reg is >= Arm64Register.X0 and <= Arm64Register.X31) newInstruction.IntegerToFloatBitMoveWidth = 64;
            }
            if (opCode is OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.Divide
                && instruction.Mnemonic is Arm64Mnemonic.ADD or Arm64Mnemonic.ADDS or Arm64Mnemonic.SUB or Arm64Mnemonic.SUBS or Arm64Mnemonic.MUL or Arm64Mnemonic.SDIV
                && instruction.Op0Kind == Arm64OperandKind.Register)
                newInstruction.IntegerArithmeticWidth = instruction.Op0Reg is >= Arm64Register.W0 and <= Arm64Register.W31 ? 32 : 64;
            // Conditional selects expand into two CFG arms. Only the data result
            // has the native width; the synthetic condition inversion is Boolean.
            if (opCode is OpCode.Add or OpCode.Xor or OpCode.Negate
                && instruction.Mnemonic is Arm64Mnemonic.CSINC or Arm64Mnemonic.CSINV or Arm64Mnemonic.CSNEG
                    or Arm64Mnemonic.CINC or Arm64Mnemonic.CINV or Arm64Mnemonic.CNEG
                && operands[0] is Register conditionalDestination
                && conditionalDestination.Name == NormalizeRegister(instruction.Op0Reg)
                && instruction.Op0Reg is >= Arm64Register.W0 and <= Arm64Register.W31 or >= Arm64Register.X0 and <= Arm64Register.X31)
                newInstruction.IntegerArithmeticWidth = instruction.Op0Reg is >= Arm64Register.W0 and <= Arm64Register.W31 ? 32 : 64;
            if (instruction.Op0Kind == Arm64OperandKind.Register
                && instruction.Op0Reg is >= Arm64Register.W0 and <= Arm64Register.W31 or >= Arm64Register.X0 and <= Arm64Register.X31
                && instruction.Mnemonic is Arm64Mnemonic.AND or Arm64Mnemonic.ANDS or Arm64Mnemonic.TST or Arm64Mnemonic.ORR or Arm64Mnemonic.ORN
                    or Arm64Mnemonic.EOR or Arm64Mnemonic.EON or Arm64Mnemonic.BIC or Arm64Mnemonic.BICS or Arm64Mnemonic.MVN
                    or Arm64Mnemonic.BFI or Arm64Mnemonic.BFXIL or Arm64Mnemonic.UBFX or Arm64Mnemonic.SBFX
                    or Arm64Mnemonic.UBFIZ or Arm64Mnemonic.SBFIZ or Arm64Mnemonic.EXTR)
            {
                var width = instruction.Op0Reg is >= Arm64Register.W0 and <= Arm64Register.W31 ? 32 : 64;
                if (opCode is OpCode.And or OpCode.Or or OpCode.Xor) newInstruction.IntegerArithmeticWidth = width;
                if (opCode is OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned) newInstruction.IntegerShiftWidth = width;
            }
            if (opCode == OpCode.Move && operands.Any(o => o is MemoryOperand or StackOffset))
            {
                newInstruction.MemoryAccessSize = Arm64MemoryAccessWidth.Of(instruction);
                newInstruction.NativeMemoryAccess = Arm64MemoryAccessWidth.Describe(instruction);
            }
            if (opCode is OpCode.Call or OpCode.CallVoid or OpCode.IndirectCall
                && callPreanalysis.Calls.TryGetValue(instruction.Address, out var callEvidence)
                && (operands[0] is Immediate targetAddress && callEvidence.Target.Address == targetAddress.UnsignedValue
                    || operands[0] is MethodAnalysisContext managed && callEvidence.Methods.Count == 1 && ReferenceEquals(managed, callEvidence.Methods[0])
                    || opCode == OpCode.IndirectCall))
            {
                newInstruction.ResolvedCallName = callEvidence.Target.ImportName
                    ?? (callEvidence.Methods.Count == 1 ? callEvidence.Methods[0].FullName : null);
                newInstruction.NativePrototype = callEvidence.Prototype;
                newInstruction.NativeHelperSummary = callEvidence.HelperSummary;
                newInstruction.ResultIsArrayClassArgument = callEvidence.ResultIsArrayClassArgument;
                newInstruction.PreResolvedMethod = callEvidence.Methods.Count == 1 ? callEvidence.Methods[0] : null;
            }
            instructions.Add(newInstruction);
            if(opCode is OpCode.FloatMinMax or OpCode.RoundFloat or OpCode.IntegerToFloat
                && operands is [Register fpDestination,TypeAnalysisContext { FullName:"System.Single" or "System.Double" } fpType,..]
                && instruction.Op0Kind==Arm64OperandKind.Register
                && instruction.Op0Reg is >= Arm64Register.S0 and <= Arm64Register.S31 or >= Arm64Register.D0 and <= Arm64Register.D31
                && fpDestination.Name==NormalizeRegister(instruction.Op0Reg))
            {
                EmitScalarVectorAliases(address, fpDestination, fpType.FullName == "System.Single", Add);
            }
            else if ((newInstruction.FloatingArithmeticWidth is 32 or 64
                    || opCode is OpCode.Move or OpCode.Convert && instruction.Op0Kind == Arm64OperandKind.Register
                        && instruction.Op0Reg is >= Arm64Register.S0 and <= Arm64Register.S31 or >= Arm64Register.D0 and <= Arm64Register.D31)
                && newInstruction.Destination is Register scalar
                && scalar.Name == NormalizeRegister(instruction.Op0Reg))
                EmitScalarVectorAliases(address, scalar,
                    instruction.Op0Reg is >= Arm64Register.S0 and <= Arm64Register.S31, Add);
            return newInstruction;
        }

        // the "Move reg, #imm" that last wrote a register in the straight-line code lifted so far, provided nothing
        // read the register since (the scheduler interleaves movz/movk/fmov with unrelated instructions)
        Instruction? PendingConstantOf(string registerName)
        {
            // The current instruction can itself be a join/loop header. Linear
            // predecessors are not sufficient evidence for a value arriving there.
            if (_constantFlowEntries!.Contains(instruction.Address)) return null;
            for (var i = instructions.Count - 1; i >= 0; i--)
            {
                var previous = instructions[i];
                if (previous.OpCode is OpCode.Jump or OpCode.ConditionalJump or OpCode.Call or OpCode.CallVoid or OpCode.IndirectCall
                    or OpCode.Return or OpCode.NotImplemented or OpCode.Invalid or OpCode.NativeTrap)
                    return null;
                if (previous.Destination is Register written && written.Name == registerName)
                    return previous is { OpCode: OpCode.Move, Operands: [_, Immediate] } ? previous : null;
                foreach (var operand in previous.Operands)
                {
                    if (operand is Register read && read.Name == registerName)
                        return null;
                    if (operand is MemoryOperand { Base: Register b } && b.Name == registerName || operand is MemoryOperand { Index: Register x } && x.Name == registerName)
                        return null;
                }
                if (_constantFlowEntries.Contains(previous.Address)) return null;
            }
            return null;
        }

        // Preserve every ABI component as an explicit source of an aggregate ISIL value. The managed call
        // consumes a separate whole-value holder; no scalar register is retyped as the complete aggregate.
        void EmitHfaPacks(MethodAnalysisContext ctx, IOperand[] args, bool uniqueTarget)
        {
            if (CallingConventions is not Utils.Arm64CallingConventionResolver arm64)
                return;
            var offset = ctx.IsStatic ? 0 : 1;
            for (var p = 0; p < ctx.Parameters.Count && offset + p < args.Length; p++)
            {
                // The signature identifies a complete aggregate; both actual machine loads prove its origin.
                // Re-reading that unchanged storage is safe only across the restricted no-store straight-line setup.
                if (arm64.IntegerLanes(ctx.Parameters[p]) == 2 && TypeSizes.UnboxedSize(ctx.Parameters[p].ParameterType, 8) == 16
                    && args[offset + p] is Register { Name: var integerName } && integerName.StartsWith("X")
                    && int.TryParse(integerName[1..], out var integerIndex)
                    && Arm64AggregateArgument.FindLoad(all, index, Arm64Register.X0 + integerIndex) is { } pair)
                {
                    var whole = new Register(null, $"PAIRARG_{p}");
                    var load = Add(address, OpCode.Move, whole, new MemoryOperand(Reg(pair.MemBase), addend: pair.MemOffset));
                    load.MemoryAccessSize = 0; // synthetic full-value load, not a single LDP lane
                    args[offset + p] = whole;
                }
                // A complete signature proves the two register slots even when their values were computed
                // independently. Keep both as explicit ISIL sources, without typing either scalar as the struct.
                if (uniqueTarget && arm64.IntegerLanes(ctx.Parameters[p]) == 2
                    && args[offset + p] is Register { Name: var rawName } && rawName.StartsWith("X")
                    && int.TryParse(rawName[1..], out var rawIndex) && rawIndex is >= 0 and <= 6
                    && Analysis.IntegerPairArgumentRecovery.Layout(ctx.Parameters[p].ParameterType) != null)
                {
                    var whole = new Register(null, $"PAIRVALUE_{p}");
                    Add(address, OpCode.PackIntegerPair, whole, ctx.Parameters[p].ParameterType,
                        args[offset + p], new Register(null, $"X{rawIndex + 1}"));
                    args[offset + p] = whole;
                }
                var lanes = arm64.HfaLanes(ctx.Parameters[p]);
                if (lanes is < 1 or > 4 || args[offset + p] is not Register { Name: var first } || !first.StartsWith("V") || !int.TryParse(first[1..], out var firstIndex))
                    continue;
                var aggregate = new Register(null, $"HFAARG_{p}");
                var operands = new List<IOperand> { aggregate, ctx.Parameters[p].ParameterType };
                for (var lane = 0; lane < lanes; lane++)
                    operands.Add(new Register(null, $"V{firstIndex + lane}"));
                Add(address, OpCode.PackFloatAggregate, operands);
                args[offset + p] = aggregate;
            }
        }

        void CaptureFloatingAliases(Instruction call, int lane, TypeAnalysisContext? scalarType = null)
        {
            // The ABI specifies only the low S/D value. A subsequent STR Q must see that
            // new value, not an older Vn_L; the remaining bits are caller-clobbered and
            // cannot be manufactured as zero (unlike an architectural FMOV S write).
            var low = scalarType == null
                ? Add(address, OpCode.ReadCallResult, new Register(null, $"V{lane}_L"), call, new Immediate(lane))
                : Add(address, OpCode.Move, new Register(null, $"V{lane}_L"), new Register(null, $"V{lane}"));
            low.NativeMemoryLane = new(16, 0, scalarType?.FullName == "System.Single" ? 4 : 8, false);
            Add(address, OpCode.ReadCallResult, new Register(null, $"V{lane}_H"), call, new Immediate(lane))
                .NativeMemoryLane = new(16, 8, 8, false);
        }

        void CaptureFloatingResult(Instruction call)
        {
            // Unknown BL/BLR results must define new FP values before SSA. Resolution later
            // supplies their types; otherwise a read incorrectly inherits an older argument.
            if (call.NativePrototype != null || call.Operands[0] is Immediate target && prober.IsNoReturnTarget(unchecked((ulong)target.Value))) return;
            for (var lane = 0; lane < 4; lane++)
            {
                Add(address, OpCode.ReadCallResult, new Register(null, $"V{lane}"), call, new Immediate(lane));
                CaptureFloatingAliases(call, lane);
            }
        }

        void AddCallAt(ulong target, MethodAnalysisContext? exactMethod = null)
        {
            IReadOnlyList<MethodAnalysisContext>? possibleMethods = exactMethod != null ? [exactMethod]
                : callPreanalysis.Calls.TryGetValue(instruction.Address, out var knownCall) && knownCall.Target.Address == target
                ? knownCall.Methods
                : context.AppContext.MethodsByAddress.TryGetValue(target, out var fallbackMethods) ? fallbackMethods : null;
            IOperand callTarget = exactMethod != null ? exactMethod : Imm(target);
            if (possibleMethods is { Count: > 0 })
            {
                MethodAnalysisContext ctx;
                if (possibleMethods.Count == 1)
                {
                    ctx = possibleMethods[0];
                }
                else
                {
                    // multiple methods folded onto one address, pick the one with the most arguments so nothing gets truncated
                    ctx = possibleMethods[0];
                    var mostArguments = -1;
                    foreach (var method in possibleMethods)
                    {
                        var arguments = method.Parameters.Count + (method.IsStatic ? 0 : 1);
                        if (arguments > mostArguments)
                        {
                            mostArguments = arguments;
                            ctx = method;
                        }
                    }
                }

                if (!ctx.IsVoid && CallingConventions.ReturnsViaHiddenBuffer(ctx))
                {
                    // A struct too big for registers is written through the pointer the caller left in x8: model the
                    // call as producing the value and storing it there, so the buffer (a stack slot) takes the type
                    var produced = new Register(null, "TEMPRET");
                    // X8 is caller-saved. The synthetic store models the buffer supplied on entry to the callee,
                    // not whatever X8 contains after it returns; capture it before the call kills register facts.
                    var suppliedBuffer = new Register(null, "HIDDENRETBUF");
                    Add(address, OpCode.Move, suppliedBuffer, new Register(null, "X8"));
                    var bufferArgs = CallingConventions.ResolveForManaged(ctx);
                    EmitHfaPacks(ctx, bufferArgs, possibleMethods.Count == 1);
                    var bufferCall = Add(address, OpCode.Call, callTarget, produced);
                    bufferCall.AddOperands(bufferArgs);
                    bufferCall.CallArgumentLayout = CallArgumentLayout.Signature;
                    Add(address, OpCode.Move, new MemoryOperand(suppliedBuffer), produced).AggregateStoreSize =
                        TypeSizes.UnboxedSize(ctx.ReturnType, ctx.AppContext.Binary.PointerSizeBytes);
                    return;
                }

                // a definite x0:x1 return, or a possible one (generic T) that the code after the call confirms by
                // reading x1 before writing it - a caller-saved register nobody reads after a call otherwise
                // a shared generic body returning T: the hidden MethodInfo argument set up for this call names the
                // instantiation, and with it whether the concrete return is an x0:x1 pair
                if (!ctx.IsVoid && CallingConventions is Utils.Arm64CallingConventionResolver arm64Conventions && arm64Conventions.MayReturnInRegisterPair(ctx)
                    && ResolveHiddenMethodInfo(context, all, index, ctx) is { } instantiation && !instantiation.IsVoid)
                    ctx = instantiation;

                if (!ctx.IsVoid && CallingConventions.ReturnsInRegisterPair(ctx))
                {
                    var pairArgs = CallingConventions.ResolveForManaged(ctx);
                    EmitHfaPacks(ctx, pairArgs, possibleMethods.Count == 1);
                    // A 9..16-byte return is a value snapshot, not an address in the caller's stack frame.
                    // Give every call its own storage identity, including calls lifted from inline bodies.
                    // X0 carries the whole managed value for subsequent ABI recovery; X1 reads its upper lane.
                    var produced = new Register(null, $"PAIRRET_{instructions.Count}");
                    var pairCall = Add(address, OpCode.Call, callTarget, produced);
                    pairCall.AddOperands(pairArgs);
                    pairCall.CallArgumentLayout = CallArgumentLayout.Signature;

                    var buffer = new Register(null, "PAIRBUF");
                    var lowLane = Add(address, OpCode.Move, new Register(null, "X0"), produced);
                    lowLane.IntegerAggregateReturnCall = pairCall;
                    if (possibleMethods.Count == 1 || possibleMethods.All(m => m.ReturnType.FullName == ctx.ReturnType.FullName
                            && ReferenceEquals(m.ReturnType.DeclaringAssembly, ctx.ReturnType.DeclaringAssembly)))
                        lowLane.IntegerAggregateLowLaneType = ctx.ReturnType;
                    Add(address, OpCode.Move, buffer, new AddressOf(produced));
                    Add(address, OpCode.Move, new Register(null, "X1"), new MemoryOperand(buffer, null, 8));
                    return;
                }

                var managedArgs = CallingConventions.ResolveForManaged(ctx);
                EmitHfaPacks(ctx, managedArgs, possibleMethods.Count == 1);
                if (!ctx.IsVoid && Arm64HfaLayout.Get(ctx.ReturnType) is { } returnLayout)
                {
                    var returned = new Register(null, "HFARETURN");
                    var hfaCall = Add(address, OpCode.Call, callTarget, returned);
                    hfaCall.AddOperands(managedArgs);
                    hfaCall.CallArgumentLayout = CallArgumentLayout.Signature;
                    for (var lane = 0; lane < returnLayout.Count; lane++)
                    {
                        Add(address, OpCode.ExtractFloatAggregate, new Register(null, $"V{lane}"), ctx.ReturnType, returned, new Immediate(lane));
                        CaptureFloatingAliases(hfaCall, lane, returnLayout[lane].Type);
                    }
                    return;
                }
                var call = ctx.IsVoid
                    ? Add(address, OpCode.CallVoid, callTarget)
                    : Add(address, OpCode.Call, callTarget, CallingConventions.ReturnRegister(ctx));

                call.AddOperands(managedArgs);
                call.CallArgumentLayout = CallArgumentLayout.Signature;
                if (!ctx.IsVoid && Utils.BaseCallingConventionResolver.IsFloatingPoint(ctx.ReturnType))
                    CaptureFloatingAliases(call, 0, ctx.ReturnType);
            }
            else if (Utils.Arm64RuntimeHelperCatalog.GetOrCreate(context.AppContext).TryGetName(target) is "il2cpp_codegen_memory_barrier" or "thunk(il2cpp_codegen_memory_barrier)"
                or "il2cpp_codegen_write_barrier" or "thunk(il2cpp_codegen_write_barrier)" or "wrapper(il2cpp_codegen_write_barrier)")
            {
                // Runtime memory/GC bookkeeping is implicit in managed field stores. Do not invent
                // managed return registers or floating arguments for these proven helper calls.
                Add(address, OpCode.Nop).ResolvedCallName = "il2cpp_codegen_gc_bookkeeping";
            }
            else
            {
                // A binary-proved helper summary is available before any raw-register dependencies are created.
                var prototype = callPreanalysis.Calls.TryGetValue(instruction.Address, out var site) && site.Target.Address == target
                    ? site.Prototype : NativeCallPrototype.Find(Utils.Arm64ImportResolver.GetImportName(context.AppContext, target));
                var call = prototype?.Result == NativeAbiType.Void
                    ? Add(address, OpCode.CallVoid, Imm(target))
                    : Add(address, OpCode.Call, Imm(target), new Register(null, "X0"));
                call.NativePrototype = prototype;
                call.ResolvedCallName = prototype?.Name ?? call.ResolvedCallName;
                call.AddOperands(prototype == null ? CallingConventions.ResolveForUnmanaged(context.AppContext, target)
                    : Enumerable.Range(0, prototype.Parameters.Length).Select(i => (IOperand)new Register(null, $"X{i}")).ToArray());
                call.CallArgumentLayout = prototype == null ? CallArgumentLayout.NativeRegisters : CallArgumentLayout.Signature;
                CaptureFloatingResult(call);
            }
        }

        bool TryImportedMath(ulong target)
        {
            var import = Utils.Arm64ImportResolver.GetImportName(context.AppContext, target);
            if (Analysis.LibmIntrinsics.Remainder(import) is { } remainder)
            {
                Add(address, remainder.OpCode, remainder.Operands.ToList()).FloatingArithmeticWidth = remainder.FloatingArithmeticWidth;
                return true;
            }
            var exponent = import is "exp2f" or "exp2";
            var description = exponent ? (Name: "Pow", Arity: 2, IsSingle: import == "exp2f")
                : Analysis.LibmIntrinsics.Describe(context, target);
            if (description is not { } math || FindMathMethod(context, math.Name, math.Arity, math.IsSingle) is not { } callee)
                return false;
            var result = new Register(null, "V0");
            var operands = new List<IOperand> { callee, result };
            if (exponent)
            {
                operands.Add(callee.Parameters[0].ParameterType.FullName == "System.Single" ? new FloatLiteral(2f) : new DoubleLiteral(2d));
                operands.Add(result);
            }
            else for (var arg = 0; arg < math.Arity; arg++) operands.Add(new Register(null, "V" + arg));
            Add(address, OpCode.Call, operands).CallArgumentLayout = CallArgumentLayout.Signature;
            // A libm *f function returns an S-register result even when the
            // retained managed API is the double overload. Keep that rounding
            // before any subsequent arithmetic, including at a tail return.
            if (math.IsSingle && callee.ReturnType.FullName == "System.Double")
                Add(address, OpCode.Convert, result, context.AppContext.SystemTypes.SystemSingleType, result);
            return true;
        }

        void AddReturn()
        {
            if (context.IsVoid)
                Add(address, OpCode.Return);
            else if (Arm64FullySharedBody.Find(context) != null && CallingConventions.NativeBodyReturnBuffer(context) is { } sharedBuffer)
                Add(address, OpCode.Return, sharedBuffer);
            else if ((Arm64HfaLayout.Get(context.ReturnType) ?? Analysis.NativeGenericHfaLayout.Get(context, context.ReturnType)) is { } layout)
            {
                var returned = new Register(null, "HFARESULT");
                Add(address, OpCode.PackFloatAggregate, new List<IOperand> { returned, context.ReturnType }
                    .Concat(Enumerable.Range(0, layout.Count).Select(i => (IOperand)new Register(null, $"V{i}"))).ToList());
                Add(address, OpCode.Return, returned);
            }
            else if (CallingConventions.ReturnsInRegisterPair(context)
                && Analysis.IntegerPairArgumentRecovery.Layout(context.ReturnType) != null)
            {
                // Preserve both native lanes before SSA/DCE. The low register alone
                // is only half of a 9..16-byte aggregate, even when type propagation
                // subsequently gives it the managed return type.
                var returned = new Register(null, "INTEGERPAIRRESULT");
                Add(address, OpCode.PackIntegerPair, returned, context.ReturnType,
                    new Register(null, "X0"), new Register(null, "X1"));
                Add(address, OpCode.Return, returned);
            }
            else
                Add(address, OpCode.Return, CallingConventions.ReturnRegister(context));
        }

        // for pre/post indexed accesses, apply the base register update on the correct side of the access
        void EmitWriteback(bool beforeAccess)
        {
            var isPre = instruction.MemIndexMode == Arm64MemoryIndexMode.PreIndex;
            var isPost = instruction.MemIndexMode == Arm64MemoryIndexMode.PostIndex;

            if (!(beforeAccess ? isPre : isPost))
                return;

            // The access after a pre-index update reads the new base. An ADRP
            // fact for the old definition must not turn it into an old-page load.
            adrpOffsets!.Remove(NormalizeRegister(instruction.MemBase));
            if (IsReg31(instruction.MemBase))
                Add(address, OpCode.ShiftStack, Imm(instruction.MemOffset));
            else
                Add(address, OpCode.Add, Reg(instruction.MemBase), Reg(instruction.MemBase), Imm(instruction.MemOffset)).IntegerArithmeticWidth = 64;
        }

        // the memory operand for the current instruction's access, offset by extraOffset (for the second reg of a pair)
        IOperand MemOperand(long extraOffset = 0)
        {
            var baseReg = instruction.MemBase;
            // writeback modes apply the offset to the base register itself, the access is at [base]
            var offset = (instruction.MemIndexMode == Arm64MemoryIndexMode.Offset ? instruction.MemOffset : 0) + extraOffset;

            if (baseReg == Arm64Register.INVALID)
                return new MemoryOperand(addend: offset);

            if (instruction.MemAddendReg != Arm64Register.INVALID)
            {
                IOperand indexValue = IsReg31(instruction.MemAddendReg) ? Imm(0) : Reg(instruction.MemAddendReg);
                if (instruction.MemExtendType != Arm64ExtendType.NONE)
                    indexValue = Arm64IntegerExtension.Emit(indexValue, instruction.MemExtendType, 64, context.AppContext,
                        (op, operands) => Add(address, op, operands));
                if (IsReg31(baseReg))
                {
                    var stackBase = new Register(null, "INDEXED_STACK_BASE");
                    Add(address, OpCode.Move, stackBase, new AddressOf(new StackOffset((int)(offset + _inlineSpBias))));
                    return new MemoryOperand(stackBase, indexValue, 0, 1 << instruction.MemExtendOrShiftAmount);
                }
                return new MemoryOperand(Reg(baseReg), indexValue, offset, 1 << instruction.MemExtendOrShiftAmount);
            }

            if (IsReg31(baseReg))
                return new StackOffset((int)(offset + _inlineSpBias));

            // a load through a register holding an ADRP page address is really an absolute load
            if (adrpOffsets!.TryGetValue(NormalizeRegister(baseReg), out var page))
                return new MemoryOperand(addend: (long)page + offset);

            return new MemoryOperand(Reg(baseReg), addend: offset);
        }

        // "Xm, LSL #k" (or LSR/ASR) on the last register operand of a data-processing instruction: apply the shift
        // into a temporary so the arithmetic sees the shifted value rather than the raw register
        IOperand ShiftedOperand(int operandIndex)
        {
            var value = ConvertOperand(instruction, operandIndex);

            var kind = operandIndex switch { 1 => instruction.Op1Kind, 2 => instruction.Op2Kind, _ => instruction.Op3Kind };
            if (kind != Arm64OperandKind.Register)
                return value;

            var hasShift = Arm64RegisterShift.TryDecode(instruction, operandIndex, out var shiftType, out var amount);
            if (instruction.FinalOpExtendType != Arm64ExtendType.NONE)
            {
                var width = instruction.Op0Reg is >= Arm64Register.W0 and <= Arm64Register.W31 ? 32 : 64;
                value = Arm64IntegerExtension.Emit(value, instruction.FinalOpExtendType, width, context.AppContext,
                    (op, operands) => Add(address, op, operands));
                if (!hasShift) return value;
                var extended = new Register(null, "TEMPSHIFT");
                Add(address, OpCode.ShiftLeft, extended, value, Imm(amount)).IntegerShiftWidth = width;
                return extended;
            }
            if (!hasShift) return value;
            var source = operandIndex switch { 1 => instruction.Op1Reg, 2 => instruction.Op2Reg, _ => instruction.Op3Reg };
            return Arm64RegisterShift.Emit(value, Imm(amount), source, shiftType, context.AppContext,
                (op, operands) =>
                {
                    var shifted = Add(address, op, operands);
                    if (op is OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned)
                        shifted.IntegerShiftWidth = source is >= Arm64Register.W0 and <= Arm64Register.W31 ? 32 : 64;
                });
        }

        // Register 31 is SP in immediate/extended ADD/SUB, but ZR in the shifted
        // register form. The raw encoding also covers UXTX/LSL aliases whose
        // decoded extension can be omitted. Do not carry an SP value linearly:
        // stack analysis and SSA resolve the explicit writes across the CFG.
        bool IsExtendedAddSubtract()
            => IsExtendedAddSubtractEncoding(instruction, context);

        IOperand CurrentStackAddress(bool word)
        {
            IOperand current = new AddressOf(new StackOffset((int)_inlineSpBias));
            if (!word) return current;
            var lowWord = new Register(null, "SP_WORD_SOURCE");
            Add(address, OpCode.Convert, lowWord, context.AppContext.SystemTypes.SystemUInt32Type,
                current, context.AppContext.SystemTypes.SystemUInt64Type);
            return lowWord;
        }

        IOperand AddSubtractSource(int operandIndex, bool stackForm)
        {
            var register = operandIndex == 0 ? instruction.Op0Reg : instruction.Op1Reg;
            return stackForm && IsReg31(register)
                ? CurrentStackAddress(IsWRegister(register)) : ConvertOperand(instruction, operandIndex);
        }

        var flagN = new Register(null, "N");
        var flagZ = new Register(null, "Z");
        var flagC = new Register(null, "C");
        var flagV = new Register(null, "V");

        // models op0 - op1, which CMP and friends are defined in terms of
        void EmitCompareFlags(IOperand op0, IOperand op1)
        {
            var temp1 = new Register(null, "TEMP1");
            var temp2 = new Register(null, "TEMP2");
            var temp3 = new Register(null, "TEMP3");
            var temp4 = new Register(null, "TEMP4");

            var width = instruction.Op0Reg is >= Arm64Register.W0 and <= Arm64Register.W31 ? 32 : 64;
            Add(address, OpCode.CheckLessUnsigned, flagC, op0, op1).IntegerComparisonWidth = width; // C = no unsigned borrow
            Add(address, OpCode.Not, flagC, flagC);
            Add(address, OpCode.Subtract, temp1, op0, op1).IntegerArithmeticWidth = width;
            Add(address, OpCode.CheckLess, flagN, temp1, Imm(0)).IntegerComparisonWidth = width;
            Add(address, OpCode.CheckEqual, flagZ, temp1, Imm(0)).IntegerComparisonWidth = width;
            Add(address, OpCode.Xor, temp2, op0, op1).IntegerArithmeticWidth = width;
            Add(address, OpCode.Xor, temp3, op0, temp1).IntegerArithmeticWidth = width;
            Add(address, OpCode.And, temp4, temp2, temp3).IntegerArithmeticWidth = width;
            Add(address, OpCode.CheckLess, flagV, temp4, Imm(0)).IntegerComparisonWidth = width;
        }

        void EmitResultFlags(IOperand result)
        {
            var width = instruction.Op0Reg is >= Arm64Register.W0 and <= Arm64Register.W31 ? 32 : 64;
            Add(address, OpCode.CheckLess, flagN, result, Imm(0)).IntegerComparisonWidth = width;
            Add(address, OpCode.CheckEqual, flagZ, result, Imm(0)).IntegerComparisonWidth = width;
            Add(address, OpCode.Move, flagC, Imm(0));
            Add(address, OpCode.Move, flagV, Imm(0));
        }

        void EmitAdditionFlags(IOperand left, IOperand right) => Arm64AdditionFlags.Emit(left, right,
            instruction.Op0Reg is >= Arm64Register.W0 and <= Arm64Register.W31 ? 32 : 64,
            (op, operands) => Add(address, op, operands));

        // emits any instructions needed to evaluate the condition, returning an operand that is nonzero when it holds
        IOperand EmitCondition(Arm64ConditionCode condition)
        {
            var temp = new Register(null, "TEMPCOND");
            var temp2 = new Register(null, "TEMPCOND2");

            switch (condition)
            {
                case Arm64ConditionCode.EQ:
                    return flagZ;
                case Arm64ConditionCode.NE:
                    Add(address, OpCode.Not, temp, flagZ);
                    return temp;
                case Arm64ConditionCode.GE:
                    Add(address, OpCode.CheckEqual, temp, flagN, flagV);
                    return temp;
                case Arm64ConditionCode.LT:
                    Add(address, OpCode.CheckEqual, temp, flagN, flagV);
                    Add(address, OpCode.Not, temp, temp);
                    return temp;
                case Arm64ConditionCode.GT:
                    Add(address, OpCode.CheckEqual, temp, flagN, flagV);
                    Add(address, OpCode.Not, temp2, flagZ);
                    Add(address, OpCode.And, temp, temp, temp2);
                    return temp;
                case Arm64ConditionCode.LE:
                    Add(address, OpCode.CheckEqual, temp, flagN, flagV);
                    Add(address, OpCode.Not, temp, temp);
                    Add(address, OpCode.Or, temp, temp, flagZ);
                    return temp;
                case Arm64ConditionCode.CS: // unsigned >=
                    return flagC;
                case Arm64ConditionCode.CC: // unsigned <
                    Add(address, OpCode.Not, temp, flagC);
                    return temp;
                case Arm64ConditionCode.HI: // unsigned >
                    Add(address, OpCode.Not, temp, flagZ);
                    Add(address, OpCode.And, temp, flagC, temp);
                    return temp;
                case Arm64ConditionCode.LS: // unsigned <=
                    Add(address, OpCode.Not, temp, flagC);
                    Add(address, OpCode.Or, temp, temp, flagZ);
                    return temp;
                case Arm64ConditionCode.MI:
                    return flagN;
                case Arm64ConditionCode.PL:
                    Add(address, OpCode.Not, temp, flagN);
                    return temp;
                case Arm64ConditionCode.VS:
                    return flagV;
                case Arm64ConditionCode.VC:
                    Add(address, OpCode.Not, temp, flagV);
                    return temp;
                default: // AL/NV are both unconditional
                    return Imm(1);
            }
        }

        // dest = cond ? <emitTrueValue into dest> : <emitFalseValue into dest>
        void EmitConditionalAssign(Arm64ConditionCode condition, Action emitTrueValue, Action<ulong> emitFalseValue)
        {
            var inverse = new Register(null, "TEMPCSEL");
            Add(address, OpCode.Not, inverse, EmitCondition(condition));
            Add(address, OpCode.ConditionalJump, Imm(address + 1), inverse);
            emitTrueValue();
            Add(address, OpCode.Jump, Imm(address + 2));
            emitFalseValue(address + 1);
            Add(address + 2, OpCode.Nop);
        }

        if (TryReadNativeWord(instruction, context, out var scalarWord)
            && (Arm64SystemRegisterLifter.TryLift(scalarWord,address,context,Add,n=>Reg(Arm64Register.X0+n))
                || Arm64CrcLifter.TryLift(scalarWord,address,context,Add,n=>Reg(Arm64Register.X0+n))))
        {
            if ((scalarWord & 0xFFFFFFE0U) != 0xD51B4200U)
                adrpOffsets!.Remove(NormalizeRegister(Arm64Register.X0+(int)(scalarWord&31)));
            return;
        }

        if (TryReadNativeWord(instruction, context, out var memoryWord)
            && Arm64StructuredMemoryLifter.TryLift(memoryWord,address,context,Add,n=>Reg(Arm64Register.X0+n),
                offset=>new StackOffset((int)(offset+_inlineSpBias))))
        {
            if ((memoryWord & 0x00800000U) != 0)
                adrpOffsets!.Remove(((memoryWord >> 5) & 31) == 31 ? "SP" : NormalizeRegister(Arm64Register.X0+(int)((memoryWord>>5)&31)));
            return;
        }

        if (TryLiftScalarAbsoluteDifference(instruction, address, context, Add)
            || TryReadNativeWord(instruction,context,out var floatWord) && Arm64FloatMinMaxLifter.TryLift(floatWord,address,context,Add)
            || TryLiftSimd(instruction, address, context, Add))
            return;

        switch (instruction.Mnemonic)
        {
            case Arm64Mnemonic.MOV:
            case Arm64Mnemonic.MOVZ:
            case Arm64Mnemonic.FMOV:
                // A decoder may name ADD <Wd|Xd|WSP|SP>,<Wn|Xn|WSP|SP>,#0 MOV.
                // ORR's MOV alias still reads/writes ZR: only native ADD evidence
                // permits an SP interpretation here.
                if (instruction.Mnemonic == Arm64Mnemonic.MOV
                    && TryReadNativeWord(instruction, context, out var moveEncoding)
                    && (moveEncoding & 0x7FFFFC00U) == 0x11000000U
                    && ((moveEncoding & 31) == 31 || ((moveEncoding >> 5) & 31) == 31))
                {
                    var word = (moveEncoding & 0x80000000U) == 0;
                    var destinationNumber = (int)(moveEncoding & 31);
                    var sourceNumber = (int)((moveEncoding >> 5) & 31);
                    if (!word && destinationNumber == 31 && sourceNumber == 31)
                    {
                        Add(address, OpCode.ShiftStack, Imm(0));
                        break;
                    }
                    var destination = destinationNumber == 31 ? new Register(null, "ARM64_SP")
                        : Reg((word ? Arm64Register.W0 : Arm64Register.X0) + destinationNumber);
                    var source = sourceNumber == 31 ? CurrentStackAddress(word)
                        : Reg((word ? Arm64Register.W0 : Arm64Register.X0) + sourceNumber);
                    if (word)
                        Add(address, OpCode.Convert, destination, context.AppContext.SystemTypes.SystemUInt32Type, source);
                    else
                        Add(address, OpCode.Move, destination, source).IntegerMoveWidth = 64;
                    break;
                }
                if (instruction.Op0Kind == Arm64OperandKind.Register && IsReg31(instruction.Op0Reg))
                {
                    Add(address, OpCode.Nop); // write to xzr, discard
                    break;
                }

                if (instruction.Mnemonic == Arm64Mnemonic.FMOV && _fmovLiterals.TryGetValue(instruction.Address, out var prepassLiteral))
                {
                    Add(address, OpCode.Move, ConvertOperand(instruction, 0), prepassLiteral);
                    break;
                }
                // fmov s0, w8 after mov w8, #0x434D0000: the float literal, moved as its bit pattern
                if (instruction.Mnemonic == Arm64Mnemonic.FMOV && instruction.Op1Kind == Arm64OperandKind.Register
                    && instruction.Op1Reg is (>= Arm64Register.W0 and <= Arm64Register.W31) or (>= Arm64Register.X0 and <= Arm64Register.X31)
                    && ConvertOperand(instruction, 1) is Register bitsSource && PendingConstantOf(bitsSource.Name) is { Operands: [_, Immediate bits] })
                {
                    var isSingle = instruction.Op1Reg is >= Arm64Register.W0 and <= Arm64Register.W31;
                    IOperand literal = isSingle
                        ? new FloatLiteral(BitConverter.Int32BitsToSingle(unchecked((int)bits.Value)))
                        : new DoubleLiteral(BitConverter.Int64BitsToDouble(bits.Value));
                    Add(address, OpCode.Move, ConvertOperand(instruction, 0), literal);
                    break;
                }

                var moveSource = ConvertOperand(instruction, 1);
                if (instruction.Op0Reg is >= Arm64Register.W0 and <= Arm64Register.W31 && moveSource is Immediate wordImmediate)
                    moveSource = Imm(unchecked((uint)wordImmediate.Value));
                Add(address, OpCode.Move, ConvertOperand(instruction, 0), moveSource);
                break;
            case Arm64Mnemonic.SXTB:
            case Arm64Mnemonic.SXTH:
            case Arm64Mnemonic.UXTB:
            case Arm64Mnemonic.UXTH:
                if (IsReg31(instruction.Op0Reg))
                {
                    Add(address, OpCode.Nop);
                    break;
                }
                var extension = instruction.Mnemonic switch
                {
                    Arm64Mnemonic.SXTB => Arm64ExtendType.SXTB, Arm64Mnemonic.SXTH => Arm64ExtendType.SXTH,
                    Arm64Mnemonic.UXTB => Arm64ExtendType.UXTB, _ => Arm64ExtendType.UXTH
                };
                var extendedValue = Arm64IntegerExtension.Emit(ConvertOperand(instruction, 1), extension,
                    instruction.Op0Reg is >= Arm64Register.W0 and <= Arm64Register.W31 ? 32 : 64, context.AppContext,
                    (op, operands) => Add(address, op, operands));
                Add(address, OpCode.Move, ConvertOperand(instruction, 0), extendedValue);
                break;
            case Arm64Mnemonic.SXTW:
                Arm64IntegerExtension.EmitSignedWord(ConvertOperand(instruction, 0), ConvertOperand(instruction, 1),
                    context.AppContext, (op, operands) => Add(address, op, operands));
                break;
            // a float<->int (or float width) conversion is a C# numeric cast: the result has the destination
            // register's numeric type, it does not inherit the source's (a value transfer would type (int)f as float)
            case Arm64Mnemonic.FCVT:
            case Arm64Mnemonic.FCVTZS:
            case Arm64Mnemonic.FCVTZU:
            case Arm64Mnemonic.FCVTMS:
            case Arm64Mnemonic.FCVTMU:
            case Arm64Mnemonic.FCVTNS:
            case Arm64Mnemonic.FCVTNU:
            case Arm64Mnemonic.FCVTPS:
            case Arm64Mnemonic.FCVTPU:
            case Arm64Mnemonic.FCVTAS:
            case Arm64Mnemonic.FCVTAU:
            case Arm64Mnemonic.SCVTF:
            case Arm64Mnemonic.UCVTF:
                {
                    if (instruction.Op0Kind == Arm64OperandKind.Register && IsReg31(instruction.Op0Reg))
                    {
                        Add(address, OpCode.Nop); // write to xzr, discard
                        break;
                    }

                    var unsignedInteger = instruction.Mnemonic is Arm64Mnemonic.FCVTZU or Arm64Mnemonic.FCVTMU or Arm64Mnemonic.FCVTNU or Arm64Mnemonic.FCVTPU or Arm64Mnemonic.FCVTAU or Arm64Mnemonic.UCVTF;
                    // the instruction family fixes which side is the integer: scvtf/ucvtf take integer bits (even
                    // from an S/D register, after an fmov) and produce a float; fcvt* take a float and produce integer
                    // bits (even into an S/D register); fcvt changes float width. The register only gives the width.
                    var toFloat = instruction.Mnemonic is Arm64Mnemonic.SCVTF or Arm64Mnemonic.UCVTF;
                    var widthChange = instruction.Mnemonic == Arm64Mnemonic.FCVT;
                    var target = widthChange ? NumericTypeOfRegister(instruction.Op0Reg, false, context) : NumericTypeOfWidth(instruction.Op0Reg, toFloat, unsignedInteger, context);
                    var source = instruction.Op1Kind != Arm64OperandKind.Register ? null
                        : widthChange ? NumericTypeOfRegister(instruction.Op1Reg, false, context) : NumericTypeOfWidth(instruction.Op1Reg, !toFloat, unsignedInteger, context);
                    if (target == null)
                    {
                        Add(address, OpCode.Move, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1));
                        break;
                    }

                    if (!toFloat && !widthChange && source != null)
                    {
                        var rounding = instruction.Mnemonic switch
                        {
                            Arm64Mnemonic.FCVTMS or Arm64Mnemonic.FCVTMU => 1,
                            Arm64Mnemonic.FCVTPS or Arm64Mnemonic.FCVTPU => 2,
                            Arm64Mnemonic.FCVTNS or Arm64Mnemonic.FCVTNU => 3,
                            Arm64Mnemonic.FCVTAS or Arm64Mnemonic.FCVTAU => 4,
                            _ => 0
                        };
                        // Disarm 2022.1 labels FCVTAS/FCVTAU as FCVTNS/FCVTNU.
                        // The complete fixed encoding distinguishes the away-from-zero tie rule.
                        if (TryReadNativeWord(instruction, context, out var conversionWord)
                            && (conversionWord & 0x7FBEFC00U) == 0x1E240000U) rounding = 4;
                        var scale = instruction.Op2Kind == Arm64OperandKind.Immediate ? instruction.Op2Imm : 0;
                        Add(address, OpCode.FloatToInteger, ConvertOperand(instruction, 0), target,
                            ConvertOperand(instruction, 1), source, Imm(rounding), Imm(scale));
                        break;
                    }

                    if (toFloat && source != null)
                    {
                        var scale = instruction.Op2Kind == Arm64OperandKind.Immediate ? instruction.Op2Imm : 0;
                        Add(address, OpCode.IntegerToFloat, ConvertOperand(instruction, 0), target,
                            ConvertOperand(instruction, 1), source, Imm(scale));
                        break;
                    }

                    var operands = new List<IOperand> { ConvertOperand(instruction, 0), target, ConvertOperand(instruction, 1) };
                    if (source != null)
                        operands.Add(source);
                    Add(address, OpCode.Convert, operands);
                    break;
                }
            case Arm64Mnemonic.MOVI:
            case Arm64Mnemonic.MVNI when instruction.Op1Kind == Arm64OperandKind.Immediate:
                {
                    var value = instruction.Mnemonic == Arm64Mnemonic.MVNI ? ~instruction.Op1Imm : instruction.Op1Imm;
                    Add(address, OpCode.Move, ConvertOperand(instruction, 0), Imm(value));
                    break;
                }
            case Arm64Mnemonic.MOVK:
                {
                    if(IsReg31(instruction.Op0Reg)) { Add(address,OpCode.Nop);break; }
                    if (_foldedConstants.TryGetValue(instruction.Address, out var wholeConstant))
                    {
                        Add(address, OpCode.Move, ConvertOperand(instruction, 0), Imm(wholeConstant));
                        break;
                    }
                    if(!TryReadNativeWord(instruction,context,out var moveWord)
                        || !Arm64MoveWide.TryDecode(moveWord,out var operation,out var width,out var lane,out var chunk) || operation!=3)
                    {
                        Add(address,OpCode.NotImplemented,new StringLiteral("MOVK requires the original encoding to determine its halfword selector."));break;
                    }
                    // Never rewrite an earlier definition: intervening instructions may have consumed it.
                    var target = ConvertOperand(instruction, 0);
                    // MOVK reads a raw integer register, not an untyped managed copy.
                    // Keep that input contract so a preceding W snapshot still gets
                    // its zero extension when no signature otherwise types this chain.
                    var bitsType = width == 32 ? context.AppContext.SystemTypes.SystemUInt32Type : context.AppContext.SystemTypes.SystemUInt64Type;
                    var priorBits = new Register(null,"MOVK_INPUT");
                    Add(address,OpCode.Convert,priorBits,bitsType,target,context.AppContext.SystemTypes.SystemUInt64Type);
                    Add(address,OpCode.And,target,priorBits,Imm(unchecked((long)~(0xFFFFUL<<lane)))).IntegerArithmeticWidth=width;
                    Add(address,OpCode.Or,target,target,Imm(unchecked((long)chunk))).IntegerArithmeticWidth=width;
                    if(width==32) Add(address,OpCode.Convert,target,context.AppContext.SystemTypes.SystemUInt32Type,target);
                    break;
                }
            case Arm64Mnemonic.MOVN:
                {
                    if(IsReg31(instruction.Op0Reg)) { Add(address,OpCode.Nop);break; }
                    // the complemented immediate, as one constant so a following movk can fold into it
                    if (instruction.Op1Kind == Arm64OperandKind.Immediate)
                    {
                        var inverted = ~instruction.Op1Imm;
                        if (instruction.Op0Reg is >= Arm64Register.W0 and <= Arm64Register.W31)
                            inverted = unchecked((uint)inverted);
                        Add(address, OpCode.Move, ConvertOperand(instruction, 0), Imm(inverted));
                        break;
                    }
                    var temp = new Register(null, "TEMP");
                    Add(address, OpCode.Move, temp, ConvertOperand(instruction, 1));
                    Add(address, OpCode.Not, temp, temp);
                    Add(address, OpCode.Move, ConvertOperand(instruction, 0), temp);
                    break;
                }
            case Arm64Mnemonic.MVN:
                // bitwise complement; OpCode.Not is the logical negation of a flag/boolean
                Add(address, OpCode.Xor, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1), Imm(-1L));
                break;
            case Arm64Mnemonic.ADR:
                Add(address, OpCode.Move, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1));
                break;
            case Arm64Mnemonic.ADRP:
                {
                    var target = (long)(address & ~0xFFFUL) + instruction.Op1Imm;
                    Add(address, OpCode.Move, ConvertOperand(instruction, 0), Imm(target));
                    adrpOffsets![NormalizeRegister(instruction.Op0Reg)] = (ulong)target;
                    break;
                }
            case Arm64Mnemonic.LDR:
            case Arm64Mnemonic.LDAR:
            case Arm64Mnemonic.LDARB:
            case Arm64Mnemonic.LDARH:
            case Arm64Mnemonic.LDRB:
            case Arm64Mnemonic.LDRH:
            case Arm64Mnemonic.LDRSB:
            case Arm64Mnemonic.LDRSH:
            case Arm64Mnemonic.LDRSW:
            case Arm64Mnemonic.LDUR:
            case Arm64Mnemonic.LDURB:
            case Arm64Mnemonic.LDURH:
            case Arm64Mnemonic.LDURSB:
            case Arm64Mnemonic.LDURSH:
            case Arm64Mnemonic.LDURSW:
                {
                    EmitWriteback(beforeAccess: true);

                    // ldr with a pc-relative literal is an absolute load
                    var source = instruction.Op1Kind == Arm64OperandKind.ImmediatePcRelative
                        ? new MemoryOperand(addend: (long)address + instruction.Op1Imm)
                        : MemOperand();

                    if (instruction.Op0Kind == Arm64OperandKind.Register && IsReg31(instruction.Op0Reg))
                        Add(address, OpCode.Nop); // load to xzr = prefetch, discard
                    else if (source is MemoryOperand { Base: null, Index: null } constant && ReadConstant(context.AppContext, (ulong)constant.Addend, instruction) is { } literal)
                        Add(address, OpCode.Move, ConvertOperand(instruction, 0), literal); // a constant-pool load
                    else if (IsQuadRegister(instruction.Op0Reg))
                    {
                        // a 16-byte vector load is how a struct gets copied: keep it as two pointer-sized moves so the
                        // stack slots stay individually tracked. From read-only data it is a pair of constants.
                        if (source is MemoryOperand { Base: null, Index: null } vectorConstant && ReadQuadConstant(context.AppContext, (ulong)vectorConstant.Addend) is var (low, high))
                        {
                            Add(address, OpCode.Move, QuadHalf(instruction.Op0Reg, 0), Imm(low));
                            Add(address, OpCode.Move, QuadHalf(instruction.Op0Reg, 1), Imm(high));
                        }
                        else
                        {
                            Add(address, OpCode.Move, QuadHalf(instruction.Op0Reg, 0), MemOperand()).NativeMemoryLane = new(16, 0, 8, false);
                            Add(address, OpCode.Move, QuadHalf(instruction.Op0Reg, 1), MemOperand(8)).NativeMemoryLane = new(16, 8, 8, false);
                        }
                        // Dn and the low half of Qn are the same storage. A later scalar/vector
                        // consumer must not see the Vn definition from before this Q load.
                        Add(address, OpCode.Move, Reg(instruction.Op0Reg), QuadHalf(instruction.Op0Reg, 0));
                    }
                    else
                        Add(address, OpCode.Move, ConvertOperand(instruction, 0), source);

                    EmitWriteback(beforeAccess: false);
                    break;
                }
            case Arm64Mnemonic.STR:
            case Arm64Mnemonic.STLR:
            case Arm64Mnemonic.STLRB:
            case Arm64Mnemonic.STLRH:
            case Arm64Mnemonic.STRB:
            case Arm64Mnemonic.STRH:
            case Arm64Mnemonic.STUR:
            case Arm64Mnemonic.STURB:
            case Arm64Mnemonic.STURH:
                EmitWriteback(beforeAccess: true);
                if (IsQuadRegister(instruction.Op0Reg))
                {
                    Add(address, OpCode.Move, MemOperand(), QuadHalf(instruction.Op0Reg, 0)).NativeMemoryLane = new(16, 0, 8, false);
                    Add(address, OpCode.Move, MemOperand(8), QuadHalf(instruction.Op0Reg, 1)).NativeMemoryLane = new(16, 8, 8, false);
                }
                else
                    Add(address, OpCode.Move, MemOperand(), ConvertOperand(instruction, 0));
                EmitWriteback(beforeAccess: false);
                break;
            case Arm64Mnemonic.LDP:
            case Arm64Mnemonic.LDNP:
            case Arm64Mnemonic.LDPSW:
            case Arm64Mnemonic.STP:
            case Arm64Mnemonic.STNP:
                {
                    var pairSize = instruction.Mnemonic == Arm64Mnemonic.LDPSW ? 4 : instruction.Op0Reg switch
                    {
                        >= Arm64Register.V0 and <= Arm64Register.V31 => 16,
                        >= Arm64Register.D0 and <= Arm64Register.D31 => 8,
                        >= Arm64Register.S0 and <= Arm64Register.S31 => 4,
                        >= Arm64Register.W0 and <= Arm64Register.W31 => 4,
                        _ => 8
                    };

                    EmitWriteback(beforeAccess: true);

                    if (pairSize == 16)
                    {
                        // a pair of 16-byte vector registers moves two structs: as their halves, like ldr/str q do
                        if (instruction.Mnemonic is Arm64Mnemonic.STP or Arm64Mnemonic.STNP)
                        {
                            Add(address, OpCode.Move, MemOperand(), QuadHalf(instruction.Op0Reg, 0)).NativeMemoryLane = new(32, 0, 8, false);
                            Add(address, OpCode.Move, MemOperand(8), QuadHalf(instruction.Op0Reg, 1)).NativeMemoryLane = new(32, 8, 8, false);
                            Add(address, OpCode.Move, MemOperand(16), QuadHalf(instruction.Op1Reg, 0)).NativeMemoryLane = new(32, 16, 8, false);
                            Add(address, OpCode.Move, MemOperand(24), QuadHalf(instruction.Op1Reg, 1)).NativeMemoryLane = new(32, 24, 8, false);
                        }
                        else
                        {
                            Add(address, OpCode.Move, QuadHalf(instruction.Op0Reg, 0), MemOperand()).NativeMemoryLane = new(32, 0, 8, false);
                            Add(address, OpCode.Move, QuadHalf(instruction.Op0Reg, 1), MemOperand(8)).NativeMemoryLane = new(32, 8, 8, false);
                            Add(address, OpCode.Move, QuadHalf(instruction.Op1Reg, 0), MemOperand(16)).NativeMemoryLane = new(32, 16, 8, false);
                            Add(address, OpCode.Move, QuadHalf(instruction.Op1Reg, 1), MemOperand(24)).NativeMemoryLane = new(32, 24, 8, false);
                            Add(address, OpCode.Move, Reg(instruction.Op0Reg), QuadHalf(instruction.Op0Reg, 0));
                            Add(address, OpCode.Move, Reg(instruction.Op1Reg), QuadHalf(instruction.Op1Reg, 0));
                        }
                    }
                    else if (instruction.Mnemonic is Arm64Mnemonic.STP or Arm64Mnemonic.STNP)
                    {
                        Add(address, OpCode.Move, MemOperand(), ConvertOperand(instruction, 0));
                        Add(address, OpCode.Move, MemOperand(pairSize), ConvertOperand(instruction, 1));
                    }
                    else
                    {
                        var firstAddress = MemOperand();
                        var secondAddress = MemOperand(pairSize);
                        var firstDestination = ConvertOperand(instruction, 0);
                        // Both loads read the original effective address. In LDP W0,W8,[X0,#k],
                        // writing the first result must not turn the second address into W0+k+4.
                        // Wn and Xn are already normalized to the same storage name here.
                        if (firstDestination is Register destination
                            && firstAddress is MemoryOperand { Base: Register originalBase } firstMemory
                            && secondAddress is MemoryOperand secondMemory
                            && destination.Name == originalBase.Name)
                        {
                            var snapshot = new Register(null, "PAIR_BASE_" + address.ToString("X"));
                            Add(address, OpCode.Move, snapshot, originalBase);
                            firstMemory.Base = snapshot;
                            secondMemory.Base = snapshot;
                            firstAddress = firstMemory;
                            secondAddress = secondMemory;
                        }
                        Add(address, OpCode.Move, firstDestination, firstAddress);
                        Add(address, OpCode.Move, ConvertOperand(instruction, 1), secondAddress);
                    }

                    EmitWriteback(beforeAccess: false);
                    break;
                }
            case Arm64Mnemonic.ADC:
            case Arm64Mnemonic.ADCS:
            case Arm64Mnemonic.SBC:
            case Arm64Mnemonic.SBCS:
            case Arm64Mnemonic.NGC:
            case Arm64Mnemonic.NGCS:
                {
                    var negateWithCarry = instruction.Mnemonic is Arm64Mnemonic.NGC or Arm64Mnemonic.NGCS;
                    Arm64CarryArithmetic.Emit(IsReg31(instruction.Op0Reg) ? new Register(null, "DISCARDED_CARRY_RESULT") : ConvertOperand(instruction, 0),
                        negateWithCarry ? Imm(0) : ConvertOperand(instruction, 1), ConvertOperand(instruction, negateWithCarry ? 1 : 2),
                        instruction.Op0Reg is >= Arm64Register.W0 and <= Arm64Register.W31,
                        instruction.Mnemonic is Arm64Mnemonic.SBC or Arm64Mnemonic.SBCS or Arm64Mnemonic.NGC or Arm64Mnemonic.NGCS,
                        instruction.Mnemonic is Arm64Mnemonic.ADCS or Arm64Mnemonic.SBCS or Arm64Mnemonic.NGCS,
                        context.AppContext, (op, operands) => Add(address, op, operands));
                    break;
                }
            case Arm64Mnemonic.ADD:
            case Arm64Mnemonic.SUB:
            case Arm64Mnemonic.ADDS:
            case Arm64Mnemonic.SUBS:
                {
                    var isSubtract = instruction.Mnemonic is Arm64Mnemonic.SUB or Arm64Mnemonic.SUBS;
                    var setsFlags = instruction.Mnemonic is Arm64Mnemonic.ADDS or Arm64Mnemonic.SUBS;
                    var word = IsWRegister(instruction.Op0Reg);
                    var stackForm = instruction.Op2Kind == Arm64OperandKind.Immediate || IsExtendedAddSubtract();
                    var writesStack = IsReg31(instruction.Op0Reg) && stackForm && !setsFlags;

                    // stack pointer adjustment
                    if (writesStack && !word && IsReg31(instruction.Op1Reg) && instruction.Op2Kind == Arm64OperandKind.Immediate)
                    {
                        Add(address, OpCode.ShiftStack, Imm(isSubtract ? -instruction.Op2Imm : instruction.Op2Imm));
                        break;
                    }

                    // A full-width, non-flag-setting SP assignment by +/- zero
                    // copies its source address. Preserve that value-transfer proof
                    // instead of introducing an otherwise untyped arithmetic result.
                    if (writesStack && !word && instruction.Op2Kind == Arm64OperandKind.Immediate && instruction.Op2Imm == 0)
                    {
                        Add(address, OpCode.Move, new Register(null, "ARM64_SP"), ConvertOperand(instruction, 1)).IntegerMoveWidth = 64;
                        break;
                    }

                    // in the immediate forms register 31 is sp, so this takes the address of a stack slot
                    if (!word && !setsFlags && IsReg31(instruction.Op1Reg)
                        && instruction.Op2Kind == Arm64OperandKind.Immediate && !IsReg31(instruction.Op0Reg))
                    {
                        var slot = new StackOffset((int)((isSubtract ? -instruction.Op2Imm : instruction.Op2Imm) + _inlineSpBias));
                        // Dynamic-stack analysis replaces this address with the current SP
                        // (or an SP-relative temporary). Keep the native full-width transfer
                        // evidence after that rewrite; WSP and flag-setting forms stay below.
                        Add(address, OpCode.Move, ConvertOperand(instruction, 0), new AddressOf(slot)).IntegerMoveWidth = 64;
                        break;
                    }

                    var src1 = AddSubtractSource(1, stackForm);
                    var src2 = ShiftedOperand(2);
                    // Flag-setting forms and shifted-register forms discard Rd=31.
                    // A WSP write is a zero-extended low word, never a full pointer.
                    var dest = writesStack ? new Register(null, word ? "SP_WORD_RESULT" : "ARM64_SP")
                        : IsReg31(instruction.Op0Reg) ? new Register(null, "TEMP") : ConvertOperand(instruction, 0);

                    // adrp page + add #offset is one address: the two instructions are read together (the scheduler
                    // may separate them), so the address is a single immediate the resolvers can look up
                    if (!isSubtract && !setsFlags && _pairedAdds.TryGetValue(instruction.Address, out var pairedAddress))
                    {
                        Add(address, OpCode.Move, dest, Imm(pairedAddress));
                        break;
                    }
                    if (!isSubtract && !setsFlags && !IsReg31(instruction.Op0Reg) && instruction.Op2Kind == Arm64OperandKind.Immediate
                        && src1 is Register pageRegister && PendingConstantOf(pageRegister.Name) is { Operands: [_, Immediate { Value: > 0x10000 and var page }] } && (page & 0xFFF) == 0)
                    {
                        var combined = unchecked(page + instruction.Op2Imm);
                        Add(address, OpCode.Move, dest, Imm(IsWRegister(instruction.Op0Reg) ? unchecked((uint)combined) : combined));
                        break;
                    }

                    // Read the original operands before writing Rd: SUBS Xn,Xn,#1 must not compute
                    // flags from the decremented Xn a second time. SSA versions follow this ISIL order.
                    if (setsFlags && isSubtract)
                        EmitCompareFlags(src1, src2);
                    if (setsFlags && !isSubtract)
                        EmitAdditionFlags(src1, src2);
                    Add(address, isSubtract ? OpCode.Subtract : OpCode.Add, dest, src1, src2);
                    if (writesStack && word)
                        Add(address, OpCode.Convert, new Register(null, "ARM64_SP"),
                            context.AppContext.SystemTypes.SystemUInt32Type, dest);

                    break;
                }
            case Arm64Mnemonic.CMP:
                EmitCompareFlags(AddSubtractSource(0, instruction.Op1Kind == Arm64OperandKind.Immediate || IsExtendedAddSubtract()), ShiftedOperand(1));
                break;
            case Arm64Mnemonic.FCMP:
            case Arm64Mnemonic.FCMPE:
            {
                var right = ConvertOperand(instruction, 1);
                if (right is Immediate { Value: 0 })
                    right = instruction.Op0Reg.ToString().StartsWith("D") ? new DoubleLiteral(0) : new FloatLiteral(0);
                Arm64FloatComparison.Emit(ConvertOperand(instruction, 0), right, (op, operands) => Add(address, op, operands));
                break;
            }
            case Arm64Mnemonic.CMN:
                // Negating the right operand and subtracting is not equivalent for all NZCV bits:
                // zero and the minimum signed value have different carry/overflow behavior.
                EmitAdditionFlags(AddSubtractSource(0, instruction.Op1Kind == Arm64OperandKind.Immediate || IsExtendedAddSubtract()), ShiftedOperand(1));
                break;
            case Arm64Mnemonic.TST:
                {
                    var temp = new Register(null, "TEMP");
                    Add(address, OpCode.And, temp, ConvertOperand(instruction, 0), ShiftedOperand(1));
                    EmitResultFlags(temp);
                    break;
                }
            case Arm64Mnemonic.AND:
            case Arm64Mnemonic.ANDS:
            case Arm64Mnemonic.ORR:
            case Arm64Mnemonic.EOR:
                {
                    var opCode = instruction.Mnemonic switch
                    {
                        Arm64Mnemonic.ORR => OpCode.Or,
                        Arm64Mnemonic.EOR => OpCode.Xor,
                        _ => OpCode.And
                    };

                    var dest = IsReg31(instruction.Op0Reg) ? new Register(null, "TEMP") : ConvertOperand(instruction, 0);

                    Add(address, opCode, dest, ConvertOperand(instruction, 1), ShiftedOperand(2));

                    if (instruction.Mnemonic == Arm64Mnemonic.ANDS)
                        EmitResultFlags(dest);

                    break;
                }
            case Arm64Mnemonic.BIC:
            case Arm64Mnemonic.BICS:
            case Arm64Mnemonic.ORN:
            case Arm64Mnemonic.EON:
                {
                    var temp = new Register(null, "TEMP");
                    Add(address, OpCode.Xor, temp, ShiftedOperand(2), Imm(-1L)); // bitwise complement of the second operand
                    var opCode = instruction.Mnemonic switch
                    {
                        Arm64Mnemonic.ORN => OpCode.Or,
                        Arm64Mnemonic.EON => OpCode.Xor,
                        _ => OpCode.And
                    };
                    var dest = IsReg31(instruction.Op0Reg) ? new Register(null, "TEMP") : ConvertOperand(instruction, 0);
                    Add(address, opCode, dest, ConvertOperand(instruction, 1), temp);

                    if (instruction.Mnemonic == Arm64Mnemonic.BICS)
                        EmitResultFlags(dest);

                    break;
                }
            case Arm64Mnemonic.CCMP:
            case Arm64Mnemonic.CCMN:
            case Arm64Mnemonic.FCCMP:
            case Arm64Mnemonic.FCCMPE:
                {
                    // if cond holds the flags come from the comparison, else straight from the nzcv immediate
                    var inverse = new Register(null, "TEMPCSEL");
                    Add(address, OpCode.Not, inverse, EmitCondition(instruction.FinalOpConditionCode));
                    Add(address, OpCode.ConditionalJump, Imm(address + 1), inverse);

                    if (instruction.Mnemonic == Arm64Mnemonic.CCMN)
                        EmitAdditionFlags(ConvertOperand(instruction, 0), ConvertOperand(instruction, 1));
                    else if (instruction.Mnemonic is Arm64Mnemonic.FCCMP or Arm64Mnemonic.FCCMPE)
                        Arm64FloatComparison.Emit(ConvertOperand(instruction, 0), ConvertOperand(instruction, 1),
                            (op, operands) => Add(address, op, operands));
                    else
                        EmitCompareFlags(ConvertOperand(instruction, 0), ConvertOperand(instruction, 1));
                    Add(address, OpCode.Jump, Imm(address + 2));

                    var nzcv = instruction.Op2Imm;
                    Add(address + 1, OpCode.Move, flagN, Imm((nzcv >> 3) & 1));
                    Add(address + 1, OpCode.Move, flagZ, Imm((nzcv >> 2) & 1));
                    Add(address + 1, OpCode.Move, flagC, Imm((nzcv >> 1) & 1));
                    Add(address + 1, OpCode.Move, flagV, Imm(nzcv & 1));

                    Add(address + 2, OpCode.Nop);
                    break;
                }
            case Arm64Mnemonic.NEG:
                Add(address, OpCode.Negate, ConvertOperand(instruction, 0), ShiftedOperand(1));
                break;
            case Arm64Mnemonic.FNEG:
                Add(address, OpCode.Negate, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1));
                break;
            case Arm64Mnemonic.LSL:
            case Arm64Mnemonic.LSLV:
                Add(address, OpCode.ShiftLeft, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1), ConvertOperand(instruction, 2)).IntegerShiftWidth
                    = instruction.Op0Reg is >= Arm64Register.W0 and <= Arm64Register.W31 ? 32 : 64;
                break;
            case Arm64Mnemonic.LSR:
            case Arm64Mnemonic.ASR:
            case Arm64Mnemonic.LSRV:
            case Arm64Mnemonic.ASRV:
            case Arm64Mnemonic.ROR:
            case Arm64Mnemonic.RORV:
                var shiftedValue = Arm64RegisterShift.Emit(ConvertOperand(instruction, 1), ConvertOperand(instruction, 2), instruction.Op1Reg,
                    instruction.Mnemonic is Arm64Mnemonic.LSR or Arm64Mnemonic.LSRV ? Arm64ShiftType.LSR
                        : instruction.Mnemonic is Arm64Mnemonic.ROR or Arm64Mnemonic.RORV ? Arm64ShiftType.ROR : Arm64ShiftType.ASR, context.AppContext,
                    (op, operands) =>
                    {
                        var shifted = Add(address, op, operands);
                        if (op is OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned)
                            shifted.IntegerShiftWidth = instruction.Op1Reg is >= Arm64Register.W0 and <= Arm64Register.W31 ? 32 : 64;
                    });
                Add(address, OpCode.Move, ConvertOperand(instruction, 0), shiftedValue);
                break;
            case Arm64Mnemonic.UBFX:
            case Arm64Mnemonic.SBFX:
                {
                    var dest = ConvertOperand(instruction, 0);
                    var bitFieldRegisterWidth = instruction.Op0Reg is >= Arm64Register.W0 and <= Arm64Register.W31 ? 32 : 64;
                    var width = (int)instruction.Op3Imm;
                    Add(address, OpCode.ShiftRightUnsigned, dest, ConvertOperand(instruction, 1), Imm(instruction.Op2Imm));
                    Add(address, OpCode.And, dest, dest, Imm(width == 64 ? -1L : (1L << width) - 1));
                    if (instruction.Mnemonic == Arm64Mnemonic.SBFX)
                    {
                        Add(address, OpCode.ShiftLeft, dest, dest, Imm(bitFieldRegisterWidth - width));
                        Add(address, OpCode.ShiftRight, dest, dest, Imm(bitFieldRegisterWidth - width));
                    }
                    break;
                }
            case Arm64Mnemonic.BFI:
                {
                    // dest = (dest & ~(mask << lsb)) | ((src & mask) << lsb)
                    var dest = ConvertOperand(instruction, 0);
                    var lsb = instruction.Op2Imm;
                    var mask = instruction.Op3Imm == 64 ? -1L : (1L << (int)instruction.Op3Imm) - 1;
                    var temp = new Register(null, "TEMP");
                    var temp2 = new Register(null, "TEMP2");
                    Add(address, OpCode.And, temp, ConvertOperand(instruction, 1), Imm(mask));
                    Add(address, OpCode.ShiftLeft, temp, temp, Imm(lsb));
                    Add(address, OpCode.And, temp2, dest, Imm(~(mask << (int)lsb)));
                    Add(address, OpCode.Or, dest, temp2, temp);
                    break;
                }
            case Arm64Mnemonic.BFXIL:
                {
                    // dest = (dest & ~mask) | ((src >> lsb) & mask)
                    var dest = ConvertOperand(instruction, 0);
                    var lsb = instruction.Op2Imm;
                    var mask = instruction.Op3Imm == 64 ? -1L : (1L << (int)instruction.Op3Imm) - 1;
                    var temp = new Register(null, "TEMP");
                    var temp2 = new Register(null, "TEMP2");
                    Add(address, OpCode.ShiftRightUnsigned, temp, ConvertOperand(instruction, 1), Imm(lsb));
                    Add(address, OpCode.And, temp, temp, Imm(mask));
                    Add(address, OpCode.And, temp2, dest, Imm(~mask));
                    Add(address, OpCode.Or, dest, temp2, temp);
                    break;
                }
            case Arm64Mnemonic.FRINTP:
            case Arm64Mnemonic.FRINTM:
            case Arm64Mnemonic.FRINTZ:
            case Arm64Mnemonic.FRINTN:
            case Arm64Mnemonic.FRINTA:
                {
                    var single = instruction.Op0Reg is >= Arm64Register.S0 and <= Arm64Register.S31;
                    var wide = instruction.Op0Reg is >= Arm64Register.D0 and <= Arm64Register.D31;
                    if (!single && !wide)
                    {
                        Add(address, OpCode.NotImplemented, new StringLiteral($"Unsupported rounding shape: {instruction}."));
                        break;
                    }
                    var type = single ? context.AppContext.SystemTypes.SystemSingleType : context.AppContext.SystemTypes.SystemDoubleType;
                    var mode = instruction.Mnemonic switch { Arm64Mnemonic.FRINTZ => 0, Arm64Mnemonic.FRINTM => 1,
                        Arm64Mnemonic.FRINTP => 2, Arm64Mnemonic.FRINTN => 3, _ => 4 };
                    Add(address, OpCode.RoundFloat, ConvertOperand(instruction, 0), type, ConvertOperand(instruction, 1), type, Imm(mode));
                    break;
                }
            case Arm64Mnemonic.FSQRT:
            case Arm64Mnemonic.FABS:
            case Arm64Mnemonic.FRINTX:
            case Arm64Mnemonic.FRINTI:
            case Arm64Mnemonic.FMIN:
            case Arm64Mnemonic.FMAX:
            case Arm64Mnemonic.FMINNM:
            case Arm64Mnemonic.FMAXNM:
            case Arm64Mnemonic.FABD:
                if (!EmitMathIntrinsic(instruction, address, context, Add))
                    Add(address, OpCode.NotImplemented, new StringLiteral($"Instruction {instruction.Mnemonic} not yet implemented."));
                break;
            case Arm64Mnemonic.UBFIZ:
            case Arm64Mnemonic.SBFIZ:
                {
                    var dest = ConvertOperand(instruction, 0);
                    var temp = new Register(null, "TEMP");
                    var bitFieldRegisterWidth = instruction.Op0Reg is >= Arm64Register.W0 and <= Arm64Register.W31 ? 32 : 64;
                    var width = (int)instruction.Op3Imm;
                    Add(address, OpCode.And, temp, ConvertOperand(instruction, 1), Imm(width == 64 ? -1L : (1L << width) - 1));
                    if (instruction.Mnemonic == Arm64Mnemonic.SBFIZ)
                    {
                        Add(address, OpCode.ShiftLeft, temp, temp, Imm(bitFieldRegisterWidth - width));
                        Add(address, OpCode.ShiftRight, temp, temp, Imm(bitFieldRegisterWidth - width));
                    }
                    Add(address, OpCode.ShiftLeft, dest, temp, Imm(instruction.Op2Imm));
                    break;
                }
            case Arm64Mnemonic.MUL:
            case Arm64Mnemonic.FMUL:
                Add(address, OpCode.Multiply, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1), ConvertOperand(instruction, 2));
                break;
            case Arm64Mnemonic.SMULL:
            case Arm64Mnemonic.UMULL:
            case Arm64Mnemonic.SMNEGL:
            case Arm64Mnemonic.UMNEGL:
            case Arm64Mnemonic.SMADDL:
            case Arm64Mnemonic.UMADDL:
            case Arm64Mnemonic.SMSUBL:
            case Arm64Mnemonic.UMSUBL:
                Arm64IntegerArithmetic.WideningMultiply(ConvertOperand(instruction, 0), ConvertOperand(instruction, 1),
                    ConvertOperand(instruction, 2), instruction.Mnemonic is Arm64Mnemonic.SMADDL or Arm64Mnemonic.UMADDL
                        or Arm64Mnemonic.SMSUBL or Arm64Mnemonic.UMSUBL ? ConvertOperand(instruction, 3) : null,
                    instruction.Mnemonic is Arm64Mnemonic.UMULL or Arm64Mnemonic.UMNEGL or Arm64Mnemonic.UMADDL or Arm64Mnemonic.UMSUBL,
                    instruction.Mnemonic is Arm64Mnemonic.SMNEGL or Arm64Mnemonic.UMNEGL or Arm64Mnemonic.SMSUBL or Arm64Mnemonic.UMSUBL,
                    context.AppContext, (op, operands) =>
                    {
                        var lifted = Add(address, op, operands);
                        if (op is OpCode.Multiply or OpCode.Add or OpCode.Subtract or OpCode.Negate)
                            lifted.IntegerArithmeticWidth = 64;
                    });
                break;
            case Arm64Mnemonic.SMULH:
            case Arm64Mnemonic.UMULH:
                {
                    // the high half of the 128-bit product: a helper call, since IL has no such operation
                    var helperName = instruction.Mnemonic == Arm64Mnemonic.SMULH ? "MulHigh" : "MulHighUnsigned";
                    var helper = context.DeclaringType?.DeclaringAssembly.GetTypeByFullName(IlGenerator.HelpersFullName)?.Methods.FirstOrDefault(m => m.Name == helperName);
                    if (helper != null)
                        Add(address, OpCode.Call, helper, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1), ConvertOperand(instruction, 2));
                    else
                        Add(address, OpCode.NotImplemented, new StringLiteral($"Missing {helperName} semantic anchor for {instruction.Mnemonic}."));
                    break;
                }
            case Arm64Mnemonic.DMB:
                {
                    var barrier = context.DeclaringType?.DeclaringAssembly.GetTypeByFullName(IlGenerator.HelpersFullName)?.Methods
                        .FirstOrDefault(m => m.Name == "NativeMemoryBarrier");
                    if (barrier != null && TryReadNativeWord(instruction, context, out var barrierWord))
                        Add(address, OpCode.CallVoid, barrier, Imm((barrierWord >> 8) & 15)).CallArgumentLayout = CallArgumentLayout.Signature;
                    else
                        Add(address, OpCode.NotImplemented, new StringLiteral("DMB requires a managed memory barrier semantic anchor."));
                    break;
                }
            case Arm64Mnemonic.DSB:
            case Arm64Mnemonic.ISB:
            case Arm64Mnemonic.YIELD:
            case Arm64Mnemonic.HINT:
            case Arm64Mnemonic.CLREX:
            case Arm64Mnemonic.PRFM:
                Add(address, OpCode.Nop);
                break;
            case Arm64Mnemonic.FMADD:
            case Arm64Mnemonic.FMSUB:
            case Arm64Mnemonic.FNMADD:
            case Arm64Mnemonic.FNMSUB:
                {
                    // d = a + n*m / a - n*m / -(a + n*m) / n*m - a
                    var product = new Register(null, "TEMP");
                    Add(address, OpCode.Multiply, product, ConvertOperand(instruction, 1), ConvertOperand(instruction, 2));
                    var accumulator = ConvertOperand(instruction, 3);
                    var fdest = ConvertOperand(instruction, 0);
                    switch (instruction.Mnemonic)
                    {
                        case Arm64Mnemonic.FMADD: Add(address, OpCode.Add, fdest, accumulator, product); break;
                        case Arm64Mnemonic.FMSUB: Add(address, OpCode.Subtract, fdest, accumulator, product); break;
                        case Arm64Mnemonic.FNMSUB: Add(address, OpCode.Subtract, fdest, product, accumulator); break;
                        default:
                            var sum = new Register(null, "TEMP2");
                            Add(address, OpCode.Add, sum, accumulator, product);
                            Add(address, OpCode.Negate, fdest, sum);
                            break;
                    }
                    break;
                }
            case Arm64Mnemonic.REV:
            case Arm64Mnemonic.REV16:
            case Arm64Mnemonic.REV32:
            case Arm64Mnemonic.CLZ:
            case Arm64Mnemonic.RBIT:
                {
                    Arm64ScalarBitOperations.Emit(instruction.Mnemonic, IsWRegister(instruction.Op0Reg),
                        ConvertOperand(instruction, 0), ConvertOperand(instruction, 1), context.AppContext, (op, operands) =>
                        {
                            var bit = Add(address, op, operands);
                            if (op is OpCode.ShiftLeft or OpCode.ShiftRightUnsigned) bit.IntegerShiftWidth = 64;
                            else if (op is OpCode.And or OpCode.Or or OpCode.Add or OpCode.Subtract) bit.IntegerArithmeticWidth = 64;
                        });
                    break;
                }
            case Arm64Mnemonic.MNEG:
            case Arm64Mnemonic.FNMUL:
                {
                    var dest = ConvertOperand(instruction, 0);
                    Add(address, OpCode.Multiply, dest, ConvertOperand(instruction, 1), ConvertOperand(instruction, 2));
                    Add(address, OpCode.Negate, dest, dest);
                    break;
                }
            case Arm64Mnemonic.MADD:
            case Arm64Mnemonic.MSUB:
                {
                    // rd = ra +/- rn * rm
                    var isAdd = instruction.Mnemonic == Arm64Mnemonic.MADD;
                    if (instruction.Mnemonic is Arm64Mnemonic.MADD or Arm64Mnemonic.MSUB
                        && instruction.Op0Reg is >= Arm64Register.W0 and <= Arm64Register.W31)
                    {
                        Arm64IntegerArithmetic.WordMultiplyAccumulate(ConvertOperand(instruction, 0), ConvertOperand(instruction, 1),
                            ConvertOperand(instruction, 2), ConvertOperand(instruction, 3), !isAdd, context.AppContext,
                            (op, operands) => { Add(address, op, operands).IntegerArithmeticWidth = 32; });
                        Add(address, OpCode.Convert, ConvertOperand(instruction, 0), context.AppContext.SystemTypes.SystemUInt32Type, ConvertOperand(instruction, 0));
                        break;
                    }
                    var temp = new Register(null, "TEMP");
                    var product = Add(address, OpCode.Multiply, temp, ConvertOperand(instruction, 1), ConvertOperand(instruction, 2));
                    var sum = Add(address, isAdd ? OpCode.Add : OpCode.Subtract, ConvertOperand(instruction, 0), ConvertOperand(instruction, 3), temp);
                    if (instruction.Mnemonic is Arm64Mnemonic.MADD or Arm64Mnemonic.MSUB)
                        product.IntegerArithmeticWidth = sum.IntegerArithmeticWidth = 64;
                    break;
                }
            case Arm64Mnemonic.EXTR:
                {
                    // dest = (rn:rm) >> lsb
                    var dest = ConvertOperand(instruction, 0);
                    var lsb = instruction.Op3Imm;

                    if (lsb == 0)
                    {
                        Add(address, OpCode.Move, dest, ConvertOperand(instruction, 2));
                        break;
                    }

                    var regSize = instruction.Op0Reg is >= Arm64Register.X0 and <= Arm64Register.X31 ? 64 : 32;
                    var temp = new Register(null, "TEMP");
                    var temp2 = new Register(null, "TEMP2");
                    Add(address, OpCode.ShiftRightUnsigned, temp, ConvertOperand(instruction, 2), Imm(lsb));
                    Add(address, OpCode.ShiftLeft, temp2, ConvertOperand(instruction, 1), Imm(regSize - lsb));
                    Add(address, OpCode.Or, dest, temp, temp2);
                    break;
                }
            case Arm64Mnemonic.SDIV:
                Add(address, OpCode.Divide, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1), ConvertOperand(instruction, 2));
                if (IsWRegister(instruction.Op0Reg))
                    Add(address, OpCode.Convert, ConvertOperand(instruction, 0), context.AppContext.SystemTypes.SystemUInt32Type, ConvertOperand(instruction, 0));
                break;
            case Arm64Mnemonic.FDIV:
                Add(address, OpCode.Divide, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1), ConvertOperand(instruction, 2));
                break;
            case Arm64Mnemonic.UDIV:
                Arm64IntegerArithmetic.UnsignedDivide(ConvertOperand(instruction, 0), ConvertOperand(instruction, 1), ConvertOperand(instruction, 2),
                    instruction.Op0Reg is >= Arm64Register.W0 and <= Arm64Register.W31, context.AppContext,
                    (op, operands) => Add(address, op, operands));
                if (IsWRegister(instruction.Op0Reg))
                    Add(address, OpCode.Convert, ConvertOperand(instruction, 0), context.AppContext.SystemTypes.SystemUInt32Type, ConvertOperand(instruction, 0));
                break;
            case Arm64Mnemonic.FADD:
                Add(address, OpCode.Add, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1), ConvertOperand(instruction, 2));
                break;
            case Arm64Mnemonic.FSUB:
                Add(address, OpCode.Subtract, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1), ConvertOperand(instruction, 2));
                break;
            case Arm64Mnemonic.BL:
                if (Utils.Arm64UnityColor32Helper.Find(context.AppContext, instruction.BranchTarget) is { } colorConversion)
                {
                    AddCallAt(instruction.BranchTarget, colorConversion);
                    break;
                }
                // modf(x, &integral): the integral part through the pointer, the fraction back
                if (Utils.Arm64ImportResolver.GetImportName(context.AppContext, instruction.BranchTarget) is { } modfImport && modfImport is "modf" or "modff"
                    && FindMathMethod(context, "Truncate", 1, modfImport == "modff") is { } truncate)
                {
                    // Math.Truncate is a synthetic call inside one native modf operation.
                    // Snapshot the native out pointer before that call: X0 is caller-saved,
                    // but the semantic store still targets the original argument. Keeping
                    // it in a private temporary lets frame analysis version the store before SSA.
                    var outputAddress = new Register(null, "MODF_OUTPUT_ADDRESS");
                    Add(address, OpCode.Move, outputAddress, new Register(null, "X0")).IntegerMoveWidth = 64;
                    var single = modfImport == "modff";
                    var scalar = single ? context.AppContext.SystemTypes.SystemSingleType : context.AppContext.SystemTypes.SystemDoubleType;
                    var integer = single ? context.AppContext.SystemTypes.SystemUInt32Type : context.AppContext.SystemTypes.SystemUInt64Type;
                    var input = new Register(null, "MODF_INPUT");
                    Add(address, OpCode.Convert, input, scalar, new Register(null, "V0"));
                    var integral = new Register(null, "TEMPMODF");
                    var truncateCall = Add(address, OpCode.Call, truncate, integral, input);
                    truncateCall.CallArgumentLayout = CallArgumentLayout.Signature;
                    if (single && truncate.ReturnType.FullName == "System.Double")
                        Add(address, OpCode.Convert, integral, scalar, integral);
                    // This semantic store is the complete out value promised by modf/modff, not an
                    // unannotated native transfer whose width a later pass may guess from the pointer.
                    Add(address, OpCode.Move, new MemoryOperand(outputAddress, null, 0), integral).AggregateStoreSize = single ? 4 : 8;
                    // Integral inputs (including infinities and either zero) return zero with
                    // the input sign. Subtraction alone loses -0 and turns infinity into NaN.
                    // NaNs compare unequal and retain their NaN result on the subtraction path.
                    var isIntegral = new Register(null, "MODF_IS_INTEGRAL");
                    Add(address, OpCode.CheckEqual, isIntegral, input, integral);
                    var integralBranch = Add(address, OpCode.ConditionalJump, Imm(address + 1), isIntegral);
                    Add(address, OpCode.Subtract, new Register(null, "V0"), input, integral).FloatingArithmeticWidth = single ? 32 : 64;
                    var fractionBranch = Add(address, OpCode.Jump, Imm(address + 2));
                    var signBits = new Register(null, "MODF_SIGN_BITS");
                    var integralLabel = Add(address + 1, OpCode.BitCast, signBits, integer, input, scalar);
                    Add(address + 1, OpCode.And, signBits, signBits, Imm(single ? 0x80000000L : long.MinValue));
                    Add(address + 1, OpCode.BitCast, new Register(null, "V0"), scalar, signBits, integer);
                    var fractionJoin = Add(address + 2, OpCode.Nop);
                    integralBranch.SetOperand(0, integralLabel);
                    fractionBranch.SetOperand(0, fractionJoin);
                    // The ABI result updates the low S/D view consumed by STR Q too.
                    // Unlike an architectural scalar write, a libm return does not
                    // prove that the remainder of Q0 is zero.
                    CaptureFloatingAliases(truncateCall, 0, scalar);
                    break;
                }

                // a function the compiler outlined from managed code (no metadata, no import): its body is the
                // caller's own code, lifted in place
                if (TryInlineOutlined(instruction, address, all, instructions, addresses, context))
                    break;

                if (TryImportedMath(instruction.BranchTarget)) break;

                AddCallAt(instruction.BranchTarget);

                // A call that never returns (throw helper) ends the block; what follows belongs to another path or another
                // function. No value is returned - naming the return register here would make the helper's result look
                // used, and the call resolver would then lower it to newobj instead of throw.
                if (prober.IsNoReturnTarget(instruction.BranchTarget))
                    Add(address, OpCode.Return);

                break;
            case Arm64Mnemonic.BLR:
                {
                    if (callPreanalysis.Calls.TryGetValue(instruction.Address, out var metadataCall) && metadataCall.IsMetadataTarget)
                    {
                        AddCallAt(metadataCall.Target.Address ?? 0, metadataCall.Methods[0]);
                        break;
                    }
                    if (callPreanalysis.Calls.TryGetValue(instruction.Address, out var knownIndirect)
                        && knownIndirect.Target.Address is { } directTarget
                        && (knownIndirect.Methods.Count > 0 || knownIndirect.Target.ImportName != null))
                    {
                        AddCallAt(directTarget);
                        break;
                    }
                    var call = Add(address, OpCode.IndirectCall, ConvertOperand(instruction, 0), new Register(null, "X0") /* return value */);
                    call.AddOperands(call.NativePrototype is { } indirectPrototype
                        ? Enumerable.Range(0, indirectPrototype.Parameters.Length).Select(i => (IOperand)new Register(null, $"X{i}")).ToArray()
                        : CallingConventions.ResolveForUnmanaged(context.AppContext, address));
                    call.CallArgumentLayout = call.NativePrototype == null ? CallArgumentLayout.NativeRegisters : CallArgumentLayout.Signature;
                    CaptureFloatingResult(call);
                    break;
                }
            case Arm64Mnemonic.BR:
                {
                    // A compact jump table lowers to a chain of equality checks on the case index
                    var rangeEnd = context.UnderlyingPointer + (ulong)context.RawBytes.Length;
                    if (siteAddress == null && prober.TryResolveJumpTable(all, index, context.UnderlyingPointer, rangeEnd, out var table) && table.IndexRegister != Arm64Register.INVALID)
                    {
                        var caseIndex = jumpTableIndexAtBranch.TryGetValue(index, out var snapshotAtBranch) ? snapshotAtBranch : Reg(table.IndexRegister);

                        // the entry load and the address arithmetic only served the branch: gone with it
                        foreach (var lifted in instructions)
                            if (lifted.Address != 0 && (lifted.Address == table.AddAddress || lifted.Address == table.EntryLoadAddress) && lifted.OpCode is OpCode.Move or OpCode.Add or OpCode.ShiftLeft
                                && !(lifted.Operands.Count > 0 && lifted.Operands[0] is Register { Name: { } snapshotName } && snapshotName.StartsWith("JTINDEX"))) // the case-index snapshot shares the load's address
                            {
                                lifted.OpCode = OpCode.Nop;
                                lifted.SetOperands();
                            }

                        for (var caseNumber = 0; caseNumber < table.Targets.Count; caseNumber++)
                        {
                            var target = table.Targets[caseNumber];

                            if (caseNumber == table.Targets.Count - 1)
                            {
                                Add(address, OpCode.Jump, Imm(target)); // the bounds check already excluded everything else
                                break;
                            }

                            var isCase = new Register(null, "TEMPCASE");
                            Add(address, OpCode.CheckEqual, isCase, caseIndex, Imm(caseNumber));
                            Add(address, OpCode.ConditionalJump, Imm(target), isCase);
                        }

                        break;
                    }

                    if (siteAddress == null && Arm64FunctionBoundaryProber.LooksLikeJumpTableRegister(all, index))
                    {
                        // unresolved jump table: nothing better than an indirect jump
                        var jump = Add(address, OpCode.IndirectJump, ConvertOperand(instruction, 0), new Register(null, "X0") /* return value */);
                        jump.AddOperands(CallingConventions.ResolveForUnmanaged(context.AppContext, address));
                        jump.CallArgumentLayout = CallArgumentLayout.NativeRegisters;
                        break;
                    }

                    if (callPreanalysis.Calls.TryGetValue(instruction.Address, out var metadataTail) && metadataTail.IsMetadataTarget)
                    {
                        AddCallAt(metadataTail.Target.Address ?? 0, metadataTail.Methods[0]);
                        AddReturn();
                        break;
                    }
                    if (callPreanalysis.Calls.TryGetValue(instruction.Address, out var knownTail)
                        && knownTail.Target.Address is { } tailTarget)
                    {
                        if (!IsOutsideCurrentCode(tailTarget, context))
                        {
                            Add(address, OpCode.Jump, Imm(tailTarget));
                            break;
                        }
                        if (knownTail.Methods.Count > 0 || knownTail.Target.ImportName != null)
                        {
                            AddCallAt(tailTarget);
                            AddReturn();
                            break;
                        }
                    }

                    // A tail call through a register (virtual dispatch): call it and return its result, which lets the
                    // vtable/interface resolvers treat it like any other indirect call
                    var tailCall = Add(address, OpCode.IndirectCall, ConvertOperand(instruction, 0), new Register(null, "X0") /* return value */);
                    tailCall.AddOperands(tailCall.NativePrototype is { } tailPrototype
                        ? Enumerable.Range(0, tailPrototype.Parameters.Length).Select(i => (IOperand)new Register(null, $"X{i}")).ToArray()
                        : CallingConventions.ResolveForUnmanaged(context.AppContext, address));
                    tailCall.CallArgumentLayout = tailCall.NativePrototype == null ? CallArgumentLayout.NativeRegisters : CallArgumentLayout.Signature;
                    CaptureFloatingResult(tailCall);
                    AddReturn();
                    break;
                }
            case Arm64Mnemonic.B:
            case Arm64Mnemonic.BC:
                {
                    var target = instruction.Mnemonic == Arm64Mnemonic.B ? instruction.BranchTarget : instruction.Op0PcRelImm;

                    if (instruction.MnemonicConditionCode != Arm64ConditionCode.NONE
                        && instruction.MnemonicConditionCode != Arm64ConditionCode.AL
                        && instruction.MnemonicConditionCode != Arm64ConditionCode.NV)
                    {
                        Add(address, OpCode.ConditionalJump, Imm(target), EmitCondition(instruction.MnemonicConditionCode));
                        break;
                    }

                    if (IsOutsideCurrentCode(target, context))
                    {
                        // An erratum patch island: execute the displaced instruction(s) here and carry on with the next instruction
                        if (siteAddress == null && prober.TryResolveBranchIsland(address, target, out var displaced))
                        {
                            foreach (var moved in displaced)
                                ConvertInstructionStatement(moved, all, index, instructions, addresses, context, address);

                            break;
                        }

                        // unconditional branch out of the method is a tail call (an outlined tail is lifted in place)
                        if (TryInlineOutlined(instruction, address, all, instructions, addresses, context, tailCall: true))
                            break;
                        if (!TryImportedMath(target)) AddCallAt(target);
                        AddReturn();
                    }
                    else
                    {
                        Add(address, OpCode.Jump, Imm(target));
                    }

                    break;
                }
            case Arm64Mnemonic.RET:
            case Arm64Mnemonic.RETAA:
            case Arm64Mnemonic.RETAB:
                if (_inlineReturnTarget is { } continuation)
                    Add(address, OpCode.Jump, Imm(continuation));
                else
                    AddReturn();
                break;
            case Arm64Mnemonic.CBZ:
            case Arm64Mnemonic.CBNZ:
                {
                    var target = (ulong)((long)address + instruction.Op1Imm);
                    var temp = new Register(null, "TEMP");

                    Add(address, OpCode.CheckEqual, temp, ConvertOperand(instruction, 0), Imm(0)).IntegerComparisonWidth
                        = instruction.Op0Reg is >= Arm64Register.W0 and <= Arm64Register.W31 ? 32 : 64;

                    if (instruction.Mnemonic == Arm64Mnemonic.CBNZ)
                        Add(address, OpCode.Not, temp, temp);

                    Add(address, OpCode.ConditionalJump, Imm(target), temp);
                    break;
                }
            case Arm64Mnemonic.TBZ:
            case Arm64Mnemonic.TBNZ:
                {
                    var target = (ulong)((long)address + instruction.Op2Imm);
                    var temp = new Register(null, "TEMP");

                    Add(address, OpCode.And, temp, ConvertOperand(instruction, 0), Imm(1L << (int)instruction.Op1Imm));
                    Add(address, OpCode.CheckEqual, temp, temp, Imm(0));

                    if (instruction.Mnemonic == Arm64Mnemonic.TBNZ)
                        Add(address, OpCode.Not, temp, temp);

                    Add(address, OpCode.ConditionalJump, Imm(target), temp);
                    break;
                }
            case Arm64Mnemonic.CSEL:
            case Arm64Mnemonic.FCSEL:
                EmitConditionalAssign(instruction.FinalOpConditionCode,
                    () => Add(address, OpCode.Move, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1)),
                    falseAddress => Add(falseAddress, OpCode.Move, ConvertOperand(instruction, 0), ConvertOperand(instruction, 2)));
                break;
            case Arm64Mnemonic.CSINC:
                EmitConditionalAssign(instruction.FinalOpConditionCode,
                    () => Add(address, OpCode.Move, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1)),
                    falseAddress => Add(falseAddress, OpCode.Add, ConvertOperand(instruction, 0), ConvertOperand(instruction, 2), Imm(1)));
                break;
            case Arm64Mnemonic.CSINV:
                EmitConditionalAssign(instruction.FinalOpConditionCode,
                    () => Add(address, OpCode.Move, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1)),
                    falseAddress => Add(falseAddress, OpCode.Xor, ConvertOperand(instruction, 0), ConvertOperand(instruction, 2), Imm(-1L)));
                break;
            case Arm64Mnemonic.CSNEG:
                EmitConditionalAssign(instruction.FinalOpConditionCode,
                    () => Add(address, OpCode.Move, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1)),
                    falseAddress => Add(falseAddress, OpCode.Negate, ConvertOperand(instruction, 0), ConvertOperand(instruction, 2)));
                break;
            case Arm64Mnemonic.CSET:
                Add(address, OpCode.Move, ConvertOperand(instruction, 0), EmitCondition(instruction.FinalOpConditionCode));
                break;
            case Arm64Mnemonic.CSETM:
                EmitConditionalAssign(instruction.FinalOpConditionCode,
                    () => Add(address, OpCode.Move, ConvertOperand(instruction, 0), Imm(-1L)),
                    falseAddress => Add(falseAddress, OpCode.Move, ConvertOperand(instruction, 0), Imm(0)));
                break;
            case Arm64Mnemonic.CINC:
                EmitConditionalAssign(instruction.FinalOpConditionCode,
                    () => Add(address, OpCode.Add, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1), Imm(1)),
                    falseAddress => Add(falseAddress, OpCode.Move, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1)));
                break;
            case Arm64Mnemonic.CNEG:
                EmitConditionalAssign(instruction.FinalOpConditionCode,
                    () => Add(address, OpCode.Negate, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1)),
                    falseAddress => Add(falseAddress, OpCode.Move, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1)));
                break;
            case Arm64Mnemonic.CINV:
                EmitConditionalAssign(instruction.FinalOpConditionCode,
                    () => Add(address, OpCode.Xor, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1), Imm(-1L)),
                    falseAddress => Add(falseAddress, OpCode.Move, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1)));
                break;
            case Arm64Mnemonic.NOP:
            // pointer auth and branch target hints are meaningless for analysis but might be jump targets
            case Arm64Mnemonic.BTI:
            case Arm64Mnemonic.BTI_C:
            case Arm64Mnemonic.BTI_J:
            case Arm64Mnemonic.BTI_JC:
            case Arm64Mnemonic.PACIASP:
            case Arm64Mnemonic.PACIBSP:
            case Arm64Mnemonic.AUTIASP:
            case Arm64Mnemonic.AUTIBSP:
                Add(address, OpCode.Nop);
                break;
            case Arm64Mnemonic.BRK:
            case Arm64Mnemonic.UDF:
                Add(address, OpCode.NativeTrap, new StringLiteral(instruction.ToString()));
                break;
            case Arm64Mnemonic.MRS:
                // system register read (thread pointer etc), value is opaque to analysis
                Add(address, OpCode.Move, ConvertOperand(instruction, 0), new Register(null, "SYSREG"));
                break;
            default:
                if (!TryLiftUndecoded(instruction, address, context, Add))
                    Add(address, OpCode.NotImplemented, new StringLiteral($"Instruction {instruction.Mnemonic} not yet implemented."));
                break;
        }

        // Both arms of a W conditional select define a zero-extended native word.
        // Preserve that contract across the synthetic phi, whose managed type can be signed.
        if (IsWRegister(instruction.Op0Reg) && instruction.Mnemonic is Arm64Mnemonic.CSEL or Arm64Mnemonic.CSINC
            or Arm64Mnemonic.CSINV or Arm64Mnemonic.CSNEG or Arm64Mnemonic.CINC or Arm64Mnemonic.CINV or Arm64Mnemonic.CNEG or Arm64Mnemonic.CSETM)
            Add(address + 2, OpCode.Convert, ConvertOperand(instruction, 0), context.AppContext.SystemTypes.SystemUInt32Type, ConvertOperand(instruction, 0));

        // any register write invalidates a tracked ADRP page address (ADRP itself just set one)
        if (instruction.Mnemonic != Arm64Mnemonic.ADRP && instruction.Op0Kind == Arm64OperandKind.Register)
            adrpOffsets!.Remove(NormalizeRegister(instruction.Op0Reg));
        if (instruction.Mnemonic is Arm64Mnemonic.LDP or Arm64Mnemonic.LDNP or Arm64Mnemonic.LDPSW)
            adrpOffsets!.Remove(NormalizeRegister(instruction.Op1Reg));
        if (instruction.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR)
        {
            for (var n = 0; n <= 18; n++) adrpOffsets!.Remove("X" + n);
            adrpOffsets!.Remove("X30"); // BL/BLR replace LR independently of the callee's ABI effects.
        }
        if (instruction.MemIndexMode != Arm64MemoryIndexMode.Offset && instruction.MemBase != Arm64Register.INVALID)
            adrpOffsets!.Remove(NormalizeRegister(instruction.MemBase));
    }

    /// <summary>
    /// A load from read-only data is a compile-time constant (a float/double literal, or a table entry): read it
    /// and give the width the destination register implies. Returns null if the address is not read-only or the
    /// destination is a vector register.
    /// </summary>
    private static IOperand? ReadConstant(ApplicationAnalysisContext appContext, ulong address, Arm64Instruction load)
    {
        var binary = appContext.Binary;
        var access=Arm64MemoryAccessWidth.Describe(load);
        if (address == 0 || !binary.IsLittleEndian || access is null || access.Ordered
            || !binary.IsReadOnlyVirtualAddress(address) || !binary.IsReadOnlyVirtualAddress(address+(ulong)access.ByteCount-1)
            || !binary.TryMapVirtualAddressToRaw(address, out var raw) || raw < 0)
            return null;

        var content = binary.GetRawBinaryContent();
        return raw+access.ByteCount<=content.Length
            ? Arm64ConstantLoad.Read(content.Slice((int)raw,access.ByteCount),load) : null;
    }

    private static (long Low, long High)? ReadQuadConstant(ApplicationAnalysisContext appContext, ulong address)
    {
        var binary = appContext.Binary;
        if (address == 0 || !binary.IsReadOnlyVirtualAddress(address) || !binary.TryMapVirtualAddressToRaw(address, out var raw) || raw < 0)
            return null;

        var content = binary.GetRawBinaryContent();
        if (raw + 16 > content.Length)
            return null;

        return (BitConverter.ToInt64(content.Slice((int)raw, 8)), BitConverter.ToInt64(content.Slice((int)raw + 8, 8)));
    }

    /// <summary>
    /// Lowers a scalar floating-point instruction with no ISIL equivalent to a call of the corlib method it
    /// implements (fsqrt = Math.Sqrt, frintm = Math.Floor, ...), when the metadata still has that method.
    /// </summary>
    // The concrete instantiation a shared generic call is made for: the hidden MethodInfo argument register is
    // loaded from a GOT slot (adrp + ldr [page+off] + ldr [slot]) that names a method usage global
    private static MethodAnalysisContext? ResolveHiddenMethodInfo(MethodAnalysisContext context, List<Arm64Instruction> all, int callIndex, MethodAnalysisContext callee)
    {
        var hidden = (callee.IsStatic ? 0 : 1) + callee.Parameters.Count;
        if (hidden > 7)
            return null;

        var hiddenRegister = hidden;
        // find the last write of x<hidden> before the call: ldr x<hidden>, [x<g>] (or [x<g> + off])
        for (var i = callIndex - 1; i >= 0 && i >= callIndex - 24; i--)
        {
            var insn = all[i];
            if (insn.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR)
            {
                Logging.Logger.VerboseNewline($"pair: {callee.Name} hidden x{hidden}: earlier call at {i}", "Pair");
                return null; // an earlier call clobbers the argument registers
            }
            if (insn.Op0Kind != Arm64OperandKind.Register || RegisterNumber(insn.Op0Reg) != hiddenRegister || insn.Op0Reg is Arm64Register.X31 or Arm64Register.W31)
                continue;

            if (insn.Mnemonic != Arm64Mnemonic.LDR || insn.MemBase == Arm64Register.INVALID)
            {
                Logging.Logger.VerboseNewline($"pair: {callee.Name} hidden x{hidden}: defined by {insn}", "Pair");
                return null;
            }

            var slot = PageAddressOf(all, i, insn.MemBase, (ulong)insn.MemOffset);
            if (slot == null)
            {
                Logging.Logger.VerboseNewline($"pair: {callee.Name} hidden x{hidden}: base {insn.MemBase} of {insn} not a page", "Pair");
                return null;
            }

            var libContext = context.AppContext.LibCpp2IlContext;
            var global = Analysis.MetadataResolver.ResolveGotIndirection(libContext, slot.Value) ?? slot.Value;
            var usage = libContext.GetMethodGlobalByAddress(global);
            if (usage?.Type is not (LibCpp2IL.MetadataUsageType.MethodDef or LibCpp2IL.MetadataUsageType.MethodRef))
            {
                Logging.Logger.VerboseNewline($"pair: {callee.Name} hidden x{hidden}: slot 0x{slot.Value:X} global 0x{global:X} usage {usage?.Type.ToString() ?? "none"}", "Pair");
                return null;
            }

            var resolved = context.AppContext.ResolveContextForMethod(usage);
            Logging.Logger.VerboseNewline($"pair: {callee.Name} -> {resolved?.FullName} returns {resolved?.ReturnType?.FullName}", "Pair");
            return resolved;
        }

        Logging.Logger.VerboseNewline($"pair: {callee.Name} hidden x{hidden}: no definition found", "Pair");
        return null;
    }

    // The absolute address a register holds at all[at] when it was built as adrp page (+ ldr [page + off] one level of GOT)
    private static ulong? PageAddressOf(List<Arm64Instruction> all, int at, Arm64Register register, ulong offset)
    {
        // a GOT base often sits in a callee-saved register loaded once near the method's start
        for (var i = at - 1; i >= 0; i--)
        {
            var insn = all[i];
            if (insn.Op0Kind != Arm64OperandKind.Register || RegisterNumber(insn.Op0Reg) != RegisterNumber(register))
                continue;

            return insn.Mnemonic switch
            {
                Arm64Mnemonic.ADRP => (ulong)((long)(insn.Address & ~0xFFFUL) + insn.Op1Imm) + offset,
                Arm64Mnemonic.LDR when insn.MemBase != Arm64Register.INVALID && offset == 0 => PageAddressOf(all, i, insn.MemBase, (ulong)insn.MemOffset) is { } inner ? inner : null,
                Arm64Mnemonic.ADD when insn.Op1Kind == Arm64OperandKind.Register && insn.Op2Kind == Arm64OperandKind.Immediate => PageAddressOf(all, i, insn.Op1Reg, (ulong)insn.Op2Imm + offset),
                _ => null
            };
        }

        return null;
    }

    // Whether the straight-line code after the call at all[index] reads x1/w1 before anything writes it
    private static bool ReadsX1BeforeWrite(List<Arm64Instruction> all, int index)
    {
        for (var i = index + 1; i < all.Count && i <= index + 12; i++)
        {
            var insn = all[i];
            static bool IsX1(Arm64Register r) => r is Arm64Register.X1 or Arm64Register.W1;

            // a compare-and-branch on x1 is a read of it
            if (insn.Mnemonic is Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ)
                return insn.Op0Kind == Arm64OperandKind.Register && IsX1(insn.Op0Reg);

            if (insn.Mnemonic is Arm64Mnemonic.B or Arm64Mnemonic.BL or Arm64Mnemonic.BLR or Arm64Mnemonic.BR or Arm64Mnemonic.RET)
                return false;

            var writesDestination = insn.Mnemonic is not (Arm64Mnemonic.STR or Arm64Mnemonic.STUR or Arm64Mnemonic.STRB or Arm64Mnemonic.STRH or Arm64Mnemonic.STP or Arm64Mnemonic.CMP or Arm64Mnemonic.CMN or Arm64Mnemonic.TST);
            if (writesDestination && insn.Op0Kind == Arm64OperandKind.Register && IsX1(insn.Op0Reg))
                return false;

            if (!writesDestination && insn.Op0Kind == Arm64OperandKind.Register && IsX1(insn.Op0Reg))
                return true;
            if (insn.Op1Kind == Arm64OperandKind.Register && IsX1(insn.Op1Reg)) return true;
            if (insn.Op2Kind == Arm64OperandKind.Register && IsX1(insn.Op2Reg)) return true;
            if (insn.Op3Kind == Arm64OperandKind.Register && IsX1(insn.Op3Reg)) return true;
            if (IsX1(insn.MemBase) || IsX1(insn.MemAddendReg)) return true;
        }

        return false;
    }

    private static Arm64Register FindJumpTableIndexRegister(Arm64Instruction load) => load.MemAddendReg;

    // the enum values are not laid out by register number, so go by the name (X1/W1/V1 -> 1, SP/XZR -> -1)
    private static int RegisterNumber(Arm64Register register)
    {
        var name = register.ToString();
        if (name.Length < 2 || name[0] is not ('X' or 'W' or 'V' or 'D' or 'S' or 'Q' or 'H' or 'B'))
            return -1;
        return int.TryParse(name[1..], out var number) ? number : -1;
    }

    private sealed class JumpTableSnapshots
    {
        public readonly Dictionary<int, (Register Snapshot, Arm64Register IndexRegister)> AtLoad = new();
        public readonly Dictionary<int, Register> AtBranch = new();

        public static JumpTableSnapshots For(MethodAnalysisContext context, List<Arm64Instruction> all, Arm64FunctionBoundaryProber prober)
        {
            if (context.GetExtraData<JumpTableSnapshots>("Arm64JumpTableSnapshots") is { } cached)
                return cached;

            var result = new JumpTableSnapshots();
            var rangeEnd = context.UnderlyingPointer + (ulong)context.RawBytes.Length;
            for (var b = 0; b < all.Count; b++)
            {
                if (all[b].Mnemonic != Arm64Mnemonic.BR || !prober.TryResolveJumpTable(all, b, context.UnderlyingPointer, rangeEnd, out var found) || found.IndexRegister == Arm64Register.INVALID)
                    continue;

                for (var l = b - 1; l >= 0 && l >= b - 12; l--)
                {
                    var load = all[l];
                    if (load.Mnemonic is Arm64Mnemonic.LDRB or Arm64Mnemonic.LDRH or Arm64Mnemonic.LDRSB or Arm64Mnemonic.LDRSH or Arm64Mnemonic.LDRSW or Arm64Mnemonic.LDR
                        && load.MemAddendReg != Arm64Register.INVALID && RegisterNumber(load.MemAddendReg) == RegisterNumber(found.IndexRegister))
                    {
                        var snapshot = new Register(null, "JTINDEX" + result.AtLoad.Count);
                        result.AtLoad[l] = (snapshot, found.IndexRegister);
                        result.AtBranch[b] = snapshot;
                        Logging.Logger.VerboseNewline($"jump table in {context.FullName}: index {found.IndexRegister} snapshot at {load} (addend reg {load.MemAddendReg})", "JT");
                        break;
                    }
                }
            }

            context.PutExtraData("Arm64JumpTableSnapshots", result);
            return result;
        }
    }

    /// <summary>The Math/MathF (or injected helper) method of that name and arity on the scalar type.</summary>
    internal static MethodAnalysisContext? FindMathMethod(MethodAnalysisContext context, string name, int arity, bool isSingle)
    {
        var index = Cpp2IL.Core.Model.MetadataQueryIndex.GetOrCreate(context.AppContext);
        var scalarTypeName = isSingle ? "System.Single" : "System.Double";

        // corlib first (MathF for singles, then Math), then the helpers IL recovery injects for what IL2CPP stripped
        var candidates = new List<TypeAnalysisContext?>
        {
            isSingle ? index.FindType("System.MathF") : null,
            index.FindType("System.Math"),
            context.DeclaringType?.DeclaringAssembly.GetTypeByFullName(IlGenerator.HelpersFullName),
        };

        MethodAnalysisContext? method = null;
        foreach (var mathType in candidates)
        {
            if (mathType == null)
                continue;

            method = mathType.Methods.FirstOrDefault(m => m.Name == name && m.IsStatic && m.Parameters.Count == arity
                && m.Parameters.All(p => p.ParameterType.FullName == scalarTypeName))
                ?? (isSingle ? mathType.Methods.FirstOrDefault(m => m.Name == name && m.IsStatic && m.Parameters.Count == arity
                    && m.Parameters.All(p => p.ParameterType.FullName == "System.Double")) : null);

            if (method != null)
                break;
        }

        return method;
    }

    // A vector-arrangement data-processing instruction (fmul v1.2s, v8.2s, v8.2s; faddp s1, v1.2s; dup v0.2d, x10):
    // lifted as a call to the injected Cpp2ILHelpers.Simd<mnemonic><arity>(object...) helper, since IL has no vectors.
    // A lane read into a scalar (dup s0, v1.s[1]) is a plain move of that lane register.
    private static bool TryLiftSimd(Arm64Instruction instruction, ulong address, MethodAnalysisContext context, Func<ulong, OpCode, List<IOperand>, Instruction> add)
    {
        if (TryReadNativeWord(instruction, context, out var word)
            && (Arm64VectorImmediateLifter.TryLift(word, address, add)
                || Arm64VectorGpCopyLifter.TryLift(word, address, context, add)
                || Arm64VectorLaneLifter.TryLift(word, address, context, add)
                || Arm64VectorBitLifter.TryLift(word, address, context, add)
                || Arm64VectorWordLifter.TryLift(word, address, context, add))) return true;

        // Disarm currently reports this vector FNEG encoding as UNIMPLEMENTED.
        // Match only the two single-precision lanes; all opcode/size/Q bits remain fixed.
        if (TryReadNativeWord(instruction, context, out var negateWord)
            && (negateWord & 0xFFFFFC00U) == 0x2EA0F800U
            && context.DeclaringType?.DeclaringAssembly.GetTypeByFullName(IlGenerator.HelpersFullName)?.Methods
                .FirstOrDefault(m => m.Name == "SimdFNEG1") is { } negate)
        {
            var destination = $"V{negateWord & 31U}";
            var source = $"V{(negateWord >> 5) & 31U}";
            var operation = add(address, OpCode.Call, [negate, new Register(null, destination), new Register(null, source)]);
            operation.NativeSimdOperation = new(2, 32, null, null);
            EmitLowVectorAliases(address, destination, add);
            return true;
        }

        // Advanced SIMD FMOV Vd.2S/4S,#imm: Disarm exposes the integer immediate as zero.
        // Decode only op=0/cmode=1111, publish the low IEEE pair, then preserve Q semantics.
        if (TryReadNativeWord(instruction, context, out var immediateWord)
            && (immediateWord & 0xBFF8FC00U) == 0x0F00F400U)
        {
            var imm8 = ((immediateWord >> 16) & 7U) << 5 | ((immediateWord >> 5) & 31U);
            var laneBits = (imm8 & 0x80U) << 24 | ((~imm8 >> 6) & 1U) << 30
                | ((imm8 & 0x40U) != 0 ? 0x3E000000U : 0U) | (imm8 & 0x3FU) << 19;
            var register = $"V{immediateWord & 31U}";
            var packedBits = unchecked((long)((ulong)laneBits << 32 | laneBits));
            add(address, OpCode.Move, [new Register(null, register), new Immediate(packedBits)]);
            if ((immediateWord & 0x40000000U) == 0)
                EmitLowVectorAliases(address, register, add);
            else
            {
                add(address, OpCode.Move, [new Register(null, register + "_L"), new Immediate(packedBits)]);
                add(address, OpCode.Move, [new Register(null, register + "_H"), new Immediate(packedBits)]);
            }
            return true;
        }

        var mnemonic = instruction.Mnemonic.ToString();
        var vector = instruction.Op0Arrangement != Arm64ArrangementSpecifier.None || instruction.Op1Arrangement != Arm64ArrangementSpecifier.None
                     || instruction.Op2Arrangement != Arm64ArrangementSpecifier.None || instruction.Op3Arrangement != Arm64ArrangementSpecifier.None;

        if (instruction.Mnemonic is Arm64Mnemonic.INS or Arm64Mnemonic.MOV
            && instruction.Op0Kind == Arm64OperandKind.VectorRegisterElement && instruction.Op1Kind == Arm64OperandKind.VectorRegisterElement
            && instruction.Op0VectorElement.Width == Arm64VectorElementWidth.S && instruction.Op1VectorElement.Width == Arm64VectorElementWidth.S
            && instruction.Op0VectorElement.Index is >= 0 and < 4 && instruction.Op1VectorElement.Index is >= 0 and < 4
            && context.DeclaringType?.DeclaringAssembly.GetTypeByFullName(IlGenerator.HelpersFullName)?.Methods
                .FirstOrDefault(m => m.Name == "SimdINSERTS4") is { } insert)
        {
            // Both sources refer to the old physical registers. SSA captures them before
            // defining the complete updated low pair, including self-register insertions.
            var high = instruction.Op0VectorElement.Index >= 2;
            var destination = high ? QuadHalf(instruction.Op0Reg, 1) : Reg(instruction.Op0Reg);
            var source = instruction.Op1VectorElement.Index >= 2 ? QuadHalf(instruction.Op1Reg, 1) : Reg(instruction.Op1Reg);
            var insertedPair = add(address, OpCode.Call, [insert, destination, destination, source,
                new Immediate(instruction.Op0VectorElement.Index % 2), new Immediate(instruction.Op1VectorElement.Index % 2)]);
            insertedPair.NativeSimdOperation = new(2, 32, null, null);
            if (!high) add(address, OpCode.Move, [QuadHalf(instruction.Op0Reg, 0), destination]);
            else if (context.DeclaringType.DeclaringAssembly.GetTypeByFullName(IlGenerator.HelpersFullName)?.Methods
                .FirstOrDefault(m => m.Name == "SimdJOINPAIRS2") is { } combine)
                add(address, OpCode.Call, [combine, Reg(instruction.Op0Reg), QuadHalf(instruction.Op0Reg, 0), destination])
                    .NativeSimdOperation = new(4, 32, null, null);
            // INS preserves every other lane, including the other half of the Q register.
            return true;
        }

        if (instruction.Mnemonic is Arm64Mnemonic.DUP or Arm64Mnemonic.MOV && !vector
            && instruction.Op0Reg is >= Arm64Register.S0 and <= Arm64Register.S31
            && instruction.Op1Kind == Arm64OperandKind.VectorRegisterElement)
        {
            if (instruction.Op1VectorElement.Width == Arm64VectorElementWidth.S
                && context.DeclaringType?.DeclaringAssembly.GetTypeByFullName(IlGenerator.HelpersFullName)?.Methods
                    .FirstOrDefault(m => m.Name == "SimdEXTRACTS2") is { } extract)
            {
                add(address, OpCode.Call, [extract, ConvertOperandStatic(instruction, 0), Reg(instruction.Op1Reg),
                    new Immediate(instruction.Op1VectorElement.Index)]);
                return true;
            }
            add(address, OpCode.Move, [ConvertOperandStatic(instruction, 0), ConvertOperandStatic(instruction, 1)]);
            return true;
        }

        if (!vector || !Utils.SimdHelperCatalog.Mnemonics.TryGetValue(mnemonic, out var arities))
            return false;

        if ((instruction.Op0Arrangement == Arm64ArrangementSpecifier.FourS
                && instruction.Mnemonic is Arm64Mnemonic.UZP1 or Arm64Mnemonic.ZIP1
            || instruction.Mnemonic == Arm64Mnemonic.EXT && TryReadNativeWord(instruction, context, out var extractWord)
                && (extractWord & 0xFFE08400U) == 0x6E000000U && instruction.Op3Imm is >= 0 and < 16 && instruction.Op3Imm % 4 == 0)
            && context.DeclaringType?.DeclaringAssembly.GetTypeByFullName(IlGenerator.HelpersFullName) is { } shuffleHelpers
            && shuffleHelpers.Methods.FirstOrDefault(m => m.Name == "SimdPAIR2") is { } pairHelper
            && shuffleHelpers.Methods.FirstOrDefault(m => m.Name == "SimdJOINPAIRS2") is { } joinHelper)
        {
            int[] lanes = instruction.Mnemonic switch
            {
                Arm64Mnemonic.UZP1 => [0, 2, 4, 6], Arm64Mnemonic.ZIP1 => [0, 4, 1, 5],
                _ => Enumerable.Range((int)instruction.Op3Imm / 4, 4).ToArray()
            };
            IOperand LaneSource(int lane)
            {
                var parent = lane < 4 ? instruction.Op1Reg : instruction.Op2Reg;
                return lane % 4 < 2 ? Reg(parent) : QuadHalf(parent, 1);
            }
            var halves = new[] { new Register(null, "SHUFFLE_L"), new Register(null, "SHUFFLE_H") };
            for (var half = 0; half < 2; half++)
                add(address, OpCode.Call, [pairHelper, halves[half], LaneSource(lanes[half * 2]), LaneSource(lanes[half * 2 + 1])])
                    .NativeSimdOperation = new(2, 32, lanes[half * 2] % 2, lanes[half * 2 + 1] % 2);
            add(address, OpCode.Move, [QuadHalf(instruction.Op0Reg, 0), halves[0]]);
            add(address, OpCode.Move, [QuadHalf(instruction.Op0Reg, 1), halves[1]]);
            add(address, OpCode.Call, [joinHelper, Reg(instruction.Op0Reg), halves[0], halves[1]])
                .NativeSimdOperation = new(4, 32, null, null);
            return true;
        }

        // a 64-bit scalar splat into a Q register: both halves, which the 16-byte store reads as lanes
        if (instruction.Mnemonic is Arm64Mnemonic.DUP or Arm64Mnemonic.MOVI && instruction.Op0Arrangement == Arm64ArrangementSpecifier.TwoD
            && instruction.Op1Kind is Arm64OperandKind.Register or Arm64OperandKind.Immediate)
        {
            var splat = ConvertOperandStatic(instruction, 1);
            add(address, OpCode.Move, [QuadHalf(instruction.Op0Reg, 0), splat]);
            add(address, OpCode.Move, [QuadHalf(instruction.Op0Reg, 1), splat]);
            add(address, OpCode.Move, [ConvertOperandStatic(instruction, 0), splat]);
            return true;
        }

        var arity = 0;
        if (instruction.Op1Kind != Arm64OperandKind.None) arity++;
        if (instruction.Op2Kind != Arm64OperandKind.None) arity++;
        if (instruction.Op3Kind != Arm64OperandKind.None) arity++;
        if (!arities.Contains(arity))
            return false;

        var helper = context.DeclaringType?.DeclaringAssembly.GetTypeByFullName(IlGenerator.HelpersFullName)?.Methods
            .FirstOrDefault(m => m.Name == Utils.SimdHelperCatalog.NameOf(mnemonic, arity));
        if (helper == null)
            return false;

        if (instruction.Op0Arrangement == Arm64ArrangementSpecifier.FourS
            && instruction.Mnemonic is Arm64Mnemonic.FMUL or Arm64Mnemonic.FADD or Arm64Mnemonic.FSUB or Arm64Mnemonic.FDIV
            && context.DeclaringType?.DeclaringAssembly.GetTypeByFullName(IlGenerator.HelpersFullName)?.Methods
                .FirstOrDefault(m => m.Name == "SimdJOINPAIRS2") is { } join)
        {
            // Two explicit 64-bit snapshots retain all four lanes. Compute both results
            // before assigning physical aliases: Rd may also supply an input/broadcast.
            var halves = new[] { new Register(null, "SIMD_RESULT_L"), new Register(null, "SIMD_RESULT_H") };
            for (var half = 0; half < 2; half++)
            {
                IOperand Source(int index)
                {
                    var kind = index == 1 ? instruction.Op1Kind : instruction.Op2Kind;
                    var register = index == 1 ? instruction.Op1Reg : instruction.Op2Reg;
                    var element = index == 1 ? instruction.Op1VectorElement : instruction.Op2VectorElement;
                    return kind == Arm64OperandKind.VectorRegisterElement
                        ? element.Index < 2 ? Reg(register) : QuadHalf(register, 1)
                        : QuadHalf(register, half);
                }
                var part = add(address, OpCode.Call, [helper, halves[half], Source(1), Source(2)]);
                part.NativeSimdOperation = new(2, 32,
                    instruction.Op1Kind == Arm64OperandKind.VectorRegisterElement ? instruction.Op1VectorElement.Index % 2 : null,
                    instruction.Op2Kind == Arm64OperandKind.VectorRegisterElement ? instruction.Op2VectorElement.Index % 2 : null);
            }
            add(address, OpCode.Move, [QuadHalf(instruction.Op0Reg, 0), halves[0]]);
            add(address, OpCode.Move, [QuadHalf(instruction.Op0Reg, 1), halves[1]]);
            add(address, OpCode.Call, [join, Reg(instruction.Op0Reg), halves[0], halves[1]]).NativeSimdOperation = new(4, 32, null, null);
            return true;
        }

        var operands = new List<IOperand> { helper, ConvertOperandStatic(instruction, 0) };
        for (var i = 1; i <= arity; i++)
            operands.Add(ConvertOperandStatic(instruction, i));
        var lifted = add(address, OpCode.Call, operands);
        if (instruction.Op0Arrangement == Arm64ArrangementSpecifier.TwoS
            && instruction.Mnemonic is Arm64Mnemonic.FMUL or Arm64Mnemonic.FADD or Arm64Mnemonic.FSUB or Arm64Mnemonic.FDIV
                or Arm64Mnemonic.FNEG or Arm64Mnemonic.FABD or Arm64Mnemonic.DUP)
            lifted.NativeSimdOperation = new(2, 32,
                instruction.Op1Kind == Arm64OperandKind.VectorRegisterElement ? instruction.Op1VectorElement.Index
                    : instruction.Mnemonic == Arm64Mnemonic.DUP ? 0 : null,
                instruction.Op2Kind == Arm64OperandKind.VectorRegisterElement ? instruction.Op2VectorElement.Index : null,
                instruction.Mnemonic == Arm64Mnemonic.DUP && instruction.Op1Kind == Arm64OperandKind.Register
                    && instruction.Op1Reg is >= Arm64Register.W0 and <= Arm64Register.W31);
        if (lifted.NativeSimdOperation != null)
        {
            if (instruction.Op1Kind == Arm64OperandKind.VectorRegisterElement) lifted.SetOperand(2, Reg(instruction.Op1Reg));
            if (instruction.Op2Kind == Arm64OperandKind.VectorRegisterElement) lifted.SetOperand(3, Reg(instruction.Op2Reg));
        }
        if (instruction.Op0Arrangement == Arm64ArrangementSpecifier.TwoS)
            EmitLowVectorAliases(address, NormalizeRegister(instruction.Op0Reg), add);
        return true;
    }

    private static void EmitLowVectorAliases(ulong address, string register, Func<ulong, OpCode, List<IOperand>, Instruction> add)
    {
        // A 64-bit vector result is also the low half used by STR Q; Q=0 clears the upper half.
        // Without these edges a spill reads an old/undefined half and DCE drops the real producer.
        add(address, OpCode.Move, [new Register(null, register + "_L"), new Register(null, register)]);
        add(address, OpCode.Move, [new Register(null, register + "_H"), new Immediate(0)]);
    }

    private static void EmitScalarVectorAliases(ulong address, Register scalar, bool single,
        Func<ulong, OpCode, List<IOperand>, Instruction> add)
    {
        // Every scalar producer uses the same numeric snapshot representation. Mixing
        // float aliases with UInt64 bitcasts at CFG joins creates ill-typed phis. The
        // explicit S/D write width retains the exact physical bits for SIMD consumers:
        // S defines its low word and zeroes the next word; D defines all low 64 bits.
        add(address, OpCode.Move, [new Register(null, scalar.Name + "_L"), scalar])
            .FloatingMoveWidth = single ? 32 : 64;
        add(address, OpCode.Move, [new Register(null, scalar.Name + "_H"), new Immediate(0)]);
    }

    private static bool IsExtendedAddSubtractEncoding(Arm64Instruction instruction, MethodAnalysisContext context)
        => TryReadNativeWord(instruction, context, out var word)
            ? (word & 0x1FE00000U) == 0x0B200000U
            : instruction.FinalOpExtendType != Arm64ExtendType.NONE;

    // The outlined inliner strips the callee's fixed frame and rebases its accesses;
    // it does not save/restore an explicit SP value. Register-based SP assignments
    // (including a frame-pointer restore) and WSP truncation cannot cross that boundary.
    // Keep the original call until the inliner models a separate callee SP lifetime.
    internal static bool HasUnmodeledInlineStackPointerWrite(Arm64Instruction instruction, MethodAnalysisContext context)
    {
        if (instruction.Mnemonic == Arm64Mnemonic.MOV
            && TryReadNativeWord(instruction, context, out var moveEncoding)
            && (moveEncoding & 0x7FFFFC00U) == 0x11000000U && (moveEncoding & 31) == 31)
            return (moveEncoding & 0x80000000U) == 0 || ((moveEncoding >> 5) & 31) != 31;

        if (instruction.Mnemonic is not (Arm64Mnemonic.ADD or Arm64Mnemonic.SUB)
            || !IsReg31(instruction.Op0Reg)
            || instruction.Op2Kind != Arm64OperandKind.Immediate && !IsExtendedAddSubtractEncoding(instruction, context))
            return false;
        return instruction.Op0Reg != Arm64Register.X31 || instruction.Op1Reg != Arm64Register.X31
            || instruction.Op2Kind != Arm64OperandKind.Immediate;
    }

    /// <summary>
    /// A <c>bl</c> to an address that is no managed method, no import and no runtime helper is a piece of the caller
    /// the compiler outlined (a cold path, a merged tail). Its instructions are lifted here in the caller's place:
    /// the prologue/epilogue is dropped (with the clobbered callee-saved registers renamed so the caller's values
    /// survive), and its returns jump to the instruction after the call. Bodies that touch the stack beyond that
    /// prologue, or that hold jump tables, are left as calls.
    /// </summary>
    private bool TryInlineOutlined(Arm64Instruction call, ulong address, List<Arm64Instruction> callerBody, List<Instruction> instructions, List<ulong> addresses, MethodAnalysisContext context, bool tailCall = false)
    {
        if (_inlineDepth > 0)
            return false; // one level only
        var target = call.BranchTarget;
        var app = context.AppContext;
        if (target == 0 || app.MethodsByAddress.ContainsKey(target) || Utils.Arm64ImportResolver.GetImportName(app, target) != null)
            return false;
        var trace = System.Environment.GetEnvironmentVariable("CPP2IL_OUTLINE_TRACE") != null;
        if (Utils.Arm64RuntimeHelperCatalog.GetOrCreate(app).TryGetName(target) is { } catalogName)
        {
            if (trace) Logging.Logger.VerboseNewline($"outlined 0x{target:X}: catalog names it {catalogName}", "Outline");
            return false;
        }
        if (Arm64FunctionBoundaryProber.GetOrCreate(app).IsNoReturnTarget(target) || Utils.Arm64SymbolTable.GetOrCreate(app).TryGetName(target) != null
            || !app.Binary.TryMapVirtualAddressToRaw(target, out var raw) || raw < 0)
        {
            if (trace) Logging.Logger.VerboseNewline($"outlined 0x{target:X}: noreturn/symbol/unmapped", "Outline");
            return false;
        }

        // the callee's extent: scan forward until a return or an unconditional exit that no earlier forward branch jumps past
        List<Arm64Instruction> body;
        try
        {
            var content = app.Binary.GetRawBinaryContent();
            var window = (int)System.Math.Min(0x1000, content.Length - raw);
            var scanned = Disassembler.Disassemble(content.Slice((int)raw, window), target, new Disassembler.Options(true, true, false)).ToList();
            var end = -1;
            ulong furthest = target;
            for (var i = 0; i < scanned.Count; i++)
            {
                var insn = scanned[i];
                if (insn.Mnemonic == Arm64Mnemonic.INVALID)
                    break;
                // a callee-saved frame store that no forward branch reaches, right after a return/call/jump, is the
                // next function's prologue: the previous instruction was a call the compiler did not know to be
                // noreturn (a "raise if pending" helper), and the adjacent code is another (often cloned) function
                if (i > 0 && insn.Address > furthest && Arm64FunctionBoundaryProber.IsStrongPrologue(insn)
                    && scanned[i - 1].Mnemonic is Arm64Mnemonic.RET or Arm64Mnemonic.RETAA or Arm64Mnemonic.RETAB or Arm64Mnemonic.B or Arm64Mnemonic.BL or Arm64Mnemonic.BR)
                {
                    if (trace) Logging.Logger.VerboseNewline($"outlined 0x{target:X}: next function's prologue at 0x{insn.Address:X}", "Outline");
                    end = i - 1;
                    break;
                }
                var branchTarget = insn.Mnemonic switch
                {
                    Arm64Mnemonic.B => insn.BranchTarget,
                    Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ => (ulong)((long)insn.Address + insn.Op1Imm),
                    Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ => (ulong)((long)insn.Address + insn.Op2Imm),
                    _ => 0ul
                };
                if (branchTarget > insn.Address && branchTarget < target + 0x1000)
                    furthest = System.Math.Max(furthest, branchTarget);
                var exits = insn.Mnemonic is Arm64Mnemonic.RET or Arm64Mnemonic.RETAA or Arm64Mnemonic.RETAB
                            || insn.Mnemonic == Arm64Mnemonic.B && Arm64FunctionBoundaryProber.IsUnconditional(insn) && (insn.BranchTarget < target || insn.BranchTarget >= target + 0x1000)
                            || insn.Mnemonic == Arm64Mnemonic.BL && Arm64FunctionBoundaryProber.GetOrCreate(app).IsNoReturnTarget(insn.BranchTarget);
                if (exits && insn.Address >= furthest)
                {
                    end = i;
                    break;
                }
            }
            if (end < 0)
            {
                if (trace) Logging.Logger.VerboseNewline($"outlined 0x{target:X}: no end found in {scanned.Count} instructions (furthest 0x{furthest:X})", "Outline");
                return false;
            }
            body = scanned.Take(end + 1).ToList();
        }
        catch (System.Exception e) { if (trace) Logging.Logger.VerboseNewline($"outlined 0x{target:X}: {e.Message}", "Outline"); return false; }
        if (body.Any(insn => HasUnmodeledInlineStackPointerWrite(insn, context)))
        {
            if (trace) Logging.Logger.VerboseNewline($"outlined 0x{target:X}: SP assignment needs a separate callee stack lifetime", "Outline");
            return false;
        }
        // what the caller itself calls directly is managed-side by definition (throw wrappers, barriers)
        var callerTargets = new HashSet<ulong>();
        foreach (var insn in callerBody)
            if (insn.Mnemonic == Arm64Mnemonic.BL)
                callerTargets.Add(insn.BranchTarget);
        // very large outlined bodies (serializer tails with their own dispatch loops and nested outlined calls) are
        // more than the caller's analysis can absorb; whole cloned/cold functions of ~100 instructions are fine
        if (body.Count is 0 or > 128 || !LooksOutlinedManagedCode(body, app, callerTargets))
        {
            Logging.Logger.VerboseNewline($"outlined call in {context.FullName}: 0x{target:X} not inlined ({body.Count} instructions)", "Outline");
            return false;
        }

        // the prologue/epilogue: stores/loads of callee-saved registers relative to sp, and sp adjustments
        var clobbered = new HashSet<int>();
        var savedAt = new Dictionary<int, long>();
        var skip = new HashSet<int>();
        long spDelta = 0; // how far the prologue moves sp down (its frame), to rebase the body's sp-relative accesses
        for (var i = 0; i < body.Count; i++)
        {
            var insn = body[i];
            var touchesSp = insn.MemBase == Arm64Register.X31 || insn.Mnemonic is Arm64Mnemonic.ADD or Arm64Mnemonic.SUB && (insn.Op0Reg == Arm64Register.X31 || insn.Op1Reg == Arm64Register.X31);
            if (!touchesSp)
            {
                if (insn.Mnemonic is Arm64Mnemonic.BR or Arm64Mnemonic.MRS)
                {
                    if (trace) Logging.Logger.VerboseNewline($"outlined 0x{target:X}: {insn.Mnemonic} at 0x{insn.Address:X}", "Outline");
                    return false;
                }
                continue;
            }
            switch (insn.Mnemonic)
            {
                case Arm64Mnemonic.STP or Arm64Mnemonic.STR when IsCalleeSaved(insn.Op0Reg) && (insn.Mnemonic == Arm64Mnemonic.STR || IsCalleeSaved(insn.Op1Reg)):
                    if (insn.MemIndexMode == Arm64MemoryIndexMode.PreIndex && insn.MemOffset < 0)
                        spDelta += -insn.MemOffset;
                    // a pre-indexed save (str x22, [sp, #-0x30]!) lands at offset 0 of the frame it opens; its restore is
                    // the post-indexed load from offset 0 (ldr x22, [sp], #0x30), so both are compared at the frame offset
                    var saveOffset = insn.MemIndexMode == Arm64MemoryIndexMode.PreIndex ? 0 : insn.MemOffset;
                    clobbered.Add(RegisterNumber(insn.Op0Reg));
                    savedAt[RegisterNumber(insn.Op0Reg)] = saveOffset;
                    if (insn.Mnemonic == Arm64Mnemonic.STP)
                    {
                        clobbered.Add(RegisterNumber(insn.Op1Reg));
                        savedAt[RegisterNumber(insn.Op1Reg)] = saveOffset + 8;
                    }
                    skip.Add(i);
                    break;
                // a restore of a register the prologue saved, from where it saved it; a load from anywhere else on the
                // stack is an incoming stack argument (the caller's outgoing area), which this inlining cannot place
                case Arm64Mnemonic.LDP or Arm64Mnemonic.LDR when IsCalleeSaved(insn.Op0Reg) && (insn.Mnemonic == Arm64Mnemonic.LDR || IsCalleeSaved(insn.Op1Reg))
                                                               && savedAt.TryGetValue(RegisterNumber(insn.Op0Reg), out var savedOffset)
                                                               && savedOffset == (insn.MemIndexMode == Arm64MemoryIndexMode.PostIndex ? 0 : insn.MemOffset):
                    skip.Add(i);
                    break;
                case Arm64Mnemonic.ADD or Arm64Mnemonic.SUB when insn.Op0Reg == Arm64Register.X31 && insn.Op1Reg == Arm64Register.X31 && insn.Op2Kind == Arm64OperandKind.Immediate:
                    if (insn.Mnemonic == Arm64Mnemonic.SUB && i < 4) spDelta += insn.Op2Imm; // frame allocation in the prologue
                    skip.Add(i);
                    break;
                default:
                    break; // a spilled local or a stack argument: lifted with sp rebased by the stripped frame
            }
        }
        clobbered.Remove(30); // the link register

        Logging.Logger.VerboseNewline($"outlined call in {context.FullName}: inlining 0x{target:X} ({body.Count} instructions, renaming {string.Join(",", clobbered.Select(r => "X" + r))})", "Outline");

        var renames = new Dictionary<int, string>();
        foreach (var register in clobbered)
            renames[register] = $"OL{register}_{address:X}";
        var savedRenames = _inlineRenames;
        var savedReturn = _inlineReturnTarget;
        _inlineRenames = renames;
        _inlineReturnTarget = tailCall ? null : address + 4; // a tail-called body returns for the caller
        var savedBias = _inlineSpBias;
        _inlineSpBias = -spDelta; // callee [sp + k] is caller [sp + k - frame]
        var savedBodyStart = _inlineBodyStart;
        var savedBodyEnd = _inlineBodyEnd;
        _inlineBodyStart = body[0].Address;
        _inlineBodyEnd = body[^1].Address + 4;
        _inlineDepth++;
        try
        {
            for (var i = 0; i < body.Count; i++)
            {
                if (skip.Contains(i))
                {
                    // a stripped prologue/epilogue instruction keeps its address as a nop: the body's branches to
                    // its epilogue (the shared exit of several paths) must still find their target
                    addresses.Add(body[i].Address);
                    instructions.Add(new Instruction(instructions.Count, OpCode.Nop) { Address = body[i].Address });
                    continue;
                }
                ConvertInstructionStatement(body[i], body, i, instructions, addresses, context);
            }
            // a body that falls off its end continues after the call
            if (!tailCall && instructions.Count > 0 && instructions[^1].OpCode != OpCode.Jump)
            {
                addresses.Add(body[^1].Address);
                instructions.Add(new Instruction(instructions.Count, OpCode.Jump, Imm(address + 4)) { Address = body[^1].Address });
            }
        }
        finally
        {
            _inlineRenames = savedRenames;
            _inlineReturnTarget = savedReturn;
            _inlineSpBias = savedBias;
            _inlineBodyStart = savedBodyStart;
            _inlineBodyEnd = savedBodyEnd;
            _inlineDepth--;
        }
        return true;
    }

    // Outlined managed code refers to metadata (usage globals through the GOT, codegen helpers, managed methods);
    // the runtime's own internal functions do not, and calling into unnamed runtime internals is a sign of one.
    private static bool LooksOutlinedManagedCode(List<Arm64Instruction> body, ApplicationAnalysisContext app, HashSet<ulong> callerTargets)
    {
        var symbols = Utils.Arm64SymbolTable.GetOrCreate(app);
        var lib = app.LibCpp2IlContext;
        var keyFunctions = KeyFunctionSet(app);
        var pages = new Dictionary<Arm64Register, ulong>();
        var managedReference = false;
        foreach (var insn in body)
        {
            switch (insn.Mnemonic)
            {
                case Arm64Mnemonic.ADRP:
                    pages[insn.Op0Reg] = (ulong)insn.Op1Imm;
                    break;
                case Arm64Mnemonic.LDR when insn.Op1Kind == Arm64OperandKind.Memory && pages.TryGetValue(insn.MemBase, out var page):
                    if (Analysis.MetadataResolver.ResolveGotIndirection(lib, page + (ulong)insn.MemOffset) != null)
                        managedReference = true;
                    break;
                case Arm64Mnemonic.BL:
                    if (app.MethodsByAddress.ContainsKey(insn.BranchTarget))
                        managedReference = true;
                    else if (symbols.TryGetName(insn.BranchTarget) is { } name)
                        managedReference |= name.StartsWith("il2cpp_codegen") || name.StartsWith("il2cpp_runtime");
                    else if (Arm64FunctionBoundaryProber.GetOrCreate(app).IsNoReturnTarget(insn.BranchTarget) || keyFunctions.Contains(insn.BranchTarget) || callerTargets.Contains(insn.BranchTarget))
                        managedReference = true; // a throw helper / a codegen key function: managed semantics
                    else if (Utils.Arm64ImportResolver.GetImportName(app, insn.BranchTarget) == null)
                    {
                        Logging.Logger.VerboseNewline($"outlined body at 0x{body[0].Address:X} calls unnamed 0x{insn.BranchTarget:X}", "Outline");
                        return false; // an unnamed function: runtime internals
                    }
                    break;
            }
        }
        return managedReference;
    }

    private static HashSet<ulong>? _keyFunctions;

    // every address the key-function table knows (raise_exception, object_new, ...): what managed code calls
    private static HashSet<ulong> KeyFunctionSet(ApplicationAnalysisContext app)
    {
        if (_keyFunctions != null)
            return _keyFunctions;
        var set = new HashSet<ulong>();
        var table = app.GetOrCreateKeyFunctionAddresses();
        foreach (var field in table.GetType().GetFields(System.Reflection.BindingFlags.Public | System.Reflection.BindingFlags.Instance))
            if (field.FieldType == typeof(ulong) && field.GetValue(table) is ulong address && address != 0)
                set.Add(address);
        return _keyFunctions = set;
    }

    private static bool IsCalleeSaved(Arm64Register reg) => reg is >= Arm64Register.X19 and <= Arm64Register.X30 || reg is >= Arm64Register.D8 and <= Arm64Register.D15;

    // Encodings the disassembler leaves as UNIMPLEMENTED, decoded from the raw word: Advanced SIMD two-register
    // misc REV64 (0 Q 0 01110 size 10000 00000 10 Rn Rd), the lane swap of a Vector2 (new Vector2(v.y, v.x))
    private static bool TryLiftUndecoded(Arm64Instruction instruction, ulong address, MethodAnalysisContext context, Func<ulong, OpCode, List<IOperand>, Instruction> add)
    {
        if (instruction.Mnemonic != Arm64Mnemonic.UNIMPLEMENTED)
            return false;

        var offset = (long)(address - context.UnderlyingPointer);
        if (offset < 0 || offset + 4 > context.RawBytes.Length)
            return false;
        var raw = BitConverter.ToUInt32(context.RawBytes.AsSpan().Slice((int)offset, 4));

        // SSHLL/USHLL Vd.2D,Vn.2S,#0. Exclude SSHLL2 and every other element width/shift.
        if ((raw & 0xDFFFFC00) == 0x0F20A400)
        {
            var rd = (int)(raw & 31);
            var rn = (int)((raw >> 5) & 31);
            var unsigned = (raw & 0x20000000) != 0;
            var types = context.AppContext.SystemTypes;
            var wordType = unsigned ? types.SystemUInt32Type : types.SystemInt32Type;
            var wideType = unsigned ? types.SystemUInt64Type : types.SystemInt64Type;
            var low = new Register(null, "WIDEN_WORD_LOW");
            var high = new Register(null, "WIDEN_WORD_HIGH");
            var source = new Register(null, $"V{rn}");
            // Read both words before assigning any destination alias (rd may equal rn).
            add(address, OpCode.ExtractIntegerWord, [low, wordType, source, new Immediate(0)]);
            add(address, OpCode.ExtractIntegerWord, [high, wordType, source, new Immediate(4)]);
            add(address, OpCode.Convert, [new Register(null, $"V{rd}_L"), wideType, low, wordType]);
            add(address, OpCode.Convert, [new Register(null, $"V{rd}_H"), wideType, high, wordType]);
            add(address, OpCode.Move, [new Register(null, $"V{rd}"), new Register(null, $"V{rd}_L")]);
            return true;
        }

        if ((raw & 0xBF3FFC00) == 0x0E200800)
        {
            var helper = context.DeclaringType?.DeclaringAssembly.GetTypeByFullName(IlGenerator.HelpersFullName)?.Methods
                .FirstOrDefault(m => m.Name == Utils.SimdHelperCatalog.NameOf("REV64", 1));
            if (helper == null)
                return false;
            var rd = (int)(raw & 31);
            var rn = (int)((raw >> 5) & 31);
            var lifted = add(address, OpCode.Call, [helper, new Register(null, $"V{rd}"), new Register(null, $"V{rn}")]);
            if ((raw & 0x40000000) == 0 && ((raw >> 22) & 3) == 2)
            {
                lifted.NativeSimdOperation = new(2, 32, null, null);
                EmitLowVectorAliases(address, $"V{rd}", add);
            }
            return true;
        }

        return false;
    }

    private static bool TryReadNativeWord(Arm64Instruction instruction, MethodAnalysisContext context, out uint raw)
    {
        raw = 0;
        var offset = (long)(instruction.Address - context.UnderlyingPointer);
        if (offset >= 0 && offset + 4 <= context.RawBytes.Length)
        {
            raw = BitConverter.ToUInt32(context.RawBytes.AsSpan().Slice((int)offset, 4));
            return true;
        }
        // Outlined calls and erratum islands retain the original instruction address.
        var binary = context.AppContext.Binary;
        if (!binary.TryMapVirtualAddressToRaw(instruction.Address, out var position)
            || position < 0 || position + 4 > binary.RawLength) return false;
        raw = BitConverter.ToUInt32(binary.GetRawBinaryContent().Slice((int)position, 4));
        return true;
    }

    // Disarm's scalar three-same decoder reads Rm from the Rn bits, and can reject valid
    // double-precision encodings. Recover this complete instruction from its fixed encoding.
    private static bool TryLiftScalarAbsoluteDifference(Arm64Instruction instruction, ulong address,
        MethodAnalysisContext context, Func<ulong, OpCode, List<IOperand>, Instruction> add)
    {
        if (!TryReadNativeWord(instruction, context, out var raw)) return false;

        if ((raw & 0xFFA0FC00U) != 0x7EA0D400U) return false;
        var single = (raw & (1U << 22)) == 0;
        if (FindMathMethod(context, "Abs", 1, single) is not { } absolute) return false;
        var difference = new Register(null, "TEMP_FABD");
        var subtract = add(address, OpCode.Subtract, [difference,
            new Register(null, "V" + ((raw >> 5) & 31)), new Register(null, "V" + ((raw >> 16) & 31))]);
        subtract.FloatingArithmeticWidth = single ? 32 : 64;
        EmitScalarMathCall(address, context, absolute, new Register(null, "V" + (raw & 31)), [difference], single, add);
        return true;
    }

    private static bool EmitMathIntrinsic(Arm64Instruction instruction, ulong address, MethodAnalysisContext context, Func<ulong, OpCode, List<IOperand>, Instruction> add)
    {
        var isSingle = instruction.Op0Reg >= Arm64Register.S0 && instruction.Op0Reg <= Arm64Register.S31;
        var isDouble = instruction.Op0Reg >= Arm64Register.D0 && instruction.Op0Reg <= Arm64Register.D31;
        if (!isSingle && !isDouble)
            return false;

        var (name, arity) = instruction.Mnemonic switch
        {
            Arm64Mnemonic.FSQRT => ("Sqrt", 1),
            Arm64Mnemonic.FABS => ("Abs", 1),
            Arm64Mnemonic.FRINTP => ("Ceiling", 1),
            Arm64Mnemonic.FRINTM => ("Floor", 1),
            Arm64Mnemonic.FRINTZ => ("Truncate", 1),
            Arm64Mnemonic.FRINTN or Arm64Mnemonic.FRINTX or Arm64Mnemonic.FRINTI => ("Round", 1),
            Arm64Mnemonic.FRINTA => ("Round", 1),
            Arm64Mnemonic.FABD => ("Abs", 1),
            _ => (null, 0)
        };

        if (name == null)
            return false;

        var method = FindMathMethod(context, name, arity, isSingle);
        if (method == null)
            return false;

        var dest = ConvertOperandStatic(instruction, 0);
        IOperand first = ConvertOperandStatic(instruction, 1);

        if (instruction.Mnemonic == Arm64Mnemonic.FABD)
        {
            // |a - b|
            var difference = new Register(null, "TEMP");
            add(address, OpCode.Subtract, [difference, first, ConvertOperandStatic(instruction, 2)]);
            first = difference;
        }

        var operands = new List<IOperand> { first };
        if (arity == 2)
            operands.Add(ConvertOperandStatic(instruction, 2));

        EmitScalarMathCall(address, context, method, (Register)dest, operands, isSingle, add);
        return true;
    }

    private static void EmitScalarMathCall(ulong address, MethodAnalysisContext context, MethodAnalysisContext method,
        Register destination, List<IOperand> arguments, bool single, Func<ulong, OpCode, List<IOperand>, Instruction> add)
    {
        var types = context.AppContext.SystemTypes;
        var scalar = single ? types.SystemSingleType : types.SystemDoubleType;
        // Adapt the managed API at the call boundary. Its wider signature must
        // not flow back into the native producer (e.g. FADD S before FSQRT S).
        // Preserve the source precision even when the result later rounds to S.
        for (var i = 0; i < arguments.Count; i++)
        {
            var parameterType = method.Parameters[i].ParameterType;
            if (parameterType.FullName == scalar.FullName) continue;
            var adapted = new Register(null, "SCALAR_MATH_ARG" + i);
            add(address, OpCode.Convert, [adapted, parameterType, arguments[i], scalar]);
            arguments[i] = adapted;
        }
        add(address, OpCode.Call, [method, destination, .. arguments]).CallArgumentLayout = CallArgumentLayout.Signature;
        // The retained Math API can be double-only. The machine instruction
        // still writes an S result: round before its next arithmetic/lane use.
        if (single && method.ReturnType.FullName == "System.Double")
            add(address, OpCode.Convert, [destination, scalar, destination]);
        // Scalar S/D writes also replace the physical register's bit views.
        // Otherwise a later vector/GP extraction can observe a stale high half.
        EmitScalarVectorAliases(address, destination, single, add);
    }

    private static IOperand ConvertOperandStatic(Arm64Instruction instruction, int operand) => new NewArmV8InstructionSet().ConvertOperand(instruction, operand);

    private IOperand ConvertOperand(Arm64Instruction instruction, int operand)
    {
        var kind = operand switch
        {
            0 => instruction.Op0Kind,
            1 => instruction.Op1Kind,
            2 => instruction.Op2Kind,
            3 => instruction.Op3Kind,
            _ => throw new ArgumentOutOfRangeException(nameof(operand), $"Operand must be between 0 and 3, inclusive. Got {operand}")
        };

        if (kind is Arm64OperandKind.Immediate or Arm64OperandKind.ImmediatePcRelative)
        {
            var imm = operand switch
            {
                0 => instruction.Op0Imm,
                1 => instruction.Op1Imm,
                2 => instruction.Op2Imm,
                3 => instruction.Op3Imm,
                _ => throw new ArgumentOutOfRangeException(nameof(operand), $"Operand must be between 0 and 3, inclusive. Got {operand}")
            };

            if (kind == Arm64OperandKind.ImmediatePcRelative)
                imm += (long)instruction.Address;
            // a 32-bit (W) destination only ever sees the low 32 bits: a bitmask like 0x00FFFFFF that the decoder hands
            // over sign-extended to 64 bits would otherwise read as a long constant and widen the whole expression
            else if (operand > 0 && instruction.Op0Kind == Arm64OperandKind.Register && instruction.Op0Reg is >= Arm64Register.W0 and <= Arm64Register.W31)
                imm = (int)imm;

            return new Immediate(imm);
        }

        if (kind == Arm64OperandKind.FloatingPointImmediate)
        {
            var imm = operand switch
            {
                0 => instruction.Op0FpImm,
                1 => instruction.Op1FpImm,
                2 => instruction.Op2FpImm,
                3 => instruction.Op3FpImm,
                _ => throw new ArgumentOutOfRangeException(nameof(operand), $"Operand must be between 0 and 3, inclusive. Got {operand}")
            };

            // the literal has the destination register's width: fmov s8, #1.0 is a float
            return instruction.Op0Reg is >= Arm64Register.S0 and <= Arm64Register.S31 ? new FloatLiteral((float)imm) : new DoubleLiteral(imm);
        }

        if (kind == Arm64OperandKind.Register)
        {
            var reg = operand switch
            {
                0 => instruction.Op0Reg,
                1 => instruction.Op1Reg,
                2 => instruction.Op2Reg,
                3 => instruction.Op3Reg,
                _ => throw new ArgumentOutOfRangeException(nameof(operand), $"Operand must be between 0 and 3, inclusive. Got {operand}")
            };

            // reads of integer register 31 are the zero register (sp-based reads are special-cased by callers)
            if (IsReg31(reg))
                return new Immediate(0);

            return Reg(reg);
        }

        if (kind == Arm64OperandKind.Memory)
        {
            var reg = instruction.MemBase;
            var offset = instruction.MemOffset;

            if (reg == Arm64Register.INVALID)
                //Offset only
                return new MemoryOperand(addend: offset);

            if (IsReg31(reg))
                return new StackOffset((int)(offset + _inlineSpBias));

            return new MemoryOperand(Reg(reg), addend: offset);
        }

        if (kind == Arm64OperandKind.VectorRegisterElement)
        {
            var reg = operand switch
            {
                0 => instruction.Op0Reg,
                1 => instruction.Op1Reg,
                2 => instruction.Op2Reg,
                3 => instruction.Op3Reg,
                _ => throw new ArgumentOutOfRangeException(nameof(operand), $"Operand must be between 0 and 3, inclusive. Got {operand}")
            };

            var vectorElement = operand switch
            {
                0 => instruction.Op0VectorElement,
                1 => instruction.Op1VectorElement,
                2 => instruction.Op2VectorElement,
                3 => instruction.Op3VectorElement,
                _ => throw new ArgumentOutOfRangeException(nameof(operand), $"Operand must be between 0 and 3, inclusive. Got {operand}")
            };

            var width = vectorElement.Width switch
            {
                Arm64VectorElementWidth.B => "B",
                Arm64VectorElementWidth.H => "H",
                Arm64VectorElementWidth.S => "S",
                Arm64VectorElementWidth.D => "D",
                _ => throw new ArgumentOutOfRangeException(nameof(vectorElement.Width), $"Unknown vector element width {vectorElement.Width}")
            };

            // lane 0 of a 32/64-bit element is the scalar S/D register itself (fmul s0 writes v0.s[0]): one name for both
            var name = vectorElement.Index == 0 && vectorElement.Width is Arm64VectorElementWidth.S or Arm64VectorElementWidth.D
                ? NormalizeRegister(reg)
                : $"{NormalizeRegister(reg)}.{width}{vectorElement.Index}";
            return new Register(null, name);
        }

        return new StringLiteral($"<UNIMPLEMENTED OPERAND TYPE {kind}>");
    }

    public override BaseKeyFunctionAddresses CreateKeyFunctionAddressesInstance() => new NewArm64KeyFunctionAddresses();

    public override string PrintAssembly(MethodAnalysisContext context) => context.RawBytes.Length <= 0 ? "" : string.Join("\n", Disassembler.Disassemble(context.RawBytes.AsSpan(), context.UnderlyingPointer, new Disassembler.Options(true, true, false)).ToList());
}
