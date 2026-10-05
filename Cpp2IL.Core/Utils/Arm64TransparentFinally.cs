using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Model;
using Cpp2IL.Core.Model.Contexts;
using Disarm;
using Disarm.InternalDisassembly;
using LibCpp2IL.Elf;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Utils;

internal sealed record NativeFieldClear(long Offset, int Bytes);
internal sealed record NativeExceptionEntryInputs(Func<Arm64Register, ulong?> Constant,
    Func<Arm64Register, TypeAnalysisContext?>? Metadata = null, Func<Arm64Register, bool>? This = null);
internal sealed record TransparentFinallyProof(IReadOnlyList<ulong> LandingPads, IReadOnlyList<ulong> EmptyCalls,
    NativeFieldClear? FieldClear = null)
{
    // Exact native contracts proved by this analysis, never reconstructed from
    // handler placement by the CIL emitter.
    internal IReadOnlyList<ElfUnwindIndex.CallSite> ProtectedRegions { get; init; } = [];
    internal IReadOnlyList<ulong> CleanupCalls { get; init; } = [];
}

/// <summary>
/// Proves that native wrapper bookkeeping and empty cleanup preserve the original exception.
/// This is an exception CFG proof, never a rule that drops every handler containing an empty call.
/// </summary>
internal static class Arm64TransparentFinally
{
    internal static TransparentFinallyProof? Find(MethodAnalysisContext method) => FindCore(method, false);
    internal static TransparentFinallyProof? FindFieldCleanup(MethodAnalysisContext method) => FindCore(method, true);
    internal static TransparentFinallyProof? FindStackCleanup(MethodAnalysisContext method, ulong normalCall, ulong target, int bytes)
        => FindCore(method,false,(normalCall,target,bytes));

    private static TransparentFinallyProof? FindCore(MethodAnalysisContext method, bool fieldCleanup,
        (ulong Call,ulong Target,int Bytes)? stackCleanup=null)
    {
        if (method.NativeUnwindIssue != null || method.NativeUnwindInfo is not { } frame
            || frame.End <= frame.Start || frame.End - frame.Start > 16384
            || method.RawBytes.Length != (int)(frame.End - frame.Start) || method.AppContext.Binary is not ElfFile elf
            || elf.is32Bit || !elf.IsLittleEndian || method.AppContext.InstructionSet is not InstructionSets.NewArmV8InstructionSet) return null;
        var app = method.AppContext;
        var tracing = Environment.GetEnvironmentVariable("CPP2IL_TRACE_TRANSPARENT_EH") == "1";
        void Trace(string message) { if (tracing) Logging.Logger.InfoNewline($"0x{method.UnderlyingPointer:X}: {message}", "TransparentEH"); }
        var regions = frame.CallSites.Where(s => s.LandingPad != 0 && s.End > s.Start).ToArray();
        if (regions.Length == 0 || frame.Personality is not { Issue: null } personality) return null;
        string? Name(ulong at) => elf.TryGetExportedFunctionName(at, out var name) ? name : Arm64ImportResolver.GetImportName(app, at);
        if ((Name(personality.Address) ?? elf.GetImportNameForGotEntry(personality.IndirectSlot)) != "__gxx_personality_v0") return null;
        List<Arm64Instruction> code;
        try { code = Disassembler.Disassemble(method.RawBytes.ToArray(), frame.Start, new(true, true, false)).ToList(); }
        catch { return null; }
        var graph = method.NativeExceptionFlow?.Regions;
        ulong? Pointer(ulong at) => elf.IsRelocationReadOnlyRange(at, 8)
            && elf.TryMapVirtualAddressToRaw(at, out var raw) && raw >= 0 && raw <= elf.RawLength - 8
            ? BitConverter.ToUInt64(elf.GetRawBinaryContent().Slice((int)raw, 8)) : null;
        var entryState = new Lazy<NativeExceptionEntryState?>(() => graph == null ? null
            : NativeExceptionEntryState.Describe(code, graph, Pointer));
        var generic = method.GenericParameters.Count > 0 || method.DeclaringType?.GenericParameters.Count > 0;
        var parameters = generic ? app.InstructionSet.CallingConventionResolver?.ResolveForNativeBody(method) : null;
        bool? agreedParameter = null;
        NativeExceptionEntryInputs Inputs(IReadOnlyList<ElfUnwindIndex.CallSite> entries)
        {
            var protectedUses = CaptureUses(code, entries, graph);
            var readOnly = new Dictionary<Arm64Register, ulong?>();
            var argumentCaptures = new Dictionary<Arm64Register, bool>();
            var thisCaptures = new Dictionary<Arm64Register, bool>();
            return new(Initial, InitialMetadata, fieldCleanup ? InitialThis : null);

            ulong? Initial(Arm64Register register)
            {
                if (!readOnly.TryGetValue(register, out var value))
                {
                    value = entryState.Value?.Constant(protectedUses, register);
                    readOnly.Add(register, value);
                    Trace($"entry 0x{entries[0].LandingPad:X} capture {register}: {(value.HasValue ? $"0x{value:X}" : "unproved")}");
                }
                return value;
            }
            bool InitialThis(Arm64Register register)
            {
                if (!fieldCleanup || method.IsStatic || method.DeclaringType is not { IsValueType: false }) return false;
                if (!thisCaptures.TryGetValue(register, out var captured))
                    thisCaptures[register] = captured = entryState.Value?.Argument(protectedUses, Arm64Register.X0, register) == true;
                return captured;
            }
            TypeAnalysisContext? InitialMetadata(Arm64Register register)
            {
                if (!generic
                    || parameters?.LastOrDefault() is not ISIL.Register parameter
                    || !Enum.TryParse<Arm64Register>(parameter.Name, out var incoming)
                    || incoming is < Arm64Register.X0 or > Arm64Register.X7) return null;
                if (agreedParameter == null)
                {
                    var candidates = app.MethodsByAddress.TryGetValue(method.UnderlyingPointer, out var entries)
                        ? entries.OfType<ConcreteGenericMethodAnalysisContext>().Where(c => ReferenceEquals(c.BaseMethodContext, method)).ToArray() : [];
                    agreedParameter = (candidates.Length != 0 || !method.ReturnType.HasAnyGenericParameters()
                            && method.Parameters.All(p => !p.ParameterType.HasAnyGenericParameters()))
                        && candidates.All(c => app.InstructionSet.CallingConventionResolver?.ResolveForNativeBody(c).LastOrDefault()
                            is ISIL.Register actual && actual.Name == parameter.Name);
                }
                if (agreedParameter != true) return null;
                if (!argumentCaptures.TryGetValue(register, out var captured))
                    argumentCaptures[register] = captured = entryState.Value?.Argument(protectedUses, incoming, register) == true;
                return captured ? new RuntimeMethodInfoAnalysisContext(method, method.CustomAttributeAssembly) : null;
            }
        }
        bool Field(long offset, int bytes)
        {
            if (method.DeclaringType == null) return false;
            var fields = TypeMemoryLayoutIndex.GetOrCreate(app).GetLayout(method.DeclaringType).InstanceFields
                .Where(f => f.Offset == offset).ToArray();
            return fields.Length == 1 && fields[0].Size == bytes && fields[0].FieldType.FullName is
                "System.Boolean" or "System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16"
                or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64";
        }
        bool Empty(ulong at)
            =>Arm64EmptyFunctionProof.Find(app,at);
        uint Word(ulong at) => BitConverter.ToUInt32(method.RawBytes.AsSpan().Slice((int)(at - frame.Start), 4));
        var stack = new Lazy<NativeExceptionStackFrame?>(() => NativeExceptionStackFrame.Find(method,code,Empty));
        var candidates = new Lazy<IReadOnlyDictionary<ulong,long>?>(()=>graph==null?null:NativeExceptionStackFrame.CandidateCells(code,graph,Word));
        var usedCells=new Dictionary<ulong,long>();
        long? Candidate(ulong at)
        {
            if(candidates.Value?.TryGetValue(at,out var slot)!=true)return null;
            usedCells[at]=slot;return slot;
        }
        var proof=Describe(code, frame, Name, (at, type) => Arm64ExceptionRethrowProof.Find(app, at, type) != null,
            at => Arm64ExceptionRuntimeProof.Find(app, at)?.Operation == NativeExceptionOperation.BeginCatchAndTerminate,
            Empty, _ => null, at => at != 0 && app.LibCpp2IlContext.GetAnyGlobalByAddress(at) != null, Word, tracing ? Trace : null,
            at => Arm64ExceptionRuntimeProof.Find(app, at)?.Operation == NativeExceptionOperation.ResumeUnwind, Pointer,
            field: fieldCleanup ? Field : null, entryInputs: Inputs, privateStackCell: Candidate,
            cleanup: stackCleanup is { } contract ? (at,target,producer)=>target==contract.Target
                && stack.Value?.BufferArgument(contract.Call,contract.Bytes) is { } normal
                && stack.Value.StackAddress(producer,contract.Bytes)==normal : null);
        return ValidateStackCells(proof,usedCells,at=>stack.Value?.Cell(at));
    }

    internal static TransparentFinallyProof? ValidateStackCells(TransparentFinallyProof? proof,
        IReadOnlyDictionary<ulong,long> usedCells,Func<ulong,long?> privateCell)
    {
        if(proof==null)return null;
        foreach(var (at,slot) in usedCells)if(privateCell(at)!=slot)return null;
        return proof;
    }

    // Capture at actual exceptional edges, not every instruction in an LSDA
    // address interval. A register may be prepared inside that interval before
    // the call. A complete graph is required to narrow the capture points.
    internal static ulong[] CaptureUses(IReadOnlyList<Arm64Instruction> code,
        IReadOnlyList<ElfUnwindIndex.CallSite> regions, NativeExceptionRegionGraph? graph)
        => code.Where(i => regions.Any(r => i.Address >= r.Start && i.Address < r.End
            && (graph is not { IsComplete: true } || graph.Nodes.TryGetValue(i.Address, out var node)
                && node.ExceptionalSuccessor == r.LandingPad))).Select(i => i.Address).ToArray();

    private enum Kind { Unknown, Constant, NativeException, Wrapper, ManagedException, Address, Metadata, Page, RuntimeMetadata, ManagedThis }
    private readonly record struct Value(Kind Kind, ulong Number = 0, TypeAnalysisContext? Type = null);

    // These are candidate native typed-catch + cleanup contracts, not C# handler
    // classifications. Run still has to prove wrapper identity, all side effects
    // and preservation of the original exception for every contract.
    private static ElfUnwindIndex.CallSite[] WrapperRegions(ElfUnwindIndex.Frame frame)
        => frame.CallSites.Where(s => s.LandingPad != 0 && s.End > s.Start
            && frame.ActionChains.TryGetValue(s.Action, out var actions) && actions.Count == 2
            && actions[0].TypeFilter is > 0 and <= int.MaxValue && actions[0].TypeInfo is > 0
            && actions[1].IsCleanup).ToArray();

    internal static TransparentFinallyProof? Describe(IReadOnlyList<Arm64Instruction> code, ElfUnwindIndex.Frame frame,
        Func<ulong, string?> name, Func<ulong, ulong, bool> rethrow, Func<ulong, bool> terminate,
        Func<ulong, bool> empty, Func<Arm64Register, ulong?> initial, Func<ulong, bool> metadataSlot, Func<ulong, uint> word,
        Action<string>? trace = null, Func<ulong, bool>? resume = null, Func<ulong, ulong?>? readOnlyPointer = null,
        Func<Arm64Register, TypeAnalysisContext?>? initialMetadata = null,
        Func<Arm64Register, bool>? initialThis = null, Func<long, int, bool>? field = null,
        Func<IReadOnlyList<ElfUnwindIndex.CallSite>, NativeExceptionEntryInputs>? entryInputs = null,
        Func<ulong,long?>? privateStackCell = null,
        Func<ulong,ulong,ulong,bool>? cleanup = null)
    {
        if (frame.ExceptionDataIssue != null || frame.ActionDataIssue != null || code.Count == 0
            || code[0].Address != frame.Start || (ulong)code.Count * 4 != frame.End - frame.Start
            || code.Where((i, n) => i.Address != frame.Start + (ulong)n * 4).Any()) return null;
        var table = frame.CallSites.OrderBy(s => s.Start).ToArray();
        for (var n = 0; n < table.Length; n++)
        {
            var s = table[n];
            if (s.Start < frame.Start || s.End > frame.End || s.End <= s.Start
                || (s.Start & 3) != 0 || (s.End & 3) != 0
                || s.LandingPad != 0 && (s.LandingPad < frame.Start || s.LandingPad >= frame.End || (s.LandingPad & 3) != 0)
                || n > 0 && table[n - 1].End > s.Start) return null;
        }
        var regions = frame.CallSites.Where(s => s.LandingPad != 0 && s.End > s.Start).ToArray();
        if (regions.Length == 0) return null;
        var primary = WrapperRegions(frame);
        if (primary.Length == 0) return null;
        var bookkeeping = new HashSet<ulong>(); var throwing = new HashSet<ulong>(); var emptyCalls = new HashSet<ulong>();
        var covered = new HashSet<ulong>();
        var secondary = new List<(ulong Site, ulong Type, Dictionary<Arm64Register, Value> Registers, bool Cleared,
            NativeExceptionEntryInputs Inputs, Dictionary<long,Value> Cells)>();
        NativeFieldClear? fieldClear = null;
        var cleanupCalls = new HashSet<ulong>();
        var remaining = 4096;
        var wrappers = new HashSet<ulong>();
        foreach (var group in primary.GroupBy(r => (r.LandingPad, frame.ActionChains[r.Action][0].TypeInfo,
                     frame.ActionChains[r.Action][0].TypeFilter)))
        {
            var region = group.First();
            var action = frame.ActionChains[region.Action][0];
            var type = action.TypeInfo!.Value;
            wrappers.Add(type);
            var inputs = entryInputs?.Invoke(group.ToArray()) ?? new(initial, initialMetadata, initialThis);
            if (!Run(region.LandingPad, true, type, inputs, selector: action.TypeFilter)
                || !Run(region.LandingPad, false, type, inputs)) return null;
        }
        foreach (var state in secondary.ToArray())
            foreach (var region in regions.Where(r => r.Action == 0 && r.Start == state.Site && r.End == state.Site + 4))
                if (!Run(region.LandingPad, true, state.Type, state.Inputs, state.Registers, state.Cleared, cells:state.Cells)) return null;
        // The remaining entries may protect only trivial wrapper disposal or a rethrow
        // inside native cleanup. Never hide an unrelated catch/finally in the same FDE.
        foreach (var region in regions.Except(primary))
        {
            var protectedCode = code.Where(i => i.Address >= region.Start && i.Address < region.End).ToArray();
            if (region.Action == 0 && protectedCode.Length == 1 && bookkeeping.Contains(protectedCode[0].Address)) continue;
            if (!frame.ActionChains.TryGetValue(region.Action, out var actions) || actions.Count != 1 || !actions[0].IsCatchAll
                || !InRange(region.LandingPad) || code[Index(region.LandingPad)].Mnemonic != Arm64Mnemonic.BL
                || !terminate(code[Index(region.LandingPad)].BranchTarget)
                || protectedCode.Length == 0 || !protectedCode.Any(i => throwing.Contains(i.Address) || emptyCalls.Contains(i.Address) || cleanupCalls.Contains(i.Address))
                || protectedCode.Any(i => !covered.Contains(i.Address))) return null;
        }
        // At least one real no-op cleanup must have been proved, not just a terminal call.
        return (cleanup != null ? cleanupCalls.Count == 0 : field == null ? emptyCalls.Count == 0 : fieldClear == null) || wrappers.Count != 1 ? null
            : new(primary.Select(s => s.LandingPad).Distinct().ToArray(), emptyCalls.Order().ToArray(), fieldClear)
                { ProtectedRegions = Array.AsReadOnly(primary), CleanupCalls=cleanupCalls.Order().ToArray() };

        bool Run(ulong at, bool managed, ulong type, NativeExceptionEntryInputs inputs,
            Dictionary<Arm64Register, Value>? seed = null, bool cleared = false,
            long selector = 0, Dictionary<long,Value>? cells = null)
        {
            var registers = seed == null ? new Dictionary<Arm64Register, Value>() : new(seed);
            cells=cells==null?new():new(cells);
            var seen = new HashSet<ulong>(); bool? equal = null; var caught = false; var began = seed != null;
            registers[Arm64Register.X0] = new(Kind.NativeException);
            registers[Arm64Register.X1] = new(Kind.Constant, unchecked((ulong)selector));
            Value Get(Arm64Register r)
            {
                var x = Alias(r);
                if (!registers.TryGetValue(x, out var value))
                    registers[x] = value = inputs.This?.Invoke(x) == true ? new(Kind.ManagedThis)
                        : inputs.Constant(x) is { } pointer ? new(Kind.Constant, pointer)
                        : inputs.Metadata?.Invoke(x) is { } metadata ? new(Kind.RuntimeMetadata, Type: metadata) : default;
                return r is >= Arm64Register.W0 and <= Arm64Register.W30
                    ? value.Kind == Kind.Constant ? new(Kind.Constant, value.Number & uint.MaxValue) : default : value;
            }
            void Set(Arm64Register r, Value value)
            {
                registers[Alias(r)] = r is >= Arm64Register.W0 and <= Arm64Register.W30
                    ? value.Kind == Kind.Constant ? new(Kind.Constant, value.Number & uint.MaxValue) : default : value;
            }
            void Clobber()
            {
                for (var n = 0; n <= 18; n++) registers[Arm64Register.X0 + n] = default;
                equal = null;
            }
            for (var steps = 0; steps < 128 && --remaining >= 0 && InRange(at) && seen.Add(at); steps++)
            {
                var i = code[Index(at)]; var next = at + 4;
                covered.Add(at);
                trace?.Invoke($"{(managed ? "managed" : "foreign")} {(seed == null ? "primary" : "secondary")} 0x{at:X}: {i}");
                switch (i.Mnemonic)
                {
                    case Arm64Mnemonic.STR:
                    case Arm64Mnemonic.STRB:
                    case Arm64Mnemonic.STRH:
                        if(i.Mnemonic==Arm64Mnemonic.STR && i.MemBase==Arm64Register.X31
                            && privateStackCell?.Invoke(at) is { } slot)
                        {
                            var saved=i.Op0Reg==Arm64Register.X31?new Value(Kind.Constant):Get(i.Op0Reg);
                            if(saved.Kind is not (Kind.NativeException or Kind.ManagedException)
                                && saved is not {Kind:Kind.Constant,Number:0})return false;
                            cells[slot]=saved;
                            break;
                        }
                        var width = i.Op0Reg == Arm64Register.W31
                            ? i.Mnemonic == Arm64Mnemonic.STRB ? 1 : i.Mnemonic == Arm64Mnemonic.STRH ? 2 : 4
                            : i.Op0Reg == Arm64Register.X31 && i.Mnemonic == Arm64Mnemonic.STR ? 8 : 0;
                        if (field == null || cleared || width == 0 || i.MemIndexMode != Arm64MemoryIndexMode.Offset
                            || i.MemAddendReg != Arm64Register.INVALID || Get(i.MemBase).Kind != Kind.ManagedThis
                            || !field(i.MemOffset, width)) return false;
                        var effect = new NativeFieldClear(i.MemOffset, width);
                        if (fieldClear != null && fieldClear != effect) return false;
                        fieldClear = effect; cleared = true;
                        break;
                    case Arm64Mnemonic.ADRP:
                        if (i.Op0Reg is < Arm64Register.X0 or > Arm64Register.X30) return false;
                        Set(i.Op0Reg, new(Kind.Page, unchecked((ulong)((long)(at & ~0xfffUL) + i.Op1Imm))));
                        break;
                    case Arm64Mnemonic.MOV:
                        if (Arm64FunctionBoundaryProber.RegisterNumber(i.Op0Reg) is < 0 or > 30 || i.Op2Kind != Arm64OperandKind.None) return false;
                        if (i.Op1Kind == Arm64OperandKind.Immediate) Set(i.Op0Reg, new(Kind.Constant, unchecked((ulong)i.Op1Imm)));
                        else if (i.Op1Kind == Arm64OperandKind.Register)
                        {
                            // Distinguish MOV from ZR from ADD's MOV-from-SP alias using native encoding.
                            if (i.Op1Reg == Arm64Register.X31 || i.Op1Reg == Arm64Register.W31)
                            {
                                if ((word(at) & 0x7fffffe0U) != 0x2a1f03e0U) return false;
                                Set(i.Op0Reg, new(Kind.Constant));
                            }
                            else Set(i.Op0Reg, Get(i.Op1Reg));
                        }
                        else return false;
                        break;
                    case Arm64Mnemonic.ADD:
                        if (i.Op0Reg is < Arm64Register.X0 or > Arm64Register.X30
                            || i.Op2Kind != Arm64OperandKind.Immediate || (word(at) & (1U << 22)) != 0) return false;
                        if (i.Op1Reg == Arm64Register.X31) Set(i.Op0Reg, new(Kind.Address,at));
                        else if (Get(i.Op1Reg) is { Kind: Kind.Page } page)
                            Set(i.Op0Reg, new(Kind.Constant, unchecked((ulong)((long)page.Number + i.Op2Imm))));
                        else return false;
                        break; // inert addresses; dereferences still need their own proof
                    case Arm64Mnemonic.LDR:
                        if (i.Op0Reg is < Arm64Register.X0 or > Arm64Register.X30
                            || i.MemIndexMode != Arm64MemoryIndexMode.Offset || i.MemAddendReg != Arm64Register.INVALID) return false;
                        if(i.MemBase==Arm64Register.X31 && privateStackCell?.Invoke(at) is { } loadedSlot
                            && cells.TryGetValue(loadedSlot,out var loadedCell))
                        {Set(i.Op0Reg,loadedCell);break;}
                        var basis = Get(i.MemBase);
                        if (basis.Kind == Kind.Page && readOnlyPointer?.Invoke(unchecked((ulong)((long)basis.Number + i.MemOffset))) is { } pointer)
                            Set(i.Op0Reg, new(Kind.Constant, pointer));
                        else if (i.MemOffset == 0 && basis.Kind == Kind.Wrapper) Set(i.Op0Reg, new(Kind.ManagedException));
                        else if (i.MemOffset == 0 && basis.Kind == Kind.Constant && metadataSlot(basis.Number)) Set(i.Op0Reg, new(Kind.Metadata));
                        else if (basis.Kind == Kind.RuntimeMetadata && RgctxResolver.ResolveLoad(basis.Type, i.MemOffset, 8) is { } resolved)
                            Set(i.Op0Reg, new(Kind.RuntimeMetadata, Type: resolved));
                        else if (basis.Kind == Kind.RuntimeMetadata && OpaqueRgctxSlot(basis.Type, i.MemOffset))
                            Set(i.Op0Reg, new(Kind.Metadata));
                        else return false;
                        break;
                    case Arm64Mnemonic.CMP:
                        if (i.Op1Kind != Arm64OperandKind.Immediate || Get(i.Op0Reg) is not { Kind: Kind.Constant } left) return false;
                        equal = left.Number == unchecked((ulong)i.Op1Imm); break;
                    case Arm64Mnemonic.B:
                        if (i.MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL) next = i.BranchTarget;
                        else if (equal is { } eq && i.MnemonicConditionCode is Arm64ConditionCode.EQ or Arm64ConditionCode.NE)
                        { if (eq == (i.MnemonicConditionCode == Arm64ConditionCode.EQ)) next = i.BranchTarget; }
                        else return false;
                        break;
                    case Arm64Mnemonic.CBZ:
                    case Arm64Mnemonic.CBNZ:
                        var condition = Get(i.Op0Reg);
                        bool zero;
                        if (condition.Kind == Kind.Constant) zero = condition.Number == 0;
                        else if (condition.Kind is Kind.NativeException or Kind.ManagedException or Kind.Wrapper) zero = false;
                        else return false;
                        if (zero == (i.Mnemonic == Arm64Mnemonic.CBZ)) next = unchecked((ulong)((long)at + i.Op1Imm));
                        break;
                    case Arm64Mnemonic.BL:
                        var callee = i.BranchTarget; var argument = Get(Arm64Register.X0);
                        registers[Arm64Register.X30] = default;
                        if (name(callee) == "__cxa_begin_catch" && managed && argument.Kind == Kind.NativeException && !began)
                        { Clobber(); Set(Arm64Register.X0, new(Kind.Wrapper)); caught = began = true; }
                        else if (name(callee) == "__cxa_end_catch" && managed && caught)
                        {
                            Clobber(); caught = false; bookkeeping.Add(at);
                            secondary.Add((at, type, new(registers), cleared, inputs, new(cells)));
                        }
                        else if (empty(callee)) { emptyCalls.Add(at); equal = null; }
                        else if (!cleared && argument.Kind==Kind.Address
                            && cleanup?.Invoke(at,callee,argument.Number)==true)
                        { cleanupCalls.Add(at); cleared=true; Clobber(); }
                        else if (managed && began && !caught && argument.Kind == Kind.ManagedException && rethrow(callee, type))
                        { throwing.Add(at); return field == null && cleanup == null || cleared; }
                        else if (!managed && argument.Kind == Kind.NativeException
                            && (name(callee) == "_Unwind_Resume" || resume?.Invoke(callee) == true)) return field == null && cleanup == null || cleared;
                        else return false;
                        break;
                    default: return false;
                }
                at = next;
            }
            return false;
        }
        // A compiler may share the normal cleanup block with the exceptional
        // path. Its physical position is irrelevant: Run must still prove every
        // executed effect and end in the original exception's rethrow/resume.
        bool InRange(ulong at) => at >= frame.Start && at < frame.End && (at - frame.Start) % 4 == 0;
        int Index(ulong at) => checked((int)((at - frame.Start) / 4));
    }

    private static Arm64Register Alias(Arm64Register r)
        => r is >= Arm64Register.W0 and <= Arm64Register.W31 ? Arm64Register.X0 + (r - Arm64Register.W0) : r;

    // A constrained-call slot can be read without guessing its eventual method.
    // This opaque value cannot be dereferenced/called by this proof; only the
    // separately proven RET-only cleanup may consume it as an unused argument.
    private static bool OpaqueRgctxSlot(TypeAnalysisContext? source, long offset)
    {
        var entries = source switch
        {
            RgctxTableTypeAnalysisContext table => (table.OwnerType is GenericInstanceTypeAnalysisContext instance
                ? instance.GenericType : table.OwnerType).Definition?.RgctXs,
            MethodRgctxTableTypeAnalysisContext table => (table.OwnerMethod is ConcreteGenericMethodAnalysisContext instance
                ? instance.BaseMethodContext : table.OwnerMethod).Definition?.RgctXs,
            _ => null
        };
        return entries != null && OpaqueRgctxSlot(entries.Length, offset, index => entries[index].type);
    }

    internal static bool OpaqueRgctxSlot(int count, long offset, Func<int, Il2CppRGCTXDataType> kind)
        => offset >= 0 && offset % 8 == 0 && offset / 8 < count
            && kind((int)(offset / 8)) == Il2CppRGCTXDataType.IL2CPP_RGCTX_DATA_CONSTRAINED;

    internal static ulong? ConstantCapture(IReadOnlyList<Arm64Instruction> code, IReadOnlyList<ulong> uses,
        Arm64Register register, Func<ulong, ulong?> readOnlyPointer, NativeExceptionRegionGraph? graph = null)
    {
        if (register is < Arm64Register.X19 or > Arm64Register.X28 || uses.Count == 0 || code.Count == 0
            || graph is { IsComplete: false }) return null;
        var targets = uses.ToHashSet();
        var reached = new HashSet<ulong>();
        var values = new HashSet<ulong>();
        // Track reaching page/pointer values, not the number of assignments in
        // the entire method. Earlier uses of this register need not carry the
        // same value; all paths reaching the protected uses must agree.
        var pending = new Stack<(ulong Address, int State, ulong Value)>();
        var seen = new HashSet<(ulong, int, ulong)>(); pending.Push((code[0].Address, 0, 0));
        var budget = 32768;
        while (pending.TryPop(out var current))
        {
            if (--budget < 0) return null;
            var (at, state, value) = current;
            if (!seen.Add(current)) continue;
            if (at < code[0].Address || (at - code[0].Address) / 4 >= (ulong)code.Count || (at & 3) != 0) continue;
            if (targets.Contains(at))
            {
                reached.Add(at);
                if (state != 2) return null;
                values.Add(value);
                if (values.Count != 1) return null;
            }
            var i = code[(int)((at - code[0].Address) / 4)];
            if (!KnownEffects(i) || graph == null && i.Mnemonic is Arm64Mnemonic.BR or Arm64Mnemonic.BC) return null;
            if (i.Mnemonic == Arm64Mnemonic.ADRP && i.Op0Reg == register)
            { state = 1; value = unchecked((ulong)((long)(at & ~0xfffUL) + i.Op1Imm)); }
            else if (i.Mnemonic == Arm64Mnemonic.LDR && i.Op0Reg == register && i.MemBase == register
                && i.MemAddendReg == Arm64Register.INVALID && i.MemIndexMode == Arm64MemoryIndexMode.Offset)
            {
                var pointer = state == 1 ? readOnlyPointer(unchecked((ulong)((long)value + i.MemOffset))) : null;
                state = pointer.HasValue ? 2 : 0; value = pointer ?? 0;
            }
            else if (Writes(i, register)) { state = 0; value = 0; }
            if (graph != null)
            {
                if (!graph.Nodes.TryGetValue(at, out var node)) return null;
                foreach (var next in node.Successors) pending.Push((next, state, value));
                continue;
            }
            if (i.Mnemonic is Arm64Mnemonic.RET or Arm64Mnemonic.RETAA or Arm64Mnemonic.RETAB) continue;
            if (i.Mnemonic == Arm64Mnemonic.B)
            {
                pending.Push((i.BranchTarget, state, value));
                if (i.MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL) continue;
            }
            if (i.Mnemonic is Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ) pending.Push((unchecked((ulong)((long)at + i.Op1Imm)), state, value));
            if (i.Mnemonic is Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ) pending.Push((unchecked((ulong)((long)at + i.Op2Imm)), state, value));
            pending.Push((at + 4, state, value));
        }
        if (!targets.IsSubsetOf(reached)) return null;
        return values.Count == 1 ? values.Single() : null;
    }

    internal static bool Writes(Arm64Instruction i, Arm64Register register)
        {
            if (i.MemIndexMode is Arm64MemoryIndexMode.PreIndex or Arm64MemoryIndexMode.PostIndex && Alias(i.MemBase) == register) return true;
            if (i.Mnemonic is Arm64Mnemonic.LDP or Arm64Mnemonic.LDNP or Arm64Mnemonic.LDPSW or Arm64Mnemonic.LDXP or Arm64Mnemonic.LDAXP
                && Alias(i.Op1Reg) == register) return true;
            return i.Op0Kind == Arm64OperandKind.Register && Alias(i.Op0Reg) == register
                && i.Mnemonic is not (Arm64Mnemonic.STR or Arm64Mnemonic.STRB or Arm64Mnemonic.STRH or Arm64Mnemonic.STUR
                    or Arm64Mnemonic.STURB or Arm64Mnemonic.STURH or Arm64Mnemonic.STP or Arm64Mnemonic.STNP or Arm64Mnemonic.STLR
                    or Arm64Mnemonic.CMP or Arm64Mnemonic.CMN or Arm64Mnemonic.TST or Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ
                    or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ or Arm64Mnemonic.BLR);
        }

    internal static bool ArgumentCapture(IReadOnlyList<Arm64Instruction> code, IReadOnlyList<ulong> uses,
        Arm64Register incoming, Arm64Register captured, NativeExceptionRegionGraph? graph = null)
    {
        if (incoming is < Arm64Register.X0 or > Arm64Register.X7 || captured is < Arm64Register.X19 or > Arm64Register.X28
            || uses.Count == 0 || code.Count == 0 || graph is { IsComplete: false }) return false;
        var targets = uses.ToHashSet(); var reached = new HashSet<ulong>();
        var pending = new Stack<(ulong Address, uint Aliases)>(); var seen = new HashSet<(ulong, uint)>();
        uint Bit(Arm64Register r) => r is >= Arm64Register.X0 and <= Arm64Register.X30 ? 1U << (r - Arm64Register.X0) : 0;
        pending.Push((code[0].Address, Bit(incoming))); var budget = 32768;
        while (pending.TryPop(out var state))
        {
            if (--budget < 0) return false;
            if (!seen.Add(state)) continue;
            var (at, aliases) = state;
            if (at < code[0].Address || (at & 3) != 0 || (at-code[0].Address)/4 >= (ulong)code.Count) continue;
            if (targets.Contains(at))
            { reached.Add(at); if ((aliases & Bit(captured)) == 0) return false; }
            var instruction = code[(int)((at-code[0].Address)/4)];
            if (!KnownEffects(instruction) || graph == null && instruction.Mnemonic is Arm64Mnemonic.BR or Arm64Mnemonic.BC) return false;
            var copy = instruction.Mnemonic == Arm64Mnemonic.MOV && instruction.Op1Kind == Arm64OperandKind.Register
                && instruction.Op2Kind == Arm64OperandKind.None && Bit(instruction.Op0Reg) != 0
                && (aliases & Bit(instruction.Op1Reg)) != 0;
            for (var r = Arm64Register.X0; r <= Arm64Register.X30; r++) if (Writes(instruction,r)) aliases &= ~Bit(r);
            if (copy) aliases |= Bit(instruction.Op0Reg);
            if (instruction.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR) aliases &= ~(((1U<<19)-1) | Bit(Arm64Register.X30));
            if (graph != null)
            {
                if (!graph.Nodes.TryGetValue(at, out var node)) return false;
                foreach (var next in node.Successors) pending.Push((next, aliases));
                continue;
            }
            if (instruction.Mnemonic == Arm64Mnemonic.RET) continue;
            if (instruction.Mnemonic == Arm64Mnemonic.B)
            {
                pending.Push((instruction.BranchTarget,aliases));
                if (instruction.MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL) continue;
            }
            if (instruction.Mnemonic is Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ)
                pending.Push((unchecked((ulong)((long)at+instruction.Op1Imm)),aliases));
            if (instruction.Mnemonic is Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ)
                pending.Push((unchecked((ulong)((long)at+instruction.Op2Imm)),aliases));
            pending.Push((at+4,aliases));
        }
        return targets.IsSubsetOf(reached);
    }

    internal static bool KnownEffects(Arm64Instruction i) => i.Mnemonic is
        Arm64Mnemonic.ADR or Arm64Mnemonic.ADRP or Arm64Mnemonic.MOV or Arm64Mnemonic.MOVK or Arm64Mnemonic.MOVZ or Arm64Mnemonic.MOVI
        or Arm64Mnemonic.LDR or Arm64Mnemonic.LDRB or Arm64Mnemonic.LDRH or Arm64Mnemonic.LDRSB or Arm64Mnemonic.LDRSH
        or Arm64Mnemonic.LDRSW or Arm64Mnemonic.LDUR or Arm64Mnemonic.LDURB or Arm64Mnemonic.LDURH
        or Arm64Mnemonic.STR or Arm64Mnemonic.STRB or Arm64Mnemonic.STRH or Arm64Mnemonic.STUR or Arm64Mnemonic.STURB
        or Arm64Mnemonic.STURH or Arm64Mnemonic.STP or Arm64Mnemonic.LDP or Arm64Mnemonic.STNP or Arm64Mnemonic.LDNP
        or Arm64Mnemonic.ADD or Arm64Mnemonic.ADDS or Arm64Mnemonic.SUB or Arm64Mnemonic.SUBS
        or Arm64Mnemonic.CMP or Arm64Mnemonic.CMN or Arm64Mnemonic.TST or Arm64Mnemonic.FCMP or Arm64Mnemonic.FCMPE
        or Arm64Mnemonic.CINC or Arm64Mnemonic.CSET
        or Arm64Mnemonic.CSEL or Arm64Mnemonic.AND or Arm64Mnemonic.ANDS or Arm64Mnemonic.ORR or Arm64Mnemonic.EOR
        or Arm64Mnemonic.LSL or Arm64Mnemonic.LSR or Arm64Mnemonic.ASR or Arm64Mnemonic.MUL or Arm64Mnemonic.MADD
        or Arm64Mnemonic.SMADDL or Arm64Mnemonic.UMADDL or Arm64Mnemonic.SMSUBL or Arm64Mnemonic.UMSUBL
        or Arm64Mnemonic.SMULL or Arm64Mnemonic.UMULL
        or Arm64Mnemonic.SXTB or Arm64Mnemonic.SXTH or Arm64Mnemonic.SXTW
        or Arm64Mnemonic.UXTB or Arm64Mnemonic.UXTH
        or Arm64Mnemonic.MSUB or Arm64Mnemonic.UBFX or Arm64Mnemonic.SBFX or Arm64Mnemonic.NOP
        or Arm64Mnemonic.B or Arm64Mnemonic.BL or Arm64Mnemonic.BLR or Arm64Mnemonic.BR or Arm64Mnemonic.RET
        or Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ;
}
