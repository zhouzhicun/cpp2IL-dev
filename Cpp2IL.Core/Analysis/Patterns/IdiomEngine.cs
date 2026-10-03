using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis.Patterns;

/// <summary>
/// A declarative pattern engine over the typed ISIL graph. A C# construct survives IL2CPP as a fixed C++ template that
/// the optimizer then reorders, merges and spreads over blocks, so a pattern is matched on the <b>def-use</b> graph
/// (an anchor instruction plus the definitions its operands chase back to, with operand predicates on shape and
/// managed type), never on instruction order. An <see cref="Idiom"/> pairs such a pattern with the rewrite that
/// restores the managed operation it stands for.
/// </summary>
public sealed class MatchContext
{
    public readonly MethodAnalysisContext Method;
    public readonly ISILControlFlowGraph Cfg;
    public readonly Dictionary<LocalVariable, Instruction> Definitions = new();
    /// <summary>locals written more than once (out of SSA): their definition depends on where they are read</summary>
    public readonly HashSet<LocalVariable> MultiplyDefined = new();
    /// <summary>the instruction being matched, which decides which of several definitions of a local reaches it</summary>
    public Instruction? Current;
    public readonly Dictionary<Instruction, Block> HomeBlock = new();
    public readonly Dictionary<LocalVariable, List<Instruction>> Readers = new();
    public readonly Dictionary<string, IOperand> Captures = new();
    internal readonly Dictionary<string, (IOperand Operand, Instruction? At)> CapturedReads = new();
    public readonly Dictionary<string, Instruction> CapturedInstructions = new();
    /// <summary>per-analysis scratch space for idioms that keep state across anchors of one method</summary>
    public readonly Dictionary<string, object> Scratch = new();
    private DominatorInfo? _dominators;
    internal DominatorInfo BlockDominators => _dominators ??= new DominatorInfo(Cfg);
    private DataFlow.FrameMemoryFlow? _frameMemory;
    internal DataFlow.FrameMemoryFlow FrameMemory => _frameMemory ??= new(this);
    private readonly HashSet<LocalVariable> _storage;
    // Field mutation prevents value substitution, but does not erase the historical
    // producer used by aggregate-copy probes that separately prove their read window.
    private readonly HashSet<LocalVariable> _fieldStorage = new();

    public MatchContext(MethodAnalysisContext method) : this(method, null) { }

    // The caller may reuse this topology-only snapshot while blocks and edges are unchanged.
    // Instruction rewrites still require a fresh def/use and storage snapshot.
    internal MatchContext(MethodAnalysisContext method, DominatorInfo? dominators)
    {
        Method = method;
        Cfg = method.ControlFlowGraph!;
        _dominators = dominators;
        _storage = LocalStorageAccess.Collect(Cfg);
        // A field store mutates an aggregate local even though that instruction's
        // Destination is the field, not the local. Object references remain stable.
        foreach (var instruction in Cfg.Instructions)
            if (WrittenStorage(instruction) is FieldReference { Local: { } owner } && owner.Type?.IsValueType != false)
                _fieldStorage.Add(owner);
        MultiplyDefined.UnionWith(_storage);
        foreach (var block in Cfg.Blocks)
        {
            foreach (var instruction in block.Instructions)
            {
                HomeBlock[instruction] = block;
                if (instruction.Destination is LocalVariable defined && !_storage.Contains(defined) && !Definitions.TryAdd(defined, instruction))
                    MultiplyDefined.Add(defined);
                foreach (var read in ReadLocals(instruction))
                {
                    if (!Readers.TryGetValue(read, out var list))
                        Readers[read] = list = [];
                    list.Add(instruction);
                }
            }
        }
    }

    public static IEnumerable<LocalVariable> ReadLocals(Instruction instruction)
    {
        var destination = instruction.Destination;
        var destinationIndex = instruction.OpCode is OpCode.Call or OpCode.IndirectCall ? 1 : 0;
        for (var operandIndex = 0; operandIndex < instruction.Operands.Count; operandIndex++)
        {
            var operand = instruction.Operands[operandIndex];
            switch (operand)
            {
                // After SSA removal, x = x - 1 reads x as well as writing it. Only the destination
                // slot is a write; excluding every occurrence of that local loses its live-in value.
                case LocalVariable local when operandIndex != destinationIndex || !ReferenceEquals(local, destination):
                    yield return local;
                    break;
                case MemoryOperand memory:
                    if (memory.Base is LocalVariable b) yield return b;
                    if (memory.Index is LocalVariable i) yield return i;
                    break;
                case FieldReference { Local: { } fieldLocal }:
                    yield return fieldLocal;
                    break;
                case AddressOf { Target: LocalVariable addressed }:
                    yield return addressed;
                    break;
                case AddressOf { Target: FieldReference { Local: { } addressedFieldLocal } }:
                    yield return addressedFieldLocal;
                    break;
                case ArrayAccess access:
                    yield return access.Array;
                    foreach (var accessIndex in OperandLocals.Read(access.Index)) yield return accessIndex;
                    break;
                case AddressOf { Target: ArrayAccess addressedAccess }:
                    yield return addressedAccess.Array;
                    foreach (var addressedIndex in OperandLocals.Read(addressedAccess.Index)) yield return addressedIndex;
                    break;
                case ArrayLength length:
                    yield return length.Array;
                    break;
            }
        }
    }

    /// <summary>The instruction defining a local, through plain local-to-local copies.</summary>
    public Instruction? Definition(IOperand? operand, bool followCopies = true)
    {
        var at = Current;
        var visited = new HashSet<(LocalVariable, Instruction?)>();
        while (operand is LocalVariable local && visited.Add((local, at)) && Lookup(local, at) is { } definition)
        {
            if (followCopies && PlainCopy(definition) && definition.Operands[1] is LocalVariable source)
            {
                operand = source;
                at = definition; // A copy captures its source here, before any subsequent redefinition.
                continue;
            }
            return definition;
        }
        return null;
    }

    // A local's single definition; out of SSA, the nearest one above the current instruction in its block (a
    // definition elsewhere is not known to reach it, so a multiply-defined local without one there is unknown).
    private Instruction? Lookup(LocalVariable local, Instruction? at)
    {
        // A storage initializer is not the reaching value after writes through its address.
        if (_storage.Contains(local) || _fieldStorage.Contains(local)) return null;
        if (!MultiplyDefined.Contains(local))
            return Definitions.TryGetValue(local, out var single) && (at == null || Dominates(single, at)) ? single : null;
        if (at == null || !HomeBlock.TryGetValue(at, out var block))
            return null;
        var index = block.Instructions.IndexOf(at);
        for (var i = index - 1; i >= 0; i--)
            if (block.Instructions[i].Destination is LocalVariable defined && ReferenceEquals(defined, local))
                return block.Instructions[i];
        return null;
    }

    /// <summary>The operand itself, through plain copies: the value a local ultimately holds.</summary>
    public IOperand Root(IOperand operand)
    {
        var value = ValueAt(operand, Current);
        // Root is used as a replacement operand, so its value must still exist at the
        // current instruction. A historical register/field value is only a snapshot.
        return SameAt(value.Operand, value.At, value.Operand, Current, 0) ? value.Operand : operand;
    }

    private static bool PlainCopy(Instruction instruction) => instruction is
    {
        OpCode: OpCode.Move, Operands.Count: 2, MemoryAccessSize: 0, NativeMemoryAccess: null, NativeMemoryLane: null,
        IntegerMoveWidth: 0 or 64, FloatingMoveWidth: 0, IntegerToFloatBitMoveWidth: 0, SimdMoveWidth: 0 or 128
    };

    private (IOperand Operand, Instruction? At) ValueAt(IOperand operand, Instruction? at)
    {
        var visited = new HashSet<(LocalVariable, Instruction?)>();
        while (operand is LocalVariable local && visited.Add((local, at))
            && Lookup(local, at) is { } definition && PlainCopy(definition)
            && definition.Operands[1] is LocalVariable or FieldReference)
        {
            operand = definition.Operands[1];
            at = definition;
        }
        return (operand, at);
    }

    internal bool SameValue(IOperand a, Instruction? readA, IOperand b, Instruction? readB)
        => SameAt(a, readA, b, readB, 0);

    private bool SameAt(IOperand a, Instruction? readA, IOperand b, Instruction? readB, int depth)
    {
        if (depth > 32) return false;
        (a, readA) = ValueAt(a, readA); (b, readB) = ValueAt(b, readB);
        switch (a, b)
        {
            case (LocalVariable la, LocalVariable lb) when ReferenceEquals(la, lb):
                if (ReferenceEquals(readA, readB)) return true;
                if (_storage.Contains(la) || _fieldStorage.Contains(la)) return MemoryUnchanged(readA, readB);
                var first = Lookup(la, readA); var second = Lookup(la, readB);
                return first != null && ReferenceEquals(first, second)
                    || !Definitions.ContainsKey(la) && !MultiplyDefined.Contains(la);
            case (Immediate ia, Immediate ib): return ia.Value == ib.Value;
            case (FloatLiteral, FloatLiteral):
            case (DoubleLiteral, DoubleLiteral):
            case (StringLiteral, StringLiteral):
            case (TypeAnalysisContext, TypeAnalysisContext):
            case (MethodAnalysisContext, MethodAnalysisContext): return ReferenceEquals(a, b);
            case (FieldAnalysisContext fa, FieldAnalysisContext fb):
                return ReferenceEquals(fa, fb) && MemoryUnchanged(readA, readB);
            case (FieldReference fa, FieldReference fb):
                return ReferenceEquals(fa.Field, fb.Field) && fa.Offset == fb.Offset
                    && (fa.Local == null && fb.Local == null || fa.Local != null && fb.Local != null
                        && SameAt(fa.Local, readA, fb.Local, readB, depth + 1))
                    && MemoryUnchanged(readA, readB);
            case (ArrayAccess aa, ArrayAccess ab):
                return SameAt(aa.Array, readA, ab.Array, readB, depth + 1)
                    && SameAt(aa.Index, readA, ab.Index, readB, depth + 1) && MemoryUnchanged(readA, readB);
            default: return ReferenceEquals(a, b) && ReferenceEquals(readA, readB);
        }
    }

    // No alias assumptions: a write, unknown call or ordered access invalidates a memory
    // observation. Scan every path between dominating points, retaining safe SSA block crossings.
    internal bool MemoryUnchangedAfter(Instruction first, Instruction last)
    {
        if (!Dominates(first, last) || !HomeBlock.TryGetValue(first, out var begin) || !HomeBlock.TryGetValue(last, out var end)) return false;
        if (!ReferenceEquals(begin, end))
        {
            // A later loop iteration may reach the observation again without replaying its producer.
            // The window walker stops at the first observation, so reject such re-entry explicitly.
            var seen = new HashSet<Block>(); var pending = new Stack<Block>(end.Successors);
            while (pending.TryPop(out var block))
            {
                if (ReferenceEquals(block, begin)) continue;
                if (ReferenceEquals(block, end)) return false;
                if (seen.Add(block)) foreach (var successor in block.Successors) pending.Push(successor);
            }
        }
        return MemoryUnchanged(first, last, true);
    }

    private bool MemoryUnchanged(Instruction? first, Instruction? last, bool afterFirst = false)
    {
        if (ReferenceEquals(first, last)) return true;
        if (first == null || last == null || !HomeBlock.TryGetValue(first, out var begin)
            || !HomeBlock.TryGetValue(last, out var end)) return false;
        if (!Dominates(first, last))
        {
            if (!Dominates(last, first)) return false;
            (first, last) = (last, first); (begin, end) = (end, begin);
        }
        var reachesEnd = new HashSet<Block>(); var pending = new Stack<Block>(); pending.Push(end);
        while (pending.TryPop(out var predecessorBlock))
            if (reachesEnd.Add(predecessorBlock)) foreach (var predecessor in predecessorBlock.Predecessors) pending.Push(predecessor);
        var visited = new HashSet<Block>(); pending.Push(begin);
        while (pending.TryPop(out var block))
        {
            if (!reachesEnd.Contains(block) || !visited.Add(block)) continue;
            var start = ReferenceEquals(block, begin) ? block.Instructions.IndexOf(first) + (afterFirst ? 1 : 0) : 0;
            var finish = ReferenceEquals(block, end) ? block.Instructions.IndexOf(last) : block.Instructions.Count;
            if (start < 0 || finish < start) return false;
            for (var i = start; i < finish; i++)
                if (MayChangeMemory(block.Instructions[i])) return false;
            if (ReferenceEquals(block, end)) continue;
            foreach (var successor in block.Successors)
            {
                // A loop can revisit the prefix preceding the first observation.
                if (ReferenceEquals(successor, begin)) return false;
                pending.Push(successor);
            }
        }
        return visited.Contains(end);
    }

    private bool MayChangeMemory(Instruction instruction) => instruction.IsCall
        || instruction.OpCode is OpCode.IndirectCall or OpCode.WriteMemory or OpCode.WriteLocal
            or OpCode.Newobj or OpCode.ConstructObject or OpCode.NotImplemented or OpCode.Interrupt or OpCode.NativeTrap
        || instruction.NativeMemoryAccess is { Ordered: true }
        || instruction.ResolvedCallName != null
        || WrittenStorage(instruction) is MemoryOperand or FieldReference or FieldAnalysisContext or ArrayAccess or StackOffset
        || WrittenStorage(instruction) is LocalVariable local && (_storage.Contains(local) || _fieldStorage.Contains(local));

    // Destination intentionally omits operands classified as constants, including field
    // references and absolute addresses. Store effects must inspect the actual target slot.
    private static IOperand? WrittenStorage(Instruction instruction)
        => instruction.OpCode is OpCode.Move or OpCode.WriteMemory or OpCode.WriteLocal && instruction.Operands.Count > 0
            ? instruction.Operands[0] : instruction.Destination;

    public TypeAnalysisContext? TypeOf(IOperand? operand) => TypeOf(operand, 0);

    // a local typed as the erased object (an anchor's result, a phi of such) is looked through to what defined it
    private TypeAnalysisContext? TypeOf(IOperand? operand, int depth)
    {
        if (depth > 6)
            return null;
        switch (operand)
        {
            case LocalVariable { Type: { } type } when type.FullName != "System.Object":
                return type;
            case LocalVariable local:
                switch (Definition(local))
                {
                    case { OpCode: OpCode.Move, Operands: [_, FieldReference { Field.FieldType: { } loaded }] }:
                        return loaded;
                    case { OpCode: OpCode.Phi } phi:
                    {
                        TypeAnalysisContext? agreed = null;
                        foreach (var input in phi.Operands.Skip(1))
                        {
                            if (input is LocalVariable inputLocal && ReferenceEquals(inputLocal, local))
                                continue;
                            var candidate = TypeOf(input, depth + 1);
                            if (candidate == null || candidate.FullName == "System.Object")
                                continue; // an anchor result: says nothing yet
                            if (agreed != null && agreed.FullName != candidate.FullName)
                                return local.Type;
                            agreed = candidate;
                        }
                        return agreed ?? local.Type;
                    }
                    case { OpCode: OpCode.Call, Operands: [MethodAnalysisContext { IsVoid: false } callee, ..] } when callee.DeclaringType?.FullName != IlGenerator.HelpersFullName:
                        return callee.ReturnType;
                    default:
                        return local.Type;
                }
            case FieldReference field:
                return field.Field.FieldType;
            case AddressOf { Target: LocalVariable { Type: { } addressedType } }:
                return new ByRefTypeAnalysisContext(addressedType);
            default:
                return null;
        }
    }

    /// <summary>Distinct instructions reading the local, ignoring nops.</summary>
    public List<Instruction> DistinctReaders(LocalVariable local) =>
        Readers.TryGetValue(local, out var list) ? list.Where(i => i.OpCode != OpCode.Nop).Distinct().ToList() : [];

    /// <summary>
    /// A pure producer (an anchor call, an operator call, a move) whose result nobody reads any more is dropped, and
    /// so on up its own operands: the dead code eliminator keeps calls, so an idiom that consumed a chain clears it.
    /// </summary>
    public void DropIfUnused(IOperand? operand)
    {
        if (operand is not LocalVariable local || DistinctReaders(local).Count > 0)
            return;
        if (Definition(local) is not { OpCode: OpCode.Call or OpCode.Move or OpCode.Convert or OpCode.Newobj } producer || !ReferenceEquals(producer.Destination, local))
            return;
        if (producer.OpCode == OpCode.Call && producer.Operands[0] is MethodAnalysisContext callee
            && !(callee.DeclaringType?.FullName == IlGenerator.HelpersFullName || callee.Name.StartsWith("op_") || callee.Name is "Dot" or "Distance" or "Scale" or "Sqrt"))
            return;
        var sources = producer.Operands.Skip(producer.OpCode == OpCode.Call ? 2 : 1).ToList();
        foreach (var read in ReadLocals(producer))
            if (Readers.TryGetValue(read, out var list))
                list.RemoveAll(i => ReferenceEquals(i, producer));
        producer.OpCode = OpCode.Nop;
        producer.SetOperands();
        foreach (var source in sources)
            DropIfUnused(source);
    }

    public int ReaderCount(LocalVariable local) => Readers.TryGetValue(local, out var list) ? list.Count : 0;

    public TypeAnalysisContext? FindType(string fullName) => MetadataQueryIndex.GetOrCreate(Method.AppContext).FindType(fullName);

    public MethodAnalysisContext? FindMethod(string typeFullName, string name, params string[] parameterTypes)
    {
        var type = FindType(typeFullName);
        return type?.Methods.FirstOrDefault(m => m.Name == name && m.Parameters.Count == parameterTypes.Length
                                                 && m.Parameters.Select(p => p.ParameterType.FullName).SequenceEqual(parameterTypes));
    }

    public FieldAnalysisContext? FindField(TypeAnalysisContext type, string name) => type.Fields.FirstOrDefault(f => f.Name == name);

    public bool Dominates(Instruction a, Instruction b)
    {
        if (!HomeBlock.TryGetValue(a, out var blockA) || !HomeBlock.TryGetValue(b, out var blockB))
            return false;
        if (ReferenceEquals(blockA, blockB))
            return blockA.Instructions.IndexOf(a) < blockA.Instructions.IndexOf(b);
        return BlockDominators.Dominates(blockA, blockB);
    }

    public LocalVariable NewLocal(string name, TypeAnalysisContext? type) => new(name, new Register(null, "IDIOM"), type);

    public void InsertBefore(Instruction anchor, Instruction inserted)
    {
        var block = HomeBlock[anchor];
        block.Instructions.Insert(block.Instructions.IndexOf(anchor), inserted);
        HomeBlock[inserted] = block;
        Rewrote(inserted);
    }

    public void InsertAfter(Instruction anchor, Instruction inserted)
    {
        var block = HomeBlock[anchor];
        block.Instructions.Insert(block.Instructions.IndexOf(anchor) + 1, inserted);
        HomeBlock[inserted] = block;
        Rewrote(inserted);
    }

    /// <summary>Re-registers an instruction's definition and reads after its operands changed (or it was inserted).</summary>
    public void Rewrote(Instruction instruction)
    {
        _frameMemory = null;
        foreach (var list in Readers.Values)
            list.RemoveAll(i => ReferenceEquals(i, instruction));
        if (instruction.OpCode is OpCode.ReadLocal or OpCode.WriteLocal
            && instruction.Operands[instruction.OpCode == OpCode.ReadLocal ? 1 : 0] is LocalVariable slot)
        {
            _storage.Add(slot);
            Definitions.Remove(slot);
            MultiplyDefined.Add(slot);
        }
        if (WrittenStorage(instruction) is FieldReference { Local: { } owner } && owner.Type?.IsValueType != false)
        {
            _fieldStorage.Add(owner);
        }
        if (instruction.Destination is LocalVariable defined && !_storage.Contains(defined))
        {
            if (Definitions.TryGetValue(defined, out var previous) && !ReferenceEquals(previous, instruction)
                && ReferenceEquals(previous.Destination, defined)) MultiplyDefined.Add(defined);
            Definitions[defined] = instruction;
        }
        foreach (var read in ReadLocals(instruction))
        {
            if (!Readers.TryGetValue(read, out var list))
                Readers[read] = list = [];
            list.Add(instruction);
        }
    }

    /// <summary>An object-typed local that an idiom established as a struct is retyped, so the code around it reads as that struct.</summary>
    public static void Retype(IOperand operand, TypeAnalysisContext type)
    {
        if (operand is LocalVariable { Type: null or { FullName: "System.Object" } } local)
            local.Type = type;
    }
}

public delegate bool OperandPredicate(IOperand operand, MatchContext context);

/// <summary>Operand predicates, composable; a capture stores the operand under a name for the rewrite.</summary>
public static class Op
{
    public static readonly OperandPredicate Any = (_, _) => true;
    public static OperandPredicate Imm(long value) => (o, _) => o is Immediate { Value: var v } && v == value;
    public static readonly OperandPredicate AnyImm = (o, _) => o is Immediate;
    public static readonly OperandPredicate Local = (o, _) => o is LocalVariable;
    public static readonly OperandPredicate Field = (o, _) => o is FieldReference;

    public static OperandPredicate Typed(params string[] fullNames) => (o, c) => c.TypeOf(o) is { } t && fullNames.Contains(t.FullName);
    public static OperandPredicate TypedWhere(Func<TypeAnalysisContext, bool> test) => (o, c) => c.TypeOf(o) is { } t && test(t);

    public static OperandPredicate Capture(string name, OperandPredicate inner) => (o, c) =>
    {
        if (!inner(o, c))
            return false;
        if (c.Captures.TryGetValue(name, out var existing))
            return SameCaptured(name, existing, o, c);
        c.Captures[name] = o;
        c.CapturedReads[name] = (o, c.Current);
        return true;
    };

    private static bool SameCaptured(string name, IOperand existing, IOperand operand, MatchContext context)
        => context.SameValue(existing,
            context.CapturedReads.TryGetValue(name, out var captured) && ReferenceEquals(captured.Operand, existing) ? captured.At : context.Current,
            operand, context.Current);

    public static OperandPredicate Same(string name) => (o, c) => c.Captures.TryGetValue(name, out var existing) && SameCaptured(name, existing, o, c);

    public static OperandPredicate DefinedBy(InstructionPattern pattern) => (o, c) => c.Definition(o) is { } definition && pattern.Match(definition, c);

    public static OperandPredicate Or(params OperandPredicate[] alternatives) => (o, c) => alternatives.Any(a => a(o, c));
    public static OperandPredicate And(params OperandPredicate[] all) => (o, c) => all.All(a => a(o, c));

    public static bool SameValue(IOperand a, IOperand b, MatchContext c)
        => c.SameValue(a, c.Current, b, c.Current);
}

/// <summary>The shape of one instruction: opcode / callee, and a predicate per operand position.</summary>
public sealed class InstructionPattern
{
    public OpCode? OpCode;
    public string? CalleeName; // a Call's method by simple name (Cpp2ILHelpers helpers, Math.Sqrt) or "Type::Name"
    public readonly List<(int Index, OperandPredicate Predicate)> Operands = [];
    public string? Capture;

    public static InstructionPattern Call(string calleeName, params OperandPredicate[] operands)
    {
        var pattern = new InstructionPattern { OpCode = ISIL.OpCode.Call, CalleeName = calleeName };
        for (var i = 0; i < operands.Length; i++)
            pattern.Operands.Add((i + 1, operands[i])); // [0] is the callee
        return pattern;
    }

    public static InstructionPattern Of(OpCode opCode, params OperandPredicate[] operands)
    {
        var pattern = new InstructionPattern { OpCode = opCode };
        for (var i = 0; i < operands.Length; i++)
            pattern.Operands.Add((i, operands[i]));
        return pattern;
    }

    public InstructionPattern As(string name)
    {
        Capture = name;
        return this;
    }

    public bool Match(Instruction instruction, MatchContext context)
    {
        if (OpCode is { } opCode && instruction.OpCode != opCode)
            return false;
        if (CalleeName != null && CalleeName != "*" && !CalleeMatches(instruction))
            return false;
        var outer = context.Current;
        context.Current = instruction;
        try
        {
            foreach (var (index, predicate) in Operands)
            {
                if (index >= instruction.Operands.Count || !predicate(instruction.Operands[index], context))
                    return false;
            }
            if (Capture != null)
                context.CapturedInstructions[Capture] = instruction;
            return true;
        }
        finally { context.Current = outer; }
    }

    private bool CalleeMatches(Instruction instruction)
    {
        if (instruction.Operands.Count == 0 || instruction.Operands[0] is not MethodAnalysisContext callee)
            return false;
        if (callee.Name == CalleeName)
            return true;
        return CalleeName!.Contains("::") && $"{callee.DeclaringType?.Name}::{callee.Name}" == CalleeName;
    }
}

public abstract class Idiom
{
    public abstract string Name { get; }
    /// <summary>A cheap filter selecting the instructions worth trying the pattern on.</summary>
    public abstract bool Anchors(Instruction instruction);
    public abstract InstructionPattern Pattern { get; }
    /// <summary>Restores the managed operation; returns false to leave the instruction as it was.</summary>
    public abstract bool Rewrite(Instruction anchor, MatchContext context);
}

public static class IdiomEngine
{
    public static bool Run(MethodAnalysisContext method, IReadOnlyList<Idiom> idioms, string logSource)
    {
        var cfg = method.ControlFlowGraph!;
        var changedAny = false;
        Logging.Logger.VerboseNewline($"idiom engine: {method.DeclaringType?.Name}::{method.Name} {cfg.Blocks.Count} blocks", logSource);
        if (System.Environment.GetEnvironmentVariable("CPP2IL_IDIOM_TRACE") is { Length: > 0 } trace)
            foreach (var block in cfg.Blocks)
                foreach (var instruction in block.Instructions)
                    if (instruction.ToString().Contains(trace))
                        Logging.Logger.VerboseNewline($"idiom trace b{block.ID}: {instruction}", logSource);

        for (var round = 0; round < 8; round++)
        {
            var context = new MatchContext(method);
            var changed = false;

            foreach (var block in cfg.Blocks.ToList())
            {
                foreach (var instruction in block.Instructions.ToList())
                {
                    if (!context.HomeBlock.ContainsKey(instruction))
                        continue;
                    foreach (var idiom in idioms)
                    {
                        if (!idiom.Anchors(instruction))
                            continue;
                        context.Captures.Clear();
                        context.CapturedReads.Clear();
                        context.CapturedInstructions.Clear();
                        context.Current = instruction;
                        if (!idiom.Pattern.Match(instruction, context))
                            continue;
                        if (!idiom.Rewrite(instruction, context))
                            continue;
                        Logging.Logger.VerboseNewline($"idiom {idiom.Name} in {method.DeclaringType?.Name}::{method.Name}: {instruction}", logSource);
                        changed = true;
                        break;
                    }
                }
            }

            if (!changed)
                break;
            changedAny = true;
            DeadCodeEliminator.Run(cfg);
        }

        return changedAny;
    }
}
