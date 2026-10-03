using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Idioms;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Model;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Prove a closed SSA region of two-float native values, then lower it at its original execution sites.
/// The lane snapshots, not addresses or deferred field reads, cross calls and block boundaries.
/// </summary>
internal static class PackedFloatSnapshotRecovery
{
    private sealed record Load(IOperand Owner, TypeAnalysisContext Element, Arm64HfaLayout.Leaf[] Fields, bool Static = false);
    private sealed record Node(Instruction Instruction, LocalVariable Result, LocalVariable[] Lanes,
        OpCode Operation, IOperand[][] Inputs, Load? Load, bool RawBits = false, bool AbsoluteDifference = false);

    internal static bool Run(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        if (!cfg.Instructions.Any(i => i.NativeSimdOperation != null || VectorIdioms.SimdName(i) == "SimdEXTRACTS2"
            || i is { OpCode: OpCode.Move, MemoryAccessSize: 8, NativeMemoryAccess: { Floating: true, Ordered: false } }
            || i is { OpCode: OpCode.Move, MemoryAccessSize: 8, NativeMemoryLane: { TransferByteCount: 16 or 32, ByteCount: 8, Ordered: false } })) return false;
        var context = new MatchContext(method);
        var nodes = new Dictionary<LocalVariable, Node>(); var visiting = new HashSet<LocalVariable>();
        var owners = new Dictionary<LocalVariable, Node>(); var ordinal = method.Locals.Count;
        var single = method.AppContext.SystemTypes.SystemSingleType;
        var arrays = new ArrayAddressDetector(cfg, method.AppContext.Binary.PointerSizeBytes);
        var trace = Environment.GetEnvironmentVariable("CPP2IL_PACKED_FLOAT_TRACE") == method.UnderlyingPointer.ToString("X");
        HashSet<LocalVariable>? closedFrames = null;
        void Trace(string message) { if (trace) Logging.Logger.InfoNewline(message, "PackedFloat"); }
        LocalVariable Fresh(TypeAnalysisContext? type = null) => new("packedFloat" + ordinal, new Register(null, "PACKED_FLOAT_" + ordinal++), type ?? single);
        bool Reaches(LocalVariable local, Instruction at) => ArrayElementAddressRecovery.Stable(local, context)
            && (context.Definitions.TryGetValue(local, out var def) ? context.Dominates(def, at) : method.ParameterLocals.Contains(local));

        Node? Plan(LocalVariable value, Instruction? at = null)
        {
            // Frame cells also have implicit readers through addresses and other SSA
            // versions. Keep the complete store at this memory boundary; register-reader
            // closure alone cannot prove that either half of it is dead.
            if ((FrameSlots.OffsetOf(value) != null && !(closedFrames ??= ClosedFrameCells(method, context)).Contains(value))
                || !ArrayElementAddressRecovery.Stable(value, context)
                || !context.Definitions.TryGetValue(value, out var def) || at != null && !context.Dominates(def, at)) return null;
            if (nodes.TryGetValue(value, out var existing)) return existing;
            if (visiting.Count >= 128 || !visiting.Add(value)) return null;
            Node? result = null;
            try
            {
                if (def is { OpCode: OpCode.Move, Operands: [_, var memory], MemoryAccessSize: 8 }
                    && (def is { NativeMemoryAccess: { ByteCount: 8, RegisterWidth: 64, Signed: false, Floating: true, Ordered: false }, NativeMemoryLane: null }
                        || def.NativeMemoryLane is { TransferByteCount: 16 or 32, ByteCount: 8, Ordered: false } transfer
                            && transfer.Offset >= 0 && transfer.Offset % 8 == 0 && transfer.Offset + 8 <= transfer.TransferByteCount
                            && def.NativeMemoryAccess is null or { Ordered: false })
                    && ResolveLoad(memory, def) is { } load)
                    result = new(def, value, [Fresh(), Fresh()], OpCode.Move, [], load);
                else if (def is { OpCode: OpCode.Move, FloatingMoveWidth: 0 or 64, IntegerMoveWidth: 0 or 64,
                        IntegerToFloatBitMoveWidth: 0, Operands: [_, LocalVariable copied] }
                    && (def.MemoryAccessSize == 0 && def.NativeMemoryAccess == null && def.NativeMemoryLane == null
                        || def.MemoryAccessSize == 8 && def.NativeMemoryLane is { TransferByteCount: 16 or 32, ByteCount: 8, Ordered: false }
                        && def.NativeMemoryAccess is null or { ByteCount: 8, RegisterWidth: 64, Ordered: false })
                    && Plan(copied, def) is { Lanes.Length: 2 or 4 } copiedPair)
                    result = new(def, value, copiedPair.Lanes.Select(_ => Fresh()).ToArray(), OpCode.Move,
                        copiedPair.Lanes.Select(l => new IOperand[] { l }).ToArray(), null);
                else if (def.OpCode == OpCode.Phi && context.HomeBlock.TryGetValue(def, out var block)
                    && block.Predecessors.Count == def.Operands.Count - 1)
                {
                    // Reserve the two phi names before visiting backedges. Their definitions
                    // remain at this join, so a loop-carried packed value can reference them
                    // while its arithmetic inputs are proved. Closure pruning rejects any
                    // dependency whose eventual proof fails.
                    var provisional = new Node(def, value, [Fresh(), Fresh()], OpCode.Phi, [[], []], null);
                    nodes[value] = provisional;
                    foreach (var lane in provisional.Lanes) owners[lane] = provisional;
                    var incoming = new List<Node>();
                    for (var edge = 0; edge < block.Predecessors.Count; edge++)
                    {
                        if (def.Operands[edge + 1] is not LocalVariable source || Plan(source) is not { Lanes.Length: 2 } pair)
                            break;
                        var predecessor = block.Predecessors[edge];
                        var end = predecessor.Instructions.LastOrDefault();
                        if (end == null || !ReferenceEquals(pair.Instruction, end) && !context.Dominates(pair.Instruction, end)) break;
                        incoming.Add(pair);
                    }
                    // The incoming definitions need to reach their own edges, not dominate the join.
                    // A cyclic or incomplete region remains native and can be retried by a later pass.
                    if (incoming.Count > 0 && incoming.Count == block.Predecessors.Count)
                        result = provisional with { Inputs =
                            [incoming.Select(n => (IOperand)n.Lanes[0]).ToArray(), incoming.Select(n => (IOperand)n.Lanes[1]).ToArray()] };
                    else nodes.Remove(value);
                }
                else if (def is { OpCode: OpCode.Move, FloatingMoveWidth: 32, MemoryAccessSize: 0,
                        NativeMemoryAccess: null, NativeMemoryLane: null, Operands: [_, var lowSource] }
                    && Scalar(lowSource, 0, def) is { } low)
                    result = new(def, value, [Fresh(), Fresh()], OpCode.Move, [[low], [new FloatLiteral(0)]], null);
                else if (def is { OpCode: OpCode.ExtractIntegerWord,
                        Operands: [_, TypeAnalysisContext { FullName: "System.Int32" or "System.UInt32" } integer,
                            LocalVariable wordParent, Immediate { Value: 0 or 4 } byteOffset] }
                    && Plan(wordParent, def) is { Lanes.Length: 2 or 4 } floatWords)
                    result = new(def, value, [Fresh(integer)], OpCode.BitCast,
                        [[method.AppContext.SystemTypes.SystemInt32Type, floatWords.Lanes[(int)byteOffset.Value / 4], single]], null);
                else if (VectorIdioms.SimdName(def) == "SimdEXTRACTS2"
                    && def.Operands is [_, _, LocalVariable parent, Immediate { Value: >= 0 and < 4 } lane]
                    && Plan(parent, def) is { } pair && lane.Value < pair.Lanes.Length)
                    result = new(def, value, [Fresh()], OpCode.Move, [[pair.Lanes[(int)lane.Value]]], null);
                else if (VectorIdioms.SimdName(def) == "SimdJOINPAIRS2"
                    && def.NativeSimdOperation is { LaneCount: 4, ElementBitWidth: 32 }
                    && Input(def.Operands[2], null, def) is { } lowPair && Input(def.Operands[3], null, def) is { } highPair)
                    result = new(def, value, [Fresh(), Fresh(), Fresh(), Fresh()], OpCode.Move,
                        lowPair.Concat(highPair).Select(l => new IOperand[] { l }).ToArray(), null);
                else if (VectorIdioms.SimdName(def) == "SimdINSERTS4"
                    && def.Operands is [_, _, var prior, var insertedSource, Immediate { Value: >= 0 and < 2 } targetLane,
                        Immediate { Value: >= 0 and < 2 } sourceLane]
                    && Scalar(prior, 1 - (int)targetLane.Value, def, true) is { } retained
                    && Scalar(insertedSource, (int)sourceLane.Value, def, true) is { } inserted)
                    result = new(def, value, [Fresh(), Fresh()], OpCode.Move,
                        targetLane.Value == 0 ? [[inserted], [retained]] : [[retained], [inserted]], null);
                else if (def.NativeSimdOperation is { LaneCount: 2, ElementBitWidth: 32 } shape)
                {
                    var name = VectorIdioms.SimdName(def);
                    if (name == "SimdPAIR2" && shape.FirstLane is { } firstLane && shape.SecondLane is { } secondLane
                        && Scalar(def.Operands[2], firstLane, def, true) is { } firstScalar
                        && Scalar(def.Operands[3], secondLane, def, true) is { } secondScalar)
                        result = new(def, value, [Fresh(), Fresh()], OpCode.Move, [[firstScalar], [secondScalar]], null);
                    else if (name == "SimdDUP1" && shape.FirstLane is { } splatLane
                        && Scalar(def.Operands[2], splatLane, def, true) is { } splat)
                        result = new(def, value, [Fresh(), Fresh()], OpCode.Move, [[splat], [splat]], null);
                    else if (name == "SimdREV641" && def.Operands[2] is LocalVariable source && Plan(source, def) is { Lanes.Length: 2 } reversed)
                        result = new(def, value, [Fresh(), Fresh()], OpCode.Move, [[reversed.Lanes[1]], [reversed.Lanes[0]]], null);
                    else if (name == "SimdFNEG1" && Input(def.Operands[2], null, def) is { } negated)
                        result = new(def, value, [Fresh(), Fresh()], OpCode.Negate, [[negated[0]], [negated[1]]], null);
                    else if (name is "SimdFADD2" or "SimdFSUB2" or "SimdFMUL2" or "SimdFDIV2" or "SimdFABD2")
                    {
                        var a = Input(def.Operands[2], shape.FirstLane, def);
                        var b = Input(def.Operands[3], shape.SecondLane, def);
                        if (a != null && b != null)
                            result = new(def, value, [Fresh(), Fresh()], name switch
                            { "SimdFADD2" => OpCode.Add, "SimdFSUB2" or "SimdFABD2" => OpCode.Subtract, "SimdFMUL2" => OpCode.Multiply, _ => OpCode.Divide },
                                [[a[0], b[0]], [a[1], b[1]]], null, AbsoluteDifference: name == "SimdFABD2");
                    }
                }
                else if (value.Type?.FullName is "System.Int64" or "System.UInt64"
                    && def is { IntegerArithmeticWidth: 64, OpCode: OpCode.And or OpCode.Or or OpCode.Xor })
                {
                    // BSL/BIF/BIT are lowered as exact 64-bit integer masks. Their result
                    // can feed a .2S operation without becoming a numeric float conversion.
                    // Keep the integer definition and all its readers; add lane snapshots
                    // after it only when a proved floating consumer actually demands them.
                    result = new(def, value, [Fresh(), Fresh()], OpCode.Move, [[], []], null, RawBits: true);
                }
                else if ((value.Type == null || value.Type.FullName is "System.Int64" or "System.UInt64")
                    && def is { OpCode: OpCode.Move, AggregateStoreSize: 0, IntegerToFloatBitMoveWidth: 0,
                        FloatingMoveWidth: 0 or 64, IntegerMoveWidth: 0 or 64,
                        Operands: [_, LocalVariable { Type.FullName: "System.Int64" or "System.UInt64" } frameWord] }
                    && FrameSlots.OffsetOf(frameWord) != null
                    && def.MemoryAccessSize == 8 && (def.NativeMemoryAccess is { ByteCount: 8, RegisterWidth: 64, Ordered: false }
                        || def.NativeMemoryLane is { ByteCount: 8, TransferByteCount: 16 or 32, Ordered: false }))
                    // A preserved frame word may be reloaded into D/Q before scalar or
                    // SIMD use. Capture its two float views at that load, leaving all raw
                    // users and the memory operation intact.
                    result = new(def, value, [Fresh(), Fresh()], OpCode.Move, [[], []], null, RawBits: true);
                if (result != null)
                {
                    nodes[value] = result;
                    foreach (var lane in result.Lanes) owners[lane] = result;
                }
                else Trace($"unresolved 0x{def.Address:X}: {def}; shape={def.NativeSimdOperation}");
                return result;
            }
            finally { visiting.Remove(value); }
        }

        IOperand? Scalar(IOperand operand, int lane, Instruction at, bool bits = false, int depth = 0)
        {
            if (depth > 16) return null;
            if (bits && operand is Immediate immediateBits && lane is 0 or 1)
                return new FloatLiteral(BitConverter.Int32BitsToSingle(unchecked((int)((ulong)immediateBits.Value >> (lane * 32)))));
            if (operand is LocalVariable local)
            {
                if (Plan(local, at) is { } packed) return lane >= 0 && lane < packed.Lanes.Length ? packed.Lanes[lane] : null;
                // An INS chain may overwrite both lanes without ever reading the old pair.
                // Follow just the requested lane; do not require the overwritten lane to exist.
                if (Reaches(local, at) && context.Definitions.TryGetValue(local, out var definition))
                {
                    if (bits && lane is 0 or 1 && definition is { OpCode: OpCode.Move, Operands: [_, Immediate rawBits] })
                        return Scalar(rawBits, lane, definition, true, depth + 1);
                    if (VectorIdioms.SimdName(definition) == "SimdINSERTS4"
                        && definition.Operands is [_, _, var prior, var inserted, Immediate targetLane, Immediate sourceLane])
                        return lane == targetLane.Value ? Scalar(inserted, (int)sourceLane.Value, definition, bits, depth + 1)
                            : Scalar(prior, lane, definition, bits, depth + 1);
                    if (definition is { OpCode: OpCode.Move, MemoryAccessSize: 0, FloatingMoveWidth: 0 or 64,
                        IntegerMoveWidth: 0 or 64, IntegerToFloatBitMoveWidth: 0, Operands: [_, LocalVariable copied] })
                        return Scalar(copied, lane, definition, bits, depth + 1);
                }
                if (lane != 0 || !Reaches(local, at)) return null;
                if (local.Type?.FullName == "System.Single") return local;
                // Constants can have been copied through a W register before DUP.
                if (bits && context.Definition(local) is { OpCode: OpCode.Move, Operands: [_, Immediate constant] })
                    return new FloatLiteral(BitConverter.Int32BitsToSingle(unchecked((int)constant.Value)));
                return null;
            }
            if (lane != 0) return null;
            // This operand is read at this node's original instruction, not at a
            // later consumer. Keep earlier local snapshots as locals above.
            if (operand is FieldReference { Field.FieldType.FullName: "System.Single" } field
                && (field.Field.IsStatic || Reaches(field.Local, at))) return field;
            return operand is FloatLiteral ? operand : bits && operand is Immediate immediate
                ? new FloatLiteral(BitConverter.Int32BitsToSingle(unchecked((int)immediate.Value))) : null;
        }
        IOperand[]? Input(IOperand operand, int? broadcast, Instruction at)
        {
            if (broadcast is { } lane)
                return Scalar(operand, lane, at) is { } scalar ? [scalar, scalar] : null;
            // Constant propagation preserves a MOVI D-register's entire 64-bit pattern.
            // At a proved .2S consumer, split those bits into two floats rather than
            // treating the integer (especially zero) as a managed object argument.
            if (operand is DoubleLiteral wideBits)
                return Input(new Immediate(BitConverter.DoubleToInt64Bits(wideBits.Value)), null, at);
            if (operand is LocalVariable wideConstant && Reaches(wideConstant, at)
                && context.Definition(wideConstant) is { OpCode: OpCode.Move, Operands: [_, DoubleLiteral wideLiteral] })
                return Input(wideLiteral, null, at);
            if (operand is Immediate bits)
                return [new FloatLiteral(BitConverter.Int32BitsToSingle(unchecked((int)bits.Value))),
                    new FloatLiteral(BitConverter.Int32BitsToSingle(unchecked((int)((ulong)bits.Value >> 32))))];
            if (ConstantFolder.IntegerAt(operand, at, context) is { } expressionBits)
                return Input(expressionBits, null, at);
            if (operand is LocalVariable constant && Reaches(constant, at)
                && context.Definition(constant) is { OpCode: OpCode.Move, MemoryAccessSize: 0,
                    IntegerMoveWidth: 0 or 64, FloatingMoveWidth: 0 or 64, IntegerToFloatBitMoveWidth: 0,
                    NativeMemoryAccess: null, NativeMemoryLane: null, Operands: [_, Immediate constantBits] })
                return Input(constantBits, null, at);
            return operand is LocalVariable local && Plan(local, at) is { Lanes.Length: 2 } pair ? [.. pair.Lanes] : null;
        }

        Load? ResolveLoad(IOperand memory, Instruction at)
        {
            Load? Region(IOperand owner, TypeAnalysisContext type, long start)
            {
                if (start < 0 || Arm64HfaLayout.Get(type) is not { } layout) return null;
                var fields = layout.Where(l => l.Offset >= start && l.Offset < start + 8).ToArray();
                // A Vector3's final native pair has one managed lane. It may be lowered
                // only if demand analysis proves that the padding lane is never observed.
                return fields.Length is 1 or 2 && fields.All(f => f.Type.FullName == "System.Single")
                    && fields[0].Offset == start && (fields.Length == 1 || fields[1].Offset == start + 4)
                    ? new(owner, type, fields) : null;
            }
            Load? ObjectRegion(LocalVariable owner, TypeAnalysisContext type, long start, bool statics = false)
            {
                Arm64HfaLayout.Leaf? Leaf(TypeAnalysisContext current, long offset, int depth)
                {
                    if (depth > 8) return null;
                    var layout = TypeMemoryLayoutIndex.GetOrCreate(method.AppContext).GetLayout(current);
                    var fields = (statics && depth == 0 ? layout.StaticFields : layout.InstanceFields)
                        .Where(f => !statics || depth != 0 || f.Field.DeclaringType.FullName == current.FullName)
                        .Where(f => f.Offset is { } begin && f.Size is { } size && offset >= begin && offset + 4 <= begin + size).ToArray();
                    if (fields.Length != 1 || fields[0].Offset is not { } fieldOffset) return null;
                    var field = fields[0]; var innerOffset = offset - fieldOffset;
                    if (field.FieldType.FullName == "System.Single" && innerOffset == 0)
                        return new(offset, field.FieldType, [(field.Field, fieldOffset)]);
                    if (!field.FieldType.IsValueType || Leaf(field.FieldType, innerOffset, depth + 1) is not { } nested) return null;
                    return new(offset, nested.Type, [(field.Field, fieldOffset), .. nested.Path]);
                }
                return Leaf(type, start, 0) is { } first && Leaf(type, start + 4, 0) is { } second
                    ? new(owner, type, [first, second], statics) : null;
            }
            if (memory is FieldReference field)
            {
                if (field.Field.IsStatic)
                    return field.Offset >= 0 && field.Local.Type is not ThreadStaticFieldStorageTypeAnalysisContext
                        ? ObjectRegion(field.Local, field.Field.DeclaringType, field.Offset, true) : null;
                // A native pair may straddle adjacent embedded structs. Walk the proven
                // address-of chain back to its managed object, then query both exact fields.
                if (field.Local is { } root)
                {
                    long start = field.Offset; var seen = new HashSet<LocalVariable>();
                    while (seen.Add(root) && root.Type is ByRefTypeAnalysisContext
                        && context.Definition(root) is { OpCode: OpCode.Move, Operands: [_, AddressOf { Target: FieldReference { Local: { } parent } outer }] })
                    { start += outer.Offset; root = parent; }
                    if (root.Type is { IsValueType: false } rootType && rootType is not WrappedTypeAnalysisContext
                        && ObjectRegion(root, rootType, start) is { } objectRegion) return objectRegion;
                }
                // The owner is evaluated at the original load, and only the captured floats
                // flow onward. Address-taking or later mutation of that owner does not make
                // the snapshot invalid; requiring an immutable owner rejects struct arguments.
                if (field.Field.FieldType.IsValueType && Arm64HfaLayout.Get(field.Field.FieldType) != null)
                    return Region(new AddressOf(field), field.Field.FieldType, 0);
                if (field.Field.FieldType.FullName == "System.Single" && field.Local is { } owner
                    && owner.Type is ByRefTypeAnalysisContext { ElementType: var element })
                    return Region(owner, element, field.Offset);
                return null;
            }
            var pointer = method.AppContext.Binary.PointerSizeBytes;
            if (memory is MemoryOperand { Base: LocalVariable { Type: StaticFieldStorageTypeAnalysisContext storage } staticOwner,
                    Index: null, Scale: 0, Addend: >= 0 } staticMemory)
                return ObjectRegion(staticOwner, storage.OwnerType, staticMemory.Addend, true);
            if (memory is MemoryOperand { Base: LocalVariable { Type: ByRefTypeAnalysisContext { ElementType: var referenced } } reference,
                    Index: null, Scale: 0, Addend: var relative } && Reaches(reference, at))
                return Region(reference, referenced, relative);
            // Follow proved wide address snapshots while SSA still retains merge values. Waiting
            // for post-SSA array folding loses the single-definition proof for clamped factors.
            if (memory is MemoryOperand rawPointer
                && AggregateArrayStoreRecovery.ArrayAddress(rawPointer, at, pointer * 8, context) is { } normalizedBase)
                memory = normalizedBase;
            long offset = 0; ArrayAccess? access = memory as ArrayAccess;
            if (memory is MemoryOperand raw && arrays.Probe(raw, at) is { ElementDelta: 0 } region)
            { access = new(region.Array, region.Index); offset = region.FieldOffset; }
            if (access?.Array.Type is not SzArrayTypeAnalysisContext arrayType || offset < 0
                || !Reaches(access.Array, at) || access.Index is not (LocalVariable or Immediate)
                || access.Index is LocalVariable idx && !Reaches(idx, at)) return null;
            return Region(new AddressOf(access), arrayType.ElementType, offset);
        }

        // Start at joins so a loop-carried pair reserves its lane phis before
        // discovering the arithmetic producer on its backedge.
        foreach (var instruction in cfg.Instructions.ToArray())
            if (instruction is { OpCode: OpCode.Phi, Destination: LocalVariable merged }) Plan(merged);
        foreach (var instruction in cfg.Instructions.ToArray())
            if ((instruction.NativeSimdOperation != null || instruction.OpCode == OpCode.ExtractIntegerWord || VectorIdioms.SimdName(instruction) == "SimdEXTRACTS2"
                    || instruction is { OpCode: OpCode.Move, Operands: [_, LocalVariable or MemoryOperand or FieldReference or ArrayAccess] })
                && instruction.Destination is LocalVariable result) Plan(result);
        if (nodes.Count == 0) return false;

        // A proved D-register store consumes both snapshots. Resolve its destination at the
        // original write site; never widen a partial Vector4 write into a whole-value copy.
        var stores = new Dictionary<Instruction, (Node Value, Load Target)>();
        foreach (var instruction in cfg.Instructions)
            if (instruction is { OpCode: OpCode.Move, MemoryAccessSize: 8,
                    Operands: [var target, LocalVariable source] }
                && (instruction is { NativeMemoryLane: null, NativeMemoryAccess: { ByteCount: 8, RegisterWidth: 64, Signed: false, Floating: true, Ordered: false } }
                    || instruction.NativeMemoryLane is { TransferByteCount: 16 or 32, ByteCount: 8, Ordered: false } transfer
                        && transfer.Offset >= 0 && transfer.Offset % 8 == 0 && transfer.Offset + 8 <= transfer.TransferByteCount
                        && instruction.NativeMemoryAccess is null or { Ordered: false })
                && (target is not FieldReference fieldTarget || !ReferenceEquals(fieldTarget.Local, source))
                && nodes.TryGetValue(source, out var node) && node.Lanes.Length == 2
                && ResolveLoad(target, instruction) is { Fields.Length: 2 } region)
                stores[instruction] = (node, region);

        // Prune to a closed region. A packed result with an opaque/whole-width consumer cannot be
        // replaced with its low float. A later pass can retry when that consumer becomes understood.
        bool ScalarFlow(Instruction reader, LocalVariable source, HashSet<Instruction> seen)
        {
            if (ScalarConsumer(reader, source, method)) return true;
            // SSA joins can carry either a packed register or a scalar definition. Only
            // narrow such a path when every eventual use observes the low float.
            if (reader.OpCode is not (OpCode.Move or OpCode.Phi)
                || reader.MemoryAccessSize != 0 || reader.NativeMemoryAccess != null || reader.NativeMemoryLane != null
                || reader.IntegerToFloatBitMoveWidth != 0
                || reader.FloatingMoveWidth is not (0 or 32 or 64) || reader.IntegerMoveWidth is not (0 or 64)
                || reader.Destination is not LocalVariable next || next.Type?.FullName != "System.Single"
                || !ArrayElementAddressRecovery.Stable(next, context)
                || MatchContext.ReadLocals(reader).Count(l => ReferenceEquals(l, source))
                    != reader.Operands.Skip(1).Count(o => ReferenceEquals(o, source))) return false;
            if (seen.Count >= 128) return false;
            if (!seen.Add(reader)) return true;
            return context.Readers.GetValueOrDefault(next, []).All(r => ScalarFlow(r, next, seen));
        }
        bool ReachesConsumer(Node node, Instruction reader)
        {
            if (context.Dominates(node.Instruction, reader)) return true;
            if (reader.OpCode != OpCode.Phi || !context.HomeBlock.TryGetValue(reader, out var home)
                || reader.Operands.Count != home.Predecessors.Count + 1) return false;
            for (var edge = 0; edge < home.Predecessors.Count; edge++)
                if (ReferenceEquals(reader.Operands[edge + 1], node.Result))
                {
                    var end = home.Predecessors[edge].Instructions.LastOrDefault();
                    if (end == null || !ReferenceEquals(node.Instruction, end) && !context.Dominates(node.Instruction, end)) return false;
                }
            return true;
        }
        // A typed raw-register snapshot observes both words, unlike a scalar S-register
        // consumer. Reconstruct its bits at the producer; never reload mutable fields.
        bool RawSnapshot(Node node, Instruction reader) => !node.RawBits && node.Lanes.Length == 2
            && node.Operation != OpCode.Phi
            && (reader is { OpCode: OpCode.Move, MemoryAccessSize: 0, NativeMemoryAccess: null,
                NativeMemoryLane: null, IntegerToFloatBitMoveWidth: 0, FloatingMoveWidth: 0 or 64,
                IntegerMoveWidth: 0 or 64,
                Operands: [LocalVariable { Type.FullName: "System.UInt64" }, var source] }
                && ReferenceEquals(source, node.Result)
                || reader is { OpCode: OpCode.Move, MemoryAccessSize: 8, AggregateStoreSize: 0,
                    Operands: [LocalVariable frame, var spilled] }
                && FrameSlots.OffsetOf(frame) != null && ReferenceEquals(spilled, node.Result)
                && (frame.Type == null || frame.Type.FullName is "System.Int64" or "System.UInt64")
                && !context.Readers.GetValueOrDefault(frame, []).Any(r => r.OpCode == OpCode.Phi)
                && (reader.NativeMemoryAccess is { ByteCount: 8, RegisterWidth: 64, Ordered: false }
                    || reader.NativeMemoryLane is { ByteCount: 8, TransferByteCount: 16 or 32, Ordered: false }));
        bool ManagedSnapshot(Node node, Instruction reader)
        {
            var type = node.Result.Type;
            if (node.RawBits || node.Operation == OpCode.Phi || node.Lanes.Length != 2 || type == null
                || TypeSizes.UnboxedSize(type, method.AppContext.Binary.PointerSizeBytes) != 8
                || Arm64HfaLayout.Get(type) is not { Count: 2 } fields
                || fields[0].Offset != 0 || fields[1].Offset != 4
                || fields.Any(f => f.Type.FullName != "System.Single")) return false;
            bool Same(TypeAnalysisContext? expected) => ConstructorInitializationSummary.SameType(type, expected);
            if (reader is { OpCode: OpCode.Return, Operands: [var returned] })
                return ReferenceEquals(returned, node.Result) && Same(method.ReturnType);
            if (reader is { OpCode: OpCode.Move, MemoryAccessSize: 0, NativeMemoryAccess: null,
                    NativeMemoryLane: null, Operands: [LocalVariable destination, var copied] })
                return ReferenceEquals(copied, node.Result) && Same(destination.Type);
            if (!reader.HasSignatureArguments || reader.Operands[0] is not MethodAnalysisContext callee
                || VectorIdioms.SimdName(reader) != null) return false;
            var first = (reader.OpCode == OpCode.Call ? 2 : 1) + (callee.IsStatic ? 0 : 1);
            if (reader.Operands.Count != first + callee.Parameters.Count) return false;
            var found = false;
            for (var i = 0; i < reader.Operands.Count; i++)
            {
                if (ReferenceEquals(reader.Operands[i], node.Result))
                {
                    if (i < first || !Same(callee.Parameters[i - first].ParameterType)) return false;
                    found = true;
                }
                else if (MatchContext.ReadLocals(new(-1, OpCode.Return, reader.Operands[i])).Contains(node.Result)) return false;
            }
            return found;
        }
        var active = nodes.Values.ToHashSet();
        bool changed;
        do
        {
            changed = false;
            var instructions = active.Select(n => n.Instruction).ToHashSet();
            foreach (var node in active.ToArray())
                if (node.Inputs.SelectMany(a => a).OfType<LocalVariable>().Any(l => owners.TryGetValue(l, out var owner) && !active.Contains(owner))
                    || !node.RawBits && context.Readers.GetValueOrDefault(node.Result, []).Any(reader =>
                        !instructions.Contains(reader) && (!ReachesConsumer(node, reader)
                            || !(stores.TryGetValue(reader, out var store) && ReferenceEquals(store.Value, node))
                                && !(node.Lanes.Length == 1 || ScalarFlow(reader, node.Result, []) || RawSnapshot(node, reader) || ManagedSnapshot(node, reader)))))
                {
                    Trace($"pruned 0x{node.Instruction.Address:X}: {node.Result}; consumers=" + string.Join("; ", context.Readers.GetValueOrDefault(node.Result, []).Select(i => i.ToString())));
                    active.Remove(node); changed = true;
                }
        } while (changed);
        if (active.Count == 0) return false;

        var activeInstructions = active.Select(n => n.Instruction).ToHashSet();
        var demanded = new HashSet<LocalVariable>();
        var pending = new Stack<LocalVariable>();
        var rawSnapshots = active.Where(n => context.Readers.GetValueOrDefault(n.Result, [])
            .Any(r => !activeInstructions.Contains(r) && RawSnapshot(n, r)))
            .ToDictionary(n => n, _ => Fresh(method.AppContext.SystemTypes.SystemUInt64Type));
        var managedSnapshots = active.Where(n => context.Readers.GetValueOrDefault(n.Result, [])
            .Any(r => !activeInstructions.Contains(r) && ManagedSnapshot(n, r)))
            .ToDictionary(n => n, n => Fresh(n.Result.Type!));
        foreach (var node in rawSnapshots.Keys)
            foreach (var lane in node.Lanes) pending.Push(lane);
        foreach (var node in managedSnapshots.Keys)
            foreach (var lane in node.Lanes) pending.Push(lane);
        foreach (var node in active)
            if (!node.RawBits && context.Readers.GetValueOrDefault(node.Result, []).Any(r => !activeInstructions.Contains(r) && !stores.ContainsKey(r)))
                pending.Push(node.Lanes[0]);
        foreach (var (_, (node, _)) in stores)
            if (active.Contains(node)) foreach (var lane in node.Lanes) pending.Push(lane);
        while (pending.TryPop(out var requested))
        {
            if (!demanded.Add(requested) || !owners.TryGetValue(requested, out var node)) continue;
            var lane = Array.IndexOf(node.Lanes, requested);
            if (node.Load is { } load)
            {
                // Never invent the fourth field of a Vector3 or read beyond its layout.
                if (lane >= load.Fields.Length) return false;
            }
            else foreach (var input in node.Inputs[lane].OfType<LocalVariable>())
                if (owners.ContainsKey(input)) pending.Push(input);
        }
        if (!active.Any(n => !n.RawBits || n.Lanes.Any(demanded.Contains))) return false;
        foreach (var node in active)
            if (!node.RawBits)
            foreach (var reader in context.Readers.GetValueOrDefault(node.Result, []))
                if (!activeInstructions.Contains(reader) && !stores.ContainsKey(reader))
                    for (var i = 0; i < reader.Operands.Count; i++)
                        if (ReferenceEquals(reader.Operands[i], node.Result))
                        {
                            var raw = RawSnapshot(node, reader);
                            reader.SetOperand(i, raw ? rawSnapshots[node]
                                : ManagedSnapshot(node, reader) ? managedSnapshots[node] : node.Lanes[0]);
                            if (raw && reader.Operands[0] is LocalVariable frame && FrameSlots.OffsetOf(frame) != null)
                                frame.Type = method.AppContext.SystemTypes.SystemUInt64Type;
                        }
        foreach (var (store, (node, target)) in stores)
        {
            if (!active.Contains(node)) continue;
            var owner = new LocalVariable("packedOwner" + ordinal, new Register(null, "PACKED_OWNER_" + ordinal++),
                target.Element.IsValueType ? new ByRefTypeAnalysisContext(target.Element) : target.Element);
            method.Locals.Add(owner);
            List<Instruction> replacement = [];
            if (!target.Static) replacement.Add(new(-1, OpCode.Move, owner, target.Owner));
            for (var lane = 0; lane < 2; lane++)
            {
                var field = HfaValueRecovery.ReadLeaf(method, owner, target.Element, target.Fields[lane], replacement);
                replacement.Add(new(-1, OpCode.Move, field, node.Lanes[lane]));
            }
            Rewrite(store, replacement);
        }
        foreach (var node in active)
        {
            method.Locals.AddRange(node.Lanes.Where(demanded.Contains));
            if (node.RawBits)
            {
                if (node.Lanes.Any(demanded.Contains)) node.Result.Type ??= method.AppContext.SystemTypes.SystemUInt64Type;
                var after = node.Instruction;
                for (var lane = 0; lane < 2; lane++)
                {
                    if (!demanded.Contains(node.Lanes[lane])) continue;
                    IOperand rawWordSource = node.Result;
                    if (lane == 1)
                    {
                        var high = Fresh(method.AppContext.SystemTypes.SystemUInt64Type); method.Locals.Add(high);
                        Append(new(-1, OpCode.ShiftRightUnsigned, high, rawWordSource, new Immediate(32)) { IntegerShiftWidth = 64 });
                        rawWordSource = high;
                    }
                    var word = Fresh(method.AppContext.SystemTypes.SystemUInt32Type); method.Locals.Add(word);
                    Append(new(-1, OpCode.Convert, word, method.AppContext.SystemTypes.SystemUInt32Type, rawWordSource));
                    Append(new(-1, OpCode.BitCast, node.Lanes[lane], single, word, method.AppContext.SystemTypes.SystemUInt32Type));
                }
                continue;
                void Append(Instruction extra)
                { extra.Address = node.Instruction.Address; context.InsertAfter(after, extra); after = extra; }
            }
            List<Instruction> replacement = [];
            if (!node.Lanes.Any(demanded.Contains)) replacement.Add(new(-1, OpCode.Nop, []));
            else if (node.Load is { } load)
            {
                var owner = new LocalVariable("packedOwner" + ordinal, new Register(null, "PACKED_OWNER_" + ordinal++),
                    load.Element.IsValueType ? new ByRefTypeAnalysisContext(load.Element) : load.Element);
                method.Locals.Add(owner);
                if (!load.Static) replacement.Add(new(-1, OpCode.Move, owner, load.Owner));
                for (var lane = 0; lane < load.Fields.Length; lane++)
                    if (demanded.Contains(node.Lanes[lane]))
                        replacement.Add(new(-1, OpCode.Move, node.Lanes[lane], HfaValueRecovery.ReadLeaf(method, owner, load.Element, load.Fields[lane], replacement)));
            }
            else
                for (var lane = 0; lane < node.Lanes.Length; lane++)
                    if (demanded.Contains(node.Lanes[lane]))
                    {
                        var result = node.AbsoluteDifference ? Fresh() : node.Lanes[lane];
                        if (node.AbsoluteDifference) method.Locals.Add(result);
                        replacement.Add(new(-1, node.Operation, new List<IOperand> { result }.Concat(node.Inputs[lane]).ToList())
                            { FloatingArithmeticWidth = node.Operation is OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.Divide or OpCode.Negate ? 32 : 0 });
                        if (node.AbsoluteDifference)
                        {
                            // FABD is a rounded single subtraction followed by sign-bit
                            // clearing, including negative zero and NaN payloads. A numeric
                            // conversion or a sign comparison would not preserve those bits.
                            var bits = Fresh(method.AppContext.SystemTypes.SystemUInt32Type);
                            var absolute = Fresh(method.AppContext.SystemTypes.SystemUInt32Type);
                            method.Locals.AddRange([bits, absolute]);
                            replacement.Add(new(-1, OpCode.BitCast, bits, bits.Type!, result, single));
                            replacement.Add(new(-1, OpCode.And, absolute, bits, new Immediate(0x7FFFFFFF)) { IntegerArithmeticWidth = 32 });
                            replacement.Add(new(-1, OpCode.BitCast, node.Lanes[lane], single, absolute, absolute.Type!));
                        }
                    }
            if (managedSnapshots.TryGetValue(node, out var managed))
            {
                method.Locals.Add(managed);
                var layout = Arm64HfaLayout.Get(managed.Type!)!;
                for (var lane = 0; lane < 2; lane++)
                {
                    var field = HfaValueRecovery.ReadLeaf(method, managed, managed.Type!, layout[lane], replacement);
                    replacement.Add(new(-1, OpCode.Move, field, node.Lanes[lane]));
                }
            }
            if (rawSnapshots.TryGetValue(node, out var raw))
            {
                var u32 = method.AppContext.SystemTypes.SystemUInt32Type;
                var u64 = method.AppContext.SystemTypes.SystemUInt64Type;
                var low = Fresh(u32); var high = Fresh(u32);
                var wideLow = Fresh(u64); var wideHigh = Fresh(u64); var shifted = Fresh(u64);
                method.Locals.AddRange([raw, low, high, wideLow, wideHigh, shifted]);
                replacement.Add(new(-1, OpCode.BitCast, low, u32, node.Lanes[0], single));
                replacement.Add(new(-1, OpCode.BitCast, high, u32, node.Lanes[1], single));
                replacement.Add(new(-1, OpCode.Convert, wideLow, u64, low, u32));
                replacement.Add(new(-1, OpCode.Convert, wideHigh, u64, high, u32));
                replacement.Add(new(-1, OpCode.ShiftLeft, shifted, wideHigh, new Immediate(32)) { IntegerArithmeticWidth = 64 });
                replacement.Add(new(-1, OpCode.Or, raw, wideLow, shifted) { IntegerArithmeticWidth = 64 });
            }
            Rewrite(node.Instruction, replacement);
        }
        // IntegerAt proved constant GP DUP/INS inputs without mutating their
        // producers while the graph was speculative. Commit those pure word
        // selections now as well; failed regions leave their instructions intact.
        foreach (var instruction in cfg.Instructions)
            if (instruction.OpCode == OpCode.ExtractIntegerWord) ConstantFolder.FoldIntegerWord(instruction);
        return true;

        void Rewrite(Instruction anchor, List<Instruction> replacement)
        {
            var first = replacement[0];
            anchor.OpCode = first.OpCode; anchor.SetOperands(first.Operands.ToList());
            anchor.MemoryAccessSize = 0; anchor.NativeMemoryAccess = null; anchor.NativeMemoryLane = null; anchor.NativeSimdOperation = null;
            anchor.FloatingArithmeticWidth = first.FloatingArithmeticWidth;
            anchor.FloatingMoveWidth = 0;
            var after = anchor;
            foreach (var extra in replacement.Skip(1))
            { extra.Address = anchor.Address; context.InsertAfter(after, extra); after = extra; }
        }
    }

    // A private, uniquely named word with only explicit full-width reloads can
    // participate in the SSA region. Any address use or overlapping frame view
    // makes this proof unavailable, so the complete memory write is retained.
    private static HashSet<LocalVariable> ClosedFrameCells(MethodAnalysisContext method, MatchContext context)
    {
        var instructions = method.ControlFlowGraph!.Instructions.ToArray();
        if (instructions.Any(i => i.NativeStackArguments.Count != 0)) return [];
        var frames = method.Locals.Where(l => FrameSlots.OffsetOf(l) != null).ToHashSet();
        foreach (var instruction in instructions)
        foreach (var operand in instruction.Operands)
        {
            if (operand is LocalVariable local)
            {
                if (FrameSlots.OffsetOf(local) != null) frames.Add(local);
            }
            else if (operand is StackOffset
                || MatchContext.ReadLocals(new(-1, OpCode.Return, operand)).Any(l => FrameSlots.OffsetOf(l) != null))
                return [];
        }
        bool Word(Instruction instruction) => instruction is { OpCode: OpCode.Move, MemoryAccessSize: 8, AggregateStoreSize: 0 }
            && (instruction.NativeMemoryAccess is { ByteCount: 8, RegisterWidth: 64, Ordered: false }
                || instruction.NativeMemoryLane is { ByteCount: 8, TransferByteCount: 16 or 32, Ordered: false } lane
                    && lane.Offset >= 0 && lane.Offset % 8 == 0 && lane.Offset + 8 <= lane.TransferByteCount
                    && instruction.NativeMemoryAccess is null or { ByteCount: 8, RegisterWidth: 64, Ordered: false });
        var ranges = new List<(LocalVariable Local, long Start, long End)>();
        foreach (var frame in frames)
        {
            var size = frame.Type == null ? 8 : TypeSizes.SizeAndAlignment(frame.Type, method.AppContext.Binary.PointerSizeBytes)?.Size;
            if (size == null) return [];
            var definition = context.Definition(frame);
            var width = Math.Max(size.Value, Math.Max(definition?.MemoryAccessSize ?? 0, definition?.AggregateStoreSize ?? 0));
            var start = FrameSlots.OffsetOf(frame)!.Value;
            if (start > long.MaxValue - width) return [];
            ranges.Add((frame, start, start + width));
        }
        // Sorted interval neighbours/prefix maximum avoid a quadratic alias scan
        // in methods with large frames and many SSA versions.
        ranges.Sort((a, b) => a.Start.CompareTo(b.Start));
        var isolated = new HashSet<LocalVariable>();
        var priorEnd = long.MinValue;
        for (var i = 0; i < ranges.Count; i++)
        {
            var range = ranges[i];
            if (priorEnd <= range.Start && (i + 1 == ranges.Count || range.End <= ranges[i + 1].Start)) isolated.Add(range.Local);
            priorEnd = Math.Max(priorEnd, range.End);
        }
        return ranges.Where(range => isolated.Contains(range.Local) && range.End - range.Start == 8
            && (range.Local.Type == null || range.Local.Type.FullName is "System.Int64" or "System.UInt64")
            && !context.MultiplyDefined.Contains(range.Local)
            && context.Definition(range.Local) is { } store && Word(store)
            && store.Operands is [LocalVariable, LocalVariable]
            && context.Readers.GetValueOrDefault(range.Local, []).All(reader => Word(reader)
                && reader.Operands is [LocalVariable result, LocalVariable input] && ReferenceEquals(input, range.Local)
                && FrameSlots.OffsetOf(result) == null && context.Dominates(store, reader)))
            .Select(range => range.Local).ToHashSet();
    }

    private static bool ScalarConsumer(Instruction instruction, LocalVariable source, MethodAnalysisContext method)
    {
        // Every occurrence must be a scalar value operand, never a nested address/base or the callee.
        var reads = MatchContext.ReadLocals(instruction).Count(l => ReferenceEquals(l, source));
        if (reads != instruction.Operands.Count(o => ReferenceEquals(o, source))) return false;
        return instruction switch
        {
            { OpCode: OpCode.Return } => method.ReturnType.FullName == "System.Single",
            { OpCode: OpCode.FloatMinMax, Operands: [_, TypeAnalysisContext {FullName:"System.Single"}, _, _, _] } => true,
            { OpCode: OpCode.FloatToInteger or OpCode.RoundFloat, Operands: [_, _, var input, TypeAnalysisContext { FullName: "System.Single" }, ..] }
                => ReferenceEquals(input, source),
            { OpCode: OpCode.BitCast, Operands: [_, _, var input, TypeAnalysisContext { FullName: "System.Single" }] }
                => ReferenceEquals(input, source),
            { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual or OpCode.CheckLess or OpCode.CheckGreater
                or OpCode.CheckLessOrEqual or OpCode.CheckGreaterOrEqual, IntegerComparisonWidth: 0,
                Operands: [_, var left, var right] } => FloatOperand(left) && FloatOperand(right),
            { FloatingArithmeticWidth: 32, OpCode: OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.Divide or OpCode.Negate } => true,
            { OpCode: OpCode.Move, Operands: [FieldReference { Field.FieldType.FullName: "System.Single" }, _], MemoryAccessSize: 0 or 4 } => true,
            { OpCode: OpCode.PackFloatAggregate, Operands: [_, TypeAnalysisContext type, ..] } =>
                Arm64HfaLayout.Get(type) is { } leaves && leaves.All(l => l.Type.FullName == "System.Single"),
            _ => false,
        };
        static bool FloatOperand(IOperand operand) => operand is FloatLiteral or LocalVariable { Type.FullName: "System.Single" };
    }
}
