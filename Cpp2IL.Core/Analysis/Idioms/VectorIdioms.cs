using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.Model;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis.Idioms;

/// <summary>
/// What the Advanced SIMD anchors the lifter leaves (<c>Cpp2ILHelpers.Simd*</c>) stand for in managed code, read off
/// the managed types of their operands: arithmetic on UnityEngine vector structs, a dot product / magnitude /
/// distance, a component swap, or the optimizer's pairing of two adjacent scalar fields into one vector operation.
/// </summary>
public static class VectorIdioms
{
    public const string HelpersType = IlGenerator.HelpersFullName;
    public static readonly string[] FloatVectors = ["UnityEngine.Vector2", "UnityEngine.Vector3", "UnityEngine.Vector4"];
    public static readonly string[] IntVectors = ["UnityEngine.Vector2Int", "UnityEngine.Vector3Int"];
    public static readonly string[] AllVectors = [.. FloatVectors, .. IntVectors];

    public static readonly IReadOnlyList<Idiom> All =
    [
        new BinaryVectorOp(),
        new PairwiseDot(),
        new DistanceOrMagnitude(),
        new LaneSwap(),
        new PackedLanePhiStore(),
        new ScalarStructFieldStore(),
        new LaneExpansion(),
        new HfaArgument(),
    ];

    internal static bool IsSimd(Instruction instruction, params string[] names) =>
        instruction.OpCode == OpCode.Call && instruction.Operands.Count > 0
        && instruction.Operands[0] is MethodAnalysisContext { DeclaringType.FullName: HelpersType } callee && names.Contains(callee.Name);

    internal static string? SimdName(Instruction instruction) =>
        instruction.OpCode == OpCode.Call && instruction.Operands[0] is MethodAnalysisContext { DeclaringType.FullName: HelpersType } callee ? callee.Name : null;

    internal static bool IsFourByteScalar(TypeAnalysisContext? type) => type?.FullName is "System.Int32" or "System.UInt32" or "System.Single";

    /// <summary>a scalar an anchor splats into every lane: dup v, w / movi v, #k</summary>
    internal static IOperand? SplatScalar(IOperand operand, MatchContext context) =>
        context.Definition(operand) is { NativeSimdOperation: null } definition && IsSimd(definition, "SimdDUP1", "SimdMOVI1") ? definition.Operands[2] : null;

    internal static FieldAnalysisContext? FieldAt(TypeAnalysisContext declaring, int offset) =>
        declaring.Fields.FirstOrDefault(f => !f.IsStatic && f.Offset == offset);

    /// <summary>tmp = new T(args) in place: the Newobj at the anchor and the constructor call right after it</summary>
    internal static bool EmitStructConstruction(Instruction anchor, LocalVariable result, TypeAnalysisContext type, MatchContext context, params IOperand[] arguments)
    {
        var constructor = type.Methods.FirstOrDefault(m => m.Name == ".ctor" && m.Parameters.Count == arguments.Length);
        if (constructor == null)
            return false;
        result.Type = type;
        anchor.OpCode = OpCode.Newobj;
        anchor.SetOperands(result, type);
        context.Rewrote(anchor);
        var call = new Instruction(-1, OpCode.CallVoid, [constructor, result, .. arguments]);
        context.InsertAfter(anchor, call);
        return true;
    }
}

/// <summary>v1 ± v2 / componentwise product on a vector struct: the operator (or Scale) of that struct.</summary>
internal sealed class BinaryVectorOp : Idiom
{
    private static readonly string[] Anchors_ = ["SimdFSUB2", "SimdFADD2", "SimdFMUL2", "SimdADD2", "SimdSUB2", "SimdFSUB4", "SimdFADD4", "SimdFMUL4", "SimdADD4", "SimdSUB4"];
    public override string Name => "vector-binary-op";
    public override bool Anchors(Instruction instruction) => VectorIdioms.IsSimd(instruction, Anchors_);
    public override InstructionPattern Pattern { get; } = InstructionPattern.Call("*", Op.Capture("dst", Op.Local), Op.Capture("a", Op.Any), Op.Capture("b", Op.Any));

    public override bool Rewrite(Instruction anchor, MatchContext context)
    {
        // A by-element native source is a scalar broadcast, not a second whole vector.
        if (anchor.NativeSimdOperation is { FirstLane: not null } or { SecondLane: not null }) return false;
        var a = context.Captures["a"];
        var b = context.Captures["b"];
        var dst = (LocalVariable)context.Captures["dst"];
        var typeA = context.TypeOf(a);
        var typeB = context.TypeOf(b);
        var vector = VectorIdioms.AllVectors.Contains(typeA?.FullName) ? typeA : VectorIdioms.AllVectors.Contains(typeB?.FullName) ? typeB : null;
        if (vector == null)
            return false;
        // the operation must cover the whole struct: a .2S op on a Vector4 touches only its x/y (the lane expansion's case)
        var lanes = VectorIdioms.SimdName(anchor)!.EndsWith("4") ? 4 : 2;
        var components = vector.FullName.EndsWith("4") ? 4 : vector.FullName.Contains("Vector3") ? 3 : 2;
        if (lanes == 2 ? components != 2 : components < 3)
            return false;
        // the other side is the same struct, an untyped anchor result, or a splatted scalar
        if (!Agrees(typeA, vector) || !Agrees(typeB, vector))
            return false;

        var name = VectorIdioms.SimdName(anchor)!;
        var isSubtract = name.StartsWith("SimdFSUB") || name.StartsWith("SimdSUB");
        var isMultiply = name.StartsWith("SimdFMUL");
        var operatorName = isSubtract ? "op_Subtraction" : isMultiply ? "op_Multiply" : "op_Addition";
        var method = context.FindMethod(vector.FullName, operatorName, vector.FullName, vector.FullName)
                     ?? (isMultiply ? context.FindMethod(vector.FullName, "Scale", vector.FullName, vector.FullName) : null);
        if (method == null)
            return false;

        if (!Materialize(ref a, vector, anchor, context) || !Materialize(ref b, vector, anchor, context))
            return false;

        dst.Type = vector;
        MatchContext.Retype(a, vector);
        MatchContext.Retype(b, vector);
        anchor.SetOperands(method, dst, a, b);
        context.Rewrote(anchor);
        return true;
    }

    private static bool Agrees(TypeAnalysisContext? type, TypeAnalysisContext vector) =>
        type == null || type.FullName == vector.FullName || type.FullName == "System.Object";

    // a splatted scalar becomes new T(k, k[, k]); anything else must already be the struct
    private static bool Materialize(ref IOperand operand, TypeAnalysisContext vector, Instruction anchor, MatchContext context)
    {
        if (context.Definition(operand)?.NativeSimdOperation is { FirstLane: not null } or { SecondLane: not null }) return false;
        if (context.TypeOf(operand)?.FullName == vector.FullName)
            return true;
        if (VectorIdioms.SplatScalar(operand, context) is not { } scalar)
            return context.TypeOf(operand)?.FullName != "System.Object" || operand is not LocalVariable local || VectorIdioms.SimdName(context.Definition(local) ?? anchor) == null;

        var lanes = vector.FullName.Contains('4') ? 4 : vector.FullName.Contains('3') ? 3 : 2;
        var splat = context.NewLocal("splat", vector);
        var allocation = new Instruction(-1, OpCode.Newobj, splat, vector);
        context.InsertBefore(anchor, allocation);
        var constructor = vector.Methods.FirstOrDefault(m => m.Name == ".ctor" && m.Parameters.Count == lanes);
        if (constructor == null)
            return false;
        context.InsertBefore(anchor, new Instruction(-1, OpCode.CallVoid, [constructor, splat, .. Enumerable.Repeat(scalar, lanes)]));
        operand = splat;
        return true;
    }
}

/// <summary>faddp s, (a * b).2s: the dot product of two Vector2 (a == b: its squared magnitude).</summary>
internal sealed class PairwiseDot : Idiom
{
    public override string Name => "vector-dot";
    public override bool Anchors(Instruction instruction) => VectorIdioms.IsSimd(instruction, "SimdFADDP1");
    // (the product may already have become Vector2.op_Multiply through the binary-op idiom)
    public override InstructionPattern Pattern { get; } = InstructionPattern.Call("SimdFADDP1", Op.Capture("dst", Op.Local),
        Op.Or(Op.DefinedBy(InstructionPattern.Call("SimdFMUL2", Op.Any, Op.Capture("a", Op.Typed("UnityEngine.Vector2")), Op.Capture("b", Op.Typed("UnityEngine.Vector2")))),
              Op.DefinedBy(InstructionPattern.Call("Vector2::op_Multiply", Op.Any, Op.Capture("a", Op.Typed("UnityEngine.Vector2")), Op.Capture("b", Op.Typed("UnityEngine.Vector2"))))));

    public override bool Rewrite(Instruction anchor, MatchContext context)
    {
        if (context.Definition(anchor.Operands[2])?.NativeSimdOperation is { FirstLane: not null } or { SecondLane: not null }) return false;
        var dot = context.FindMethod("UnityEngine.Vector2", "Dot", "UnityEngine.Vector2", "UnityEngine.Vector2");
        if (dot == null)
            return false;
        var dst = (LocalVariable)context.Captures["dst"];
        var product = anchor.Operands[2];
        dst.Type = context.Method.AppContext.SystemTypes.SystemSingleType;
        anchor.SetOperands(dot, dst, context.Captures["a"], context.Captures["b"]);
        context.Rewrote(anchor);
        context.DropIfUnused(product);
        return true;
    }
}

/// <summary>sqrt(Dot(v, v)): v.magnitude, and when v = p - q, Vector2.Distance(p, q).</summary>
internal sealed class DistanceOrMagnitude : Idiom
{
    private static void RemoveReads(Instruction consumer, IOperand operand, MatchContext context)
    {
        if (operand is LocalVariable local && context.Readers.TryGetValue(local, out var list))
            list.RemoveAll(i => ReferenceEquals(i, consumer));
    }

    public override string Name => "vector-magnitude";
    public override bool Anchors(Instruction instruction) =>
        instruction.OpCode == OpCode.Call && instruction.Operands[0] is MethodAnalysisContext { Name: "Sqrt", DeclaringType.FullName: "System.Math" or "System.MathF" or "UnityEngine.Mathf" };
    public override InstructionPattern Pattern { get; } = InstructionPattern.Call("Sqrt", Op.Capture("dst", Op.Local),
        Op.DefinedBy(InstructionPattern.Call("Vector2::Dot", Op.Any, Op.Capture("v", Op.Any), Op.Same("v"))));

    public override bool Rewrite(Instruction anchor, MatchContext context)
    {
        var dst = (LocalVariable)context.Captures["dst"];
        var v = context.Captures["v"];
        var single = context.Method.AppContext.SystemTypes.SystemSingleType;

        var dotResult = anchor.Operands[2];
        if (context.Definition(v) is { OpCode: OpCode.Call, Operands: [MethodAnalysisContext { Name: "op_Subtraction", DeclaringType.FullName: "UnityEngine.Vector2" }, _, var p, var q] }
            && context.FindMethod("UnityEngine.Vector2", "Distance", "UnityEngine.Vector2", "UnityEngine.Vector2") is { } distance)
        {
            dst.Type = single;
            anchor.SetOperands(distance, dst, p, q);
            context.Rewrote(anchor);
            context.DropIfUnused(dotResult);
            return true;
        }

        if (context.Root(v) is LocalVariable local && context.FindMethod("UnityEngine.Vector2", "get_magnitude") is { } magnitude)
        {
            dst.Type = single;
            anchor.SetOperands(magnitude, dst, new AddressOf(local));
            context.Rewrote(anchor);
            context.DropIfUnused(dotResult);
            return true;
        }

        return false;
    }
}

internal static class IdiomRewriteHelpers
{
}

/// <summary>rev64 v.2s: the x/y components swapped, new Vector2(v.y, v.x) (Vector3 keeps its z).</summary>
internal sealed class LaneSwap : Idiom
{
    public override string Name => "vector-lane-swap";
    public override bool Anchors(Instruction instruction) => VectorIdioms.IsSimd(instruction, "SimdREV641");
    public override InstructionPattern Pattern { get; } = InstructionPattern.Call("SimdREV641", Op.Capture("dst", Op.Local), Op.Capture("v", Op.Typed("UnityEngine.Vector2", "UnityEngine.Vector3")));

    public override bool Rewrite(Instruction anchor, MatchContext context)
    {
        var dst = (LocalVariable)context.Captures["dst"];
        var v = context.Captures["v"];
        var vector = context.TypeOf(v)!;
        var x = context.FindField(vector, "x");
        var y = context.FindField(vector, "y");
        var z = context.FindField(vector, "z");
        if (x == null || y == null)
            return false;

        var source = context.Root(v) as LocalVariable;
        if (source == null)
        {
            source = context.NewLocal("swapped", vector);
            context.InsertBefore(anchor, new Instruction(-1, OpCode.Move, source, v));
        }

        var arguments = new List<IOperand> { new FieldReference(y, source, y.Offset), new FieldReference(x, source, x.Offset) };
        if (vector.FullName == "UnityEngine.Vector3")
        {
            if (z == null)
                return false;
            arguments.Add(new FieldReference(z, source, z.Offset));
        }
        return VectorIdioms.EmitStructConstruction(anchor, dst, vector, context, arguments.ToArray());
    }
}

/// <summary>
/// The optimizer pairs two adjacent 4-byte fields (advanced += n; consumed += n) into one 2-lane operation: a D-register
/// load of the first field, the op against a splatted scalar or another pair, and a store back to the first field.
/// Split back into the two scalar field updates.
/// </summary>
internal sealed class AdjacentFieldLanes : Idiom
{
    private static readonly string[] Anchors_ = ["SimdADD2", "SimdSUB2", "SimdMUL2", "SimdFADD2", "SimdFSUB2", "SimdFMUL2"];
    public override string Name => "adjacent-field-lanes";
    public override bool Anchors(Instruction instruction) => VectorIdioms.IsSimd(instruction, Anchors_);
    public override InstructionPattern Pattern { get; } = InstructionPattern.Call("*", Op.Capture("dst", Op.Local), Op.Capture("a", Op.Local), Op.Capture("b", Op.Any));

    public override bool Rewrite(Instruction anchor, MatchContext context)
    {
        var dst = (LocalVariable)context.Captures["dst"];
        var a = (LocalVariable)context.Captures["a"];
        var b = context.Captures["b"];

        if (context.Definition(a) is not { OpCode: OpCode.Move, Operands: [LocalVariable loaded, FieldReference first] } || !(loaded.Register.Name ?? "").StartsWith("V")
            || !VectorIdioms.IsFourByteScalar(first.Field.FieldType) || first.Field.DeclaringType == null)
        {
            Logging.Logger.VerboseNewline($"adjacent lanes: first lane not a V-register field load: {a} := {context.Definition(a)}", "Idiom");
            return false;
        }
        var second = VectorIdioms.FieldAt(first.Field.DeclaringType, first.Field.Offset + 4);
        if (second == null || !VectorIdioms.IsFourByteScalar(second.FieldType))
        {
            Logging.Logger.VerboseNewline($"adjacent lanes: no 4-byte field after {first.Field.Name}@{first.Field.Offset:X} in {first.Field.DeclaringType.Name} (fields {string.Join(",", first.Field.DeclaringType.Fields.Where(f => !f.IsStatic).Select(f => f.Name + "@" + f.Offset.ToString("X")))})", "Idiom");
            return false;
        }

        // the other lane pair: a splatted scalar, or the two fields after another pair load
        IOperand otherFirst, otherSecond;
        if (VectorIdioms.SplatScalar(b, context) is { } scalar)
            otherFirst = otherSecond = scalar;
        else if (context.Definition(b) is { OpCode: OpCode.Move, Operands: [LocalVariable otherLoaded, FieldReference pairFirst] } && otherLoaded.Register.Name.StartsWith("V")
                 && VectorIdioms.IsFourByteScalar(pairFirst.Field.FieldType) && pairFirst.Field.DeclaringType != null
                 && VectorIdioms.FieldAt(pairFirst.Field.DeclaringType, pairFirst.Field.Offset + 4) is { } pairSecond && VectorIdioms.IsFourByteScalar(pairSecond.FieldType))
        {
            otherFirst = pairFirst;
            otherSecond = new FieldReference(pairSecond, pairFirst.Local, pairSecond.Offset);
        }
        else
        {
            Logging.Logger.VerboseNewline($"adjacent lanes: other side {b} := {context.Definition(b)} is neither a splat nor a pair", "Idiom");
            return false;
        }

        // the result goes back to a field pair, and nowhere else
        if (context.ReaderCount(dst) != 1 || context.Readers[dst][0] is not { OpCode: OpCode.Move, Operands: [FieldReference storeFirst, LocalVariable stored] } store
            || !ReferenceEquals(stored, dst) || !VectorIdioms.IsFourByteScalar(storeFirst.Field.FieldType) || storeFirst.Field.DeclaringType == null)
        {
            Logging.Logger.VerboseNewline($"adjacent lanes: result {dst} readers {context.ReaderCount(dst)}: {string.Join(" | ", context.Readers.GetValueOrDefault(dst) ?? [])}", "Idiom");
            return false;
        }
        var storeSecond = VectorIdioms.FieldAt(storeFirst.Field.DeclaringType, storeFirst.Field.Offset + 4);
        if (storeSecond == null || !VectorIdioms.IsFourByteScalar(storeSecond.FieldType))
            return false;

        var name = VectorIdioms.SimdName(anchor)!;
        var opCode = name.Contains("SUB") ? OpCode.Subtract : name.Contains("MUL") ? OpCode.Multiply : OpCode.Add;

        // lane 0 in place, lane 1 beside it
        loaded.Type = first.Field.FieldType;
        dst.Type = first.Field.FieldType;
        anchor.OpCode = opCode;
        anchor.SetOperands(dst, a, otherFirst);
        context.Rewrote(anchor);

        var secondValue = context.NewLocal("lane", second.FieldType);
        var secondResult = context.NewLocal("lane", second.FieldType);
        context.InsertBefore(anchor, new Instruction(-1, OpCode.Move, secondValue, new FieldReference(second, first.Local, second.Offset)));
        context.InsertAfter(anchor, new Instruction(-1, opCode, secondResult, secondValue, otherSecond));
        context.InsertAfter(store, new Instruction(-1, OpCode.Move, new FieldReference(storeSecond, storeFirst.Local, storeSecond.Offset), secondResult));
        return true;
    }
}

/// <summary>
/// The optimizer's two-lane (D register) view of adjacent 4-byte fields: a load spans a field and the one after it (or
/// the two components of an 8-byte struct field), the lanes go through DUP/MOVI splats, elementwise ADD/SUB/MUL and
/// REV64 swaps, and a store writes both lanes back to a field pair. Anchored on that store, every lane is traced back
/// to the scalar it holds and the two field writes are emitted in its place: <c>a = x.b; b = x.a</c>, <c>p += n; q += n</c>.
/// </summary>
internal sealed class LaneExpansion : Idiom
{
    public override string Name => "lane-expansion";
    public override bool Anchors(Instruction instruction) =>
        instruction is { OpCode: OpCode.Move, Operands: [FieldReference, LocalVariable] };
    public override InstructionPattern Pattern { get; } = InstructionPattern.Of(OpCode.Move, Op.Capture("target", Op.Field), Op.Capture("value", Op.Local));

    public override bool Rewrite(Instruction anchor, MatchContext context)
    {
        var target = (FieldReference)context.Captures["target"];
        var value = (LocalVariable)context.Captures["value"];

        // only a value that went through a SIMD anchor is a lane pair
        if (context.Definition(value) is not { } producer || VectorIdioms.SimdName(producer) == null)
            return false;
        // Native alias bookkeeping can leave unused full-width copies. They do not constitute
        // a second semantic consumer, but an escaped, partial or live copy still blocks this idiom.
        var readers = context.DistinctReaders(value);
        var unusedCopies = readers.Where(r => r is { OpCode: OpCode.Move, MemoryAccessSize: 0, NativeMemoryAccess: null, NativeMemoryLane: null,
                IntegerMoveWidth: 0 or 64, FloatingMoveWidth: 0 or 64, IntegerToFloatBitMoveWidth: 0,
                Operands: [LocalVariable copy, LocalVariable source] }
            && ReferenceEquals(source, value) && !context.Method.ParameterLocals.Contains(copy)
            && FrameSlots.OffsetOf(copy) == null && ArrayElementAddressRecovery.Stable(copy, context)
            && context.DistinctReaders(copy).Count == 0).ToArray();
        if (readers.Count != unusedCopies.Length + 1)
            return false;

        var targetSetup = new List<Instruction>();
        if (TargetLanes(target, context, targetSetup) is not var (target0, target1))
        {
            Logging.Logger.VerboseNewline($"lane expansion: store target {target} ({target.Field.FieldType.FullName} @{target.Field.Offset:X} static={target.Field.IsStatic}) has no lane pair; siblings {string.Join(",", target.Field.DeclaringType?.Fields.Where(f => f.IsStatic == target.Field.IsStatic).Select(f => f.Name + ":" + f.FieldType.Name + "@" + f.Offset.ToString("X")) ?? [])}", "Idiom");
            return false;
        }

        var inserted = new List<(Instruction At, Instruction Value)>();
        var captured = new Dictionary<Instruction, (IOperand, IOperand)>();
        var floating = context.TypeOf(target0)?.FullName == "System.Single";
        if (!InDomain(target0, context, floating) || !InDomain(target1, context, floating)
            || Lanes(value, context, inserted, captured, anchor, 0, floating) is not var (lane0, lane1))
        {
            Logging.Logger.VerboseNewline($"lane expansion: value {value} := {producer} has no lane pair", "Idiom");
            return false;
        }

        foreach (var (at, instruction) in inserted)
            context.InsertBefore(at, instruction);
        foreach (var instruction in targetSetup)
            context.InsertBefore(anchor, instruction);
        anchor.SetOperands(target0, lane0);
        anchor.MemoryAccessSize = 4;
        anchor.NativeMemoryAccess = null;
        anchor.NativeMemoryLane = null;
        context.Rewrote(anchor);
        context.InsertAfter(anchor, new Instruction(-1, OpCode.Move, target1, lane1) { Address = anchor.Address, MemoryAccessSize = 4 });
        foreach (var copy in unusedCopies)
        { copy.OpCode = OpCode.Nop; copy.SetOperands(); context.Rewrote(copy); }
        context.DropIfUnused(value);
        return true;
    }

    // the two 4-byte destinations a store of the pair writes
    private static (IOperand, IOperand)? TargetLanes(FieldReference target, MatchContext context, List<Instruction> setup)
    {
        if (VectorIdioms.IsFourByteScalar(target.Field.FieldType) || target.Field.FieldType.IsEnumType)
        {
            var next = NextField(target.Field);
            return next == null ? null : (target, new FieldReference(next, target.Local, next.Offset));
        }
        return StructLanes(target, context, setup);
    }

    private static FieldAnalysisContext? NextField(FieldAnalysisContext field) =>
        field.DeclaringType?.Fields.FirstOrDefault(f => f.IsStatic == field.IsStatic && f.Offset == field.Offset + 4 && (VectorIdioms.IsFourByteScalar(f.FieldType) || f.FieldType.IsEnumType));

    // an 8-byte struct field (Vector2, Vector2Int) is its two components, addressed through a by-ref holder
    private static (IOperand, IOperand)? StructLanes(FieldReference field, MatchContext context, List<Instruction> setup)
    {
        if (field.Field.FieldType is not { IsValueType: true, IsEnumType: false } structType)
            return null;
        var index = MetadataQueryIndex.GetOrCreate(context.Method.AppContext);
        var first = index.FindFieldAtOffset(structType, 0, false);
        var second = index.FindFieldAtOffset(structType, 4, false);
        if (first == null || second == null || !VectorIdioms.IsFourByteScalar(first.FieldType) || !VectorIdioms.IsFourByteScalar(second.FieldType))
            return null;

        var holder = new LocalVariable("nested", new Register(null, "NESTED")) { Type = new ByRefTypeAnalysisContext(structType) };
        setup.Add(new Instruction(-1, OpCode.Move, holder, new AddressOf(new FieldReference(field.Field, field.Local, field.Offset))));
        return (new FieldReference(first, holder, first.Offset), new FieldReference(second, holder, second.Offset));
    }

    // what each lane of a D-register value holds, as scalar operands (new scalar instructions collected into inserted)
    private static bool InDomain(IOperand operand, MatchContext context, bool floating)
    {
        if (operand is Immediate) return !floating;
        if (operand is FloatLiteral) return floating;
        var type = context.TypeOf(operand);
        if (type?.IsEnumType == true) type = type.EnumUnderlyingType;
        return floating ? type?.FullName == "System.Single" : type?.FullName is "System.Int32" or "System.UInt32";
    }

    private static bool Reaches(LocalVariable local, Instruction at, MatchContext context) =>
        ArrayElementAddressRecovery.Stable(local, context)
        && (context.Definitions.TryGetValue(local, out var definition)
            ? context.Dominates(definition, at) : context.Method.ParameterLocals.Contains(local));

    private static (IOperand, IOperand)? CaptureFields(FieldReference field, Instruction at, MatchContext context,
        List<(Instruction At, Instruction Value)> inserted, bool floating)
    {
        // The owner is evaluated at exactly the original read, not rematerialized at the store.
        // Its fields may be address-taken or mutated later; that does not invalidate this snapshot.
        var setup = new List<Instruction>();
        if (FieldLanes(field, context, setup) is not var (first, second)
            || !InDomain(first, context, floating) || !InDomain(second, context, floating)) return null;
        foreach (var instruction in setup) inserted.Add((at, instruction));
        var low = context.NewLocal("laneSnapshot", context.TypeOf(first));
        var high = context.NewLocal("laneSnapshot", context.TypeOf(second));
        inserted.Add((at, new Instruction(-1, OpCode.Move, low, first) { Address = at.Address, MemoryAccessSize = 4 }));
        inserted.Add((at, new Instruction(-1, OpCode.Move, high, second) { Address = at.Address, MemoryAccessSize = 4 }));
        return (low, high);
    }

    // Plan all changes before touching the graph. Loads remain at their native capture point;
    // arithmetic remains at its producer, even when the final store is in another block.
    private static (IOperand, IOperand)? Lanes(IOperand operand, MatchContext context,
        List<(Instruction At, Instruction Value)> inserted, Dictionary<Instruction, (IOperand, IOperand)> captured,
        Instruction at, int depth, bool floating)
    {
        if (depth > 8)
            return null;

        // a field load forwarded straight into the anchor
        if (operand is FieldReference direct)
            return CaptureFields(direct, at, context, inserted, floating);

        if (operand is LocalVariable local && !Reaches(local, at, context)) return null;

        // Follow copies at their own program points below. MatchContext.Definition intentionally
        // chases through copies, which can select a later write to a non-SSA source register.
        var definition = operand is LocalVariable sourceLocal && context.Definitions.TryGetValue(sourceLocal, out var sourceDefinition)
            ? sourceDefinition : null;
        // Scalar writes do not preserve both lanes. In particular FMOV S,W/S clears the high
        // word; neither ordinary copy chasing nor scalar fallback may duplicate the low word.
        if (definition is { OpCode: OpCode.Move } && (definition.IntegerToFloatBitMoveWidth != 0
            || definition.FloatingMoveWidth == 32 || definition.IntegerMoveWidth == 32)) return null;
        if (definition != null && captured.TryGetValue(definition, out var cached)) return cached;
        // DUP from Wn repeats the already captured scalar bits. A vector-element broadcast must
        // retain its selected lane, and integer bits must never become a numeric float conversion.
        if (definition?.NativeSimdOperation is { FirstLane: not null } or { SecondLane: not null }
            && !(definition.NativeSimdOperation is { LaneCount: 2, ElementBitWidth: 32, FirstLane: 0, SecondLane: null, FirstSourceIsScalar: true }
                 && VectorIdioms.SimdName(definition) == "SimdDUP1" && !floating
                 && (definition.Operands[2] is Immediate || context.TypeOf(definition.Operands[2])?.FullName is "System.Int32" or "System.UInt32")))
            return null;
        if (definition == null)
        {
            Logging.Logger.VerboseNewline($"lane expansion: {operand} has no definition", "Idiom");
            return null;
        }

        switch (VectorIdioms.SimdName(definition))
        {
            case "SimdDUP1" or "SimdMOVI1":
                if (!InDomain(definition.Operands[2], context, floating)
                    || definition.Operands[2] is LocalVariable scalar && !Reaches(scalar, definition, context)) return null;
                var scalarValue = definition.Operands[2];
                if (scalarValue is FieldReference scalarField)
                {
                    var snapshot = context.NewLocal("broadcastSnapshot", scalarField.Field.FieldType);
                    inserted.Add((definition, new Instruction(-1, OpCode.Move, snapshot, scalarField) { Address = definition.Address, MemoryAccessSize = 4 }));
                    scalarValue = snapshot;
                }
                return captured[definition] = (scalarValue, scalarValue);
            case "SimdREV641":
                return Lanes(definition.Operands[2], context, inserted, captured, definition, depth + 1, floating) is var (r0, r1) ? (r1, r0) : null;
            case "SimdADD2" or "SimdSUB2" or "SimdMUL2" or "SimdFADD2" or "SimdFSUB2" or "SimdFMUL2":
            {
                var name = VectorIdioms.SimdName(definition)!;
                if (floating != name.StartsWith("SimdF")) return null;
                var opCode = name.Contains("SUB") ? OpCode.Subtract : name.Contains("MUL") ? OpCode.Multiply : OpCode.Add;
                if (Lanes(definition.Operands[2], context, inserted, captured, definition, depth + 1, floating) is not var (a0, a1) || Lanes(definition.Operands[3], context, inserted, captured, definition, depth + 1, floating) is not var (b0, b1))
                    return null;
                var type0 = context.TypeOf(a0) ?? context.TypeOf(b0);
                var type1 = context.TypeOf(a1) ?? context.TypeOf(b1);
                var result0 = context.NewLocal("lane", type0);
                var result1 = context.NewLocal("lane", type1);
                inserted.Add((definition, new Instruction(-1, opCode, result0, a0, b0) { Address = definition.Address, IntegerArithmeticWidth = floating ? 0 : 32, FloatingArithmeticWidth = floating ? 32 : 0 }));
                inserted.Add((definition, new Instruction(-1, opCode, result1, a1, b1) { Address = definition.Address, IntegerArithmeticWidth = floating ? 0 : 32, FloatingArithmeticWidth = floating ? 32 : 0 }));
                return captured[definition] = (result0, result1);
            }
            case null when definition is { OpCode: OpCode.Move, Operands: [LocalVariable loaded, FieldReference field] } && (loaded.Register.Name ?? "").StartsWith("V"):
                if (definition.MemoryAccessSize is not (0 or 8)) return null;
                var fields = CaptureFields(field, definition, context, inserted, floating);
                if (fields is { } pair) captured[definition] = pair;
                return fields;
            case null when definition is { OpCode: OpCode.Move, MemoryAccessSize: 0, IntegerMoveWidth: 0 or 64, FloatingMoveWidth: 0 or 64, Operands: [_, LocalVariable copied] }:
                return Lanes(copied, context, inserted, captured, definition, depth + 1, floating);
            // a scalar (fmul v.2s, v.2s, v0.s[0]: the by-element form, or a phi of scalar results) is that value in both lanes
            case null when context.TypeOf(operand)?.FullName is "System.Single" or "System.Double" or "System.Int32" or "System.UInt32":
                return InDomain(operand, context, floating) ? (operand, operand) : null;
            default:
                Logging.Logger.VerboseNewline($"lane expansion: {operand} := {definition} is not a lane pair", "Idiom");
                return null;
        }
    }

    // a field read as a D register: the field and its neighbour, or an 8-byte struct field's two components
    private static (IOperand, IOperand)? FieldLanes(FieldReference field, MatchContext context, List<Instruction> inserted)
    {
        if (VectorIdioms.IsFourByteScalar(field.Field.FieldType) || field.Field.FieldType.IsEnumType)
        {
            var next = NextField(field.Field);
            if (next == null)
                Logging.Logger.VerboseNewline($"lane expansion: no 4-byte field after {field.Field.Name}@{field.Field.Offset:X} (static={field.Field.IsStatic}) in {field.Field.DeclaringType?.Name}: {string.Join(",", field.Field.DeclaringType?.Fields.Where(f => f.IsStatic == field.Field.IsStatic).Select(f => f.Name + ":" + f.FieldType.Name + "@" + f.Offset.ToString("X")) ?? [])}", "Idiom");
            return next == null ? null : (field, new FieldReference(next, field.Local, next.Offset));
        }
        if (field.Field.FieldType is { IsValueType: true, IsEnumType: false } structType)
        {
            var index = MetadataQueryIndex.GetOrCreate(context.Method.AppContext);
            var first = index.FindFieldAtOffset(structType, 0, false);
            var second = index.FindFieldAtOffset(structType, 4, false);
            if (first == null || second == null)
            {
                Logging.Logger.VerboseNewline($"lane expansion: struct {structType.FullName} has no components at 0/4", "Idiom");
                return null;
            }
            var holder = new LocalVariable("nested", new Register(null, "NESTED")) { Type = new ByRefTypeAnalysisContext(structType) };
            inserted.Add(new Instruction(-1, OpCode.Move, holder, new AddressOf(new FieldReference(field.Field, field.Local, field.Offset))));
            return (new FieldReference(first, holder, first.Offset), new FieldReference(second, holder, second.Offset));
        }
        return null;
    }
}


/// <summary>
/// The lanes the lifter gathered for a homogeneous-float-aggregate argument (<c>Cpp2ILHelpers.HfaPack&lt;k&gt;(s0, s1, s2)</c>),
/// read back as the struct they carry through <see cref="LaneAlgebra"/>: the struct value itself when the lanes are
/// its members in order, the vector operator when every lane is the same arithmetic on two structs' members (or on
/// a struct and one scalar), and a constructor call from whatever the lanes hold otherwise.
/// </summary>
internal sealed class HfaArgument : Idiom
{
    public override string Name => "hfa-argument";
    public override InstructionPattern Pattern { get; } = new();
    public override bool Anchors(Instruction instruction) => !instruction.PreserveAggregateLanes
        && (VectorIdioms.IsSimd(instruction, "HfaPack2", "HfaPack3", "HfaPack4")
            || instruction.OpCode == OpCode.PackFloatAggregate && instruction.Operands[1] is TypeAnalysisContext type
                && LaneAlgebra.FloatComponents(type) == instruction.Operands.Count - 2);

    public override bool Rewrite(Instruction anchor, MatchContext context)
    {
        var count = anchor.Operands.Count - 2;
        var explicitPack = anchor.OpCode == OpCode.PackFloatAggregate;
        var dest = (LocalVariable)anchor.Operands[explicitPack ? 0 : 1];
        var structType = explicitPack ? (TypeAnalysisContext)anchor.Operands[1] : context.TypeOf(dest) ?? context.TypeOf(anchor.Operands[2]);
        if (LaneAlgebra.FloatComponents(structType) != count)
            return Fallback(anchor, dest, context, "not a float struct");

        var lanes = new LaneValue[count];
        for (var i = 0; i < count; i++)
        {
            var operand = anchor.Operands[2 + i];
            // an argument register nobody wrote in this method carries lane i of the struct the first register holds
            // (a call returned it in s0..s2)
            lanes[i] = i > 0 && operand is LocalVariable untouched && !context.Definitions.ContainsKey(untouched) && !context.MultiplyDefined.Contains(untouched) && (untouched.Register.Name ?? "") == $"V{FirstIndex(anchor.Operands[2])! + i}"
                ? new MemberLane(anchor.Operands[2], structType!, 4 * i)
                : LaneAlgebra.Lane(operand, 0, context, anchor)!;
            if (lanes[i] == null)
                return Fallback(anchor, dest, context, $"lane {i} unresolved ({operand}; def={(operand is LocalVariable ol ? context.Definition(ol)?.ToString() : "-")}; type={context.TypeOf(operand)?.FullName})");
        }

        var sources = anchor.Operands.Skip(2).ToList();
        IOperand? value;
        if (lanes.Any(LaneAlgebra.ContainsPhi))
            value = SinkThroughPhis(anchor, lanes, structType!, context);
        else
            value = Recognize(lanes, structType!, context, anchor, dest);
        if (value == null)
            return Fallback(anchor, dest, context, "not recognized");

        if (!ReferenceEquals(value, dest))
        {
            anchor.OpCode = OpCode.Move;
            anchor.SetOperands(dest, value);
            context.Rewrote(anchor);
        }
        dest.Type = structType;
        foreach (var source in sources)
            if (!ReferenceEquals(source, value))
                context.DropIfUnused(source);
        return true;
    }

    /// <summary>
    /// The struct the lanes hold: written into <paramref name="anchor"/> itself (returning <paramref name="dest"/>) when
    /// it is the pack, or as new instructions before <paramref name="anchor"/> (returning their result) otherwise.
    /// </summary>
    private static IOperand? Recognize(LaneValue[] lanes, TypeAnalysisContext structType, MatchContext context, Instruction anchor, LocalVariable? dest)
    {
        // W: the members of one struct value, in order
        if (lanes.All(l => l is MemberLane) && SameStruct(lanes.Cast<MemberLane>().ToList(), context) is { } whole)
        {
            Logging.Logger.VerboseNewline($"hfa argument: {structType.Name} value {whole} in {context.Method.DeclaringType?.Name}::{context.Method.Name}", "Idiom");
            return whole;
        }

        // O: the same operation on two structs' members, or on a struct's members and one scalar
        if (lanes.All(l => l is OpLane) && lanes.Cast<OpLane>().Select(l => l.Op).Distinct().Count() == 1)
        {
            var ops = lanes.Cast<OpLane>().ToList();
            var op = ops[0].Op;
            var left = SameStruct(ops.Select(o => o.A as MemberLane).ToList(), context);
            var right = SameStruct(ops.Select(o => o.B as MemberLane).ToList(), context);
            var leftScalar = SameScalar(ops.Select(o => o.A as ScalarLane).ToList(), context);
            var rightScalar = SameScalar(ops.Select(o => o.B as ScalarLane).ToList(), context);
            var typeName = structType.FullName;
            MethodAnalysisContext? method = null;
            IOperand? a = null, b = null;
            // only operators that ARE component-wise on this type: Vector2/3/4.Scale and Color * Color are, Quaternion *
            // Quaternion is a rotation product and Rect has no arithmetic; anything else stays a constructor call
            var componentWise = typeName is "UnityEngine.Vector2" or "UnityEngine.Vector3" or "UnityEngine.Vector4" or "UnityEngine.Color";
            if (left != null && right != null && componentWise)
            {
                var name = op switch { OpCode.Add => "op_Addition", OpCode.Subtract => "op_Subtraction", OpCode.Multiply => typeName == "UnityEngine.Color" ? "op_Multiply" : "Scale", _ => null };
                method = name == null ? null : context.FindMethod(typeName, name, typeName, typeName);
                (a, b) = (left, right);
            }
            else if (left != null && rightScalar != null && componentWise && op is OpCode.Multiply or OpCode.Divide)
            {
                method = context.FindMethod(typeName, op == OpCode.Multiply ? "op_Multiply" : "op_Division", typeName, "System.Single");
                (a, b) = (left, rightScalar);
            }
            else if (right != null && leftScalar != null && componentWise && op == OpCode.Multiply)
            {
                method = context.FindMethod(typeName, "op_Multiply", "System.Single", typeName) ?? context.FindMethod(typeName, "op_Multiply", typeName, "System.Single");
                (a, b) = method?.Parameters[0].ParameterType.FullName == "System.Single" ? (leftScalar, right) : (right, leftScalar);
            }
            if (method != null && a != null && b != null)
            {
                Logging.Logger.VerboseNewline($"hfa argument: {structType.Name}.{method.Name} in {context.Method.DeclaringType?.Name}::{context.Method.Name}", "Idiom");
                if (dest != null)
                {
                    anchor.OpCode = OpCode.Call;
                    anchor.SetOperands(method, dest, a, b);
                    context.Rewrote(anchor);
                    return dest;
                }
                var result = context.NewLocal("hfa", structType);
                context.InsertBefore(anchor, new Instruction(-1, OpCode.Call, [method, result, a, b]));
                return result;
            }
        }

        // N: new T(lane0, lane1, ...)
        var inserted = new List<Instruction>();
        var arguments = new List<IOperand>();
        foreach (var lane in lanes)
        {
            var argument = LaneAlgebra.Materialize(lane, context, inserted);
            if (argument == null)
                return null;
            arguments.Add(argument);
        }
        foreach (var instruction in inserted)
            context.InsertBefore(anchor, instruction);
        Logging.Logger.VerboseNewline($"hfa argument: new {structType.Name}({arguments.Count}) in {context.Method.DeclaringType?.Name}::{context.Method.Name} from {string.Join(" | ", lanes.Select(l => l.ToString()))}", "Idiom");
        if (dest != null)
            return VectorIdioms.EmitStructConstruction(anchor, dest, structType, context, arguments.ToArray()) ? dest : null;
        var constructed = context.NewLocal("hfa", structType);
        var allocation = new Instruction(-1, OpCode.Newobj, constructed, structType);
        context.InsertBefore(anchor, allocation);
        return VectorIdioms.EmitStructConstruction(allocation, constructed, structType, context, arguments.ToArray()) ? constructed : null;
    }

    // lanes merged at a join: the struct is recognized in each predecessor (recursively, through nested joins) and
    // merged there by a phi of struct values instead
    private static IOperand? SinkThroughPhis(Instruction anchor, LaneValue[] lanes, TypeAnalysisContext structType, MatchContext context)
    {
        if (!context.HomeBlock.TryGetValue(anchor, out var anchorBlock))
            return null;
        // a struct phi can only be added while the method is in SSA form
        if (!context.Cfg.Blocks.Any(b => b.Instructions.Any(i => i.OpCode == OpCode.Phi)))
            return null;
        // A phi in one component does not make the other components available on its
        // incoming edges. Prove the entire speculative region before inserting anything.
        if (!CanResolveMerged(lanes, anchorBlock, anchor, context, 0)) return null;
        return ResolveMerged(lanes, anchorBlock, anchor, structType, context, 0);
    }

    private static bool CanResolveMerged(LaneValue[] lanes, Block block, Instruction before, MatchContext context, int depth)
    {
        if (!lanes.Any(LaneAlgebra.ContainsPhi)) return lanes.All(Available);
        if (depth > 3) return false;
        var phis = lanes.SelectMany(LaneAlgebra.Phis).Distinct().ToArray();
        if (block.Predecessors.Count < 2 || phis.Any(p => !context.HomeBlock.TryGetValue(p, out var home)
            || !ReferenceEquals(home, block) || p.Operands.Count != block.Predecessors.Count + 1)) return false;
        for (var edge = 0; edge < block.Predecessors.Count; edge++)
        {
            var predecessor = block.Predecessors[edge];
            if (predecessor.Instructions.LastOrDefault() is not { } last) return false;
            var resolved = lanes.Select(l => LaneAlgebra.AtPredecessor(l, edge, context, last)).ToArray();
            if (resolved.Any(l => l == null) || !CanResolveMerged(resolved.Select(l => l!).ToArray(), predecessor, last, context, depth + 1))
                return false;
        }
        return true;

        bool Available(LaneValue lane) => lane switch
        {
            ScalarLane scalar => OperandAvailable(scalar.Scalar),
            MemberLane { Owner: LocalVariable local } => OperandAvailable(local),
            OpLane operation => Available(operation.A) && Available(operation.B),
            _ => false,
        };
        bool OperandAvailable(IOperand operand)
        {
            if (operand is FloatLiteral or DoubleLiteral or Immediate) return true;
            // Memory reads cannot be moved to earlier edges without a separate memory
            // lifetime proof. Captured scalar/struct locals retain their original load site.
            if (operand is not LocalVariable local || local.Type is ByRefTypeAnalysisContext or PointerTypeAnalysisContext
                || context.MultiplyDefined.Contains(local)) return false;
            return context.Definitions.TryGetValue(local, out var definition)
                ? context.Dominates(definition, before) : context.Method.ParameterLocals.Contains(local);
        }
    }

    private static IOperand? ResolveMerged(LaneValue[] lanes, Block block, Instruction insertBefore, TypeAnalysisContext structType, MatchContext context, int depth)
    {
        if (!lanes.Any(LaneAlgebra.ContainsPhi))
            return Recognize(lanes, structType, context, insertBefore, null);
        if (depth > 3)
            return null;

        var phis = lanes.SelectMany(LaneAlgebra.Phis).Distinct().ToList();
        if (phis.Any(p => !context.HomeBlock.TryGetValue(p, out var b) || !ReferenceEquals(b, block)))
        {
            Logging.Logger.VerboseNewline($"hfa argument: phis of the lanes are not all in block {block.ID}", "Idiom");
            return null;
        }
        var predecessors = block.Predecessors;
        if (predecessors.Count < 2 || phis.Any(p => p.Operands.Count != 1 + predecessors.Count))
        {
            Logging.Logger.VerboseNewline($"hfa argument: phi arity mismatch in block {block.ID} ({predecessors.Count} predecessors)", "Idiom");
            return null;
        }

        var merged = new List<IOperand>();
        for (var index = 0; index < predecessors.Count; index++)
        {
            var predecessor = predecessors[index];
            if (predecessor.Instructions.Count == 0)
                return null;
            var last = predecessor.Instructions[^1];
            var resolved = new LaneValue[lanes.Length];
            for (var i = 0; i < lanes.Length; i++)
            {
                resolved[i] = LaneAlgebra.AtPredecessor(lanes[i], index, context, last)!;
                if (resolved[i] == null)
                {
                    Logging.Logger.VerboseNewline($"hfa argument: lane {i} unresolved in predecessor {predecessor.ID} of block {block.ID} ({lanes[i]})", "Idiom");
                    return null;
                }
            }
            // new instructions go before the predecessor's terminator
            var placeholder = new Instruction(-1, OpCode.Nop);
            if (last.OpCode is OpCode.Jump or OpCode.ConditionalJump)
                context.InsertBefore(last, placeholder);
            else
                context.InsertAfter(last, placeholder);
            var value = ResolveMerged(resolved, predecessor, placeholder, structType, context, depth + 1);
            if (value == null)
            {
                Logging.Logger.VerboseNewline($"hfa argument: predecessor {predecessor.ID} of block {block.ID} not recognized ({string.Join(" | ", resolved.Select(r => r.ToString()))})", "Idiom");
                return null;
            }
            merged.Add(value);
        }

        var phiLocal = context.NewLocal("hfa", structType);
        var phi = new Instruction(-1, OpCode.Phi, [phiLocal, .. merged]);
        var lastPhi = block.Instructions.LastOrDefault(i => i.OpCode == OpCode.Phi);
        if (lastPhi != null)
            context.InsertAfter(lastPhi, phi);
        else
        {
            block.Instructions.Insert(0, phi);
            context.HomeBlock[phi] = block;
            context.Rewrote(phi);
        }
        Logging.Logger.VerboseNewline($"hfa argument: {structType.Name} merged over {predecessors.Count} paths at block {block.ID} in {context.Method.DeclaringType?.Name}::{context.Method.Name}", "Idiom");
        return phiLocal;
    }

    // the pack could not be read: the first register stands for the struct, as before the lanes were made explicit
    // (the other lanes go dead again), so an unrecognized shape never decompiles worse than it used to
    private static bool Fallback(Instruction anchor, LocalVariable dest, MatchContext context, string reason)
    {
        // An explicit ABI pack retains every member for the general metadata-based lowering pass.
        if (anchor.OpCode == OpCode.PackFloatAggregate) return false;
        Logging.Logger.VerboseNewline($"hfa argument: fallback for {anchor} in {context.Method.DeclaringType?.Name}::{context.Method.Name}: {reason}", "Idiom");
        var first = anchor.Operands[2];
        var others = anchor.Operands.Skip(3).ToList();
        anchor.OpCode = OpCode.Move;
        anchor.SetOperands(dest, first);
        context.Rewrote(anchor);
        foreach (var other in others)
            context.DropIfUnused(other);
        return true;
    }

    private static int? FirstIndex(IOperand first) =>
        first is LocalVariable { Register.Name: { } name } && name.StartsWith("V") && int.TryParse(name[1..], out var index) ? index : null;

    // one struct whose members these lanes are, in order
    private static IOperand? SameStruct(List<MemberLane?> lanes, MatchContext context)
    {
        if (lanes.Any(l => l == null))
            return null;
        var first = lanes[0]!;
        for (var i = 0; i < lanes.Count; i++)
            if (lanes[i]!.ByteOffset != 4 * i || !LaneAlgebra.SameOwner(lanes[i]!.Owner, first.Owner, context))
                return null;
        return first.Owner;
    }

    private static IOperand? SameScalar(List<ScalarLane?> lanes, MatchContext context)
    {
        if (lanes.Any(l => l == null))
            return null;
        var first = lanes[0]!.Scalar;
        return lanes.All(l => Op.SameValue(l!.Scalar, first, context) || l!.Scalar is FloatLiteral fa && first is FloatLiteral fb && fa.Value == fb.Value) ? first : null;
    }
}
