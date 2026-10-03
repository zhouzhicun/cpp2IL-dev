using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis.Idioms;

/// <summary>What one 32-bit lane of a vector register value holds, symbolically.</summary>
internal abstract record LaneValue;

/// <summary>Component at <c>ByteOffset</c> of the struct value <c>Owner</c> carries (a struct-typed field reference or local).</summary>
internal sealed record MemberLane(IOperand Owner, TypeAnalysisContext StructType, int ByteOffset) : LaneValue;

/// <summary>A scalar operand: a float local, literal, or float field.</summary>
internal sealed record ScalarLane(IOperand Scalar) : LaneValue;

/// <summary>Arithmetic on two lanes.</summary>
internal sealed record OpLane(OpCode Op, LaneValue A, LaneValue B) : LaneValue;

/// <summary>Lane <c>Lane</c> of a register merged at a control-flow join: resolved per predecessor by the consumer.</summary>
internal sealed record PhiLane(Instruction Phi, int Lane) : LaneValue;

/// <summary>
/// Evaluates SIMD register values lane by lane. The Advanced SIMD code the optimizer emits for small float structs
/// is a region: loads of members into S/D registers, a few vector and scalar operations, lane moves (<c>mov s1,
/// v0.s[1]</c>, <c>rev64</c>), and finally the lanes go into the argument registers or a store. Following each
/// lane back through that region yields what it holds in terms of struct members, scalars and operations, which
/// is what a managed operation on the struct (or a constructor call) can be recognized from, whatever order the
/// compiler chose for the lanes.
/// </summary>
internal static class LaneAlgebra
{
    /// <summary>The number of float members of a homogeneous float struct (Vector2/3/4, Color, Quaternion, Rect), or 0.</summary>
    public static int FloatComponents(TypeAnalysisContext? type)
    {
        if (type == null || Utils.Arm64HfaLayout.Get(type) is not { Count: >= 2 and <= 4 } fields
            || fields.Any(f => f.Type.FullName != "System.Single" || f.Path.Count != 1)) return 0;
        return fields.Count;
    }

    public static LaneValue? Lane(IOperand operand, int lane, MatchContext context, Instruction at, int depth = 0)
    {
        if (depth > 12)
            return null;
        switch (operand)
        {
            case Immediate immediate:
                return lane == 0 ? new ScalarLane(new FloatLiteral(BitConverter.Int32BitsToSingle(unchecked((int)immediate.Value)))) : null;
            case FloatLiteral or DoubleLiteral:
                return lane == 0 ? new ScalarLane(AsFloat(operand)) : null;
            case FieldReference field:
                return FieldLane(field, lane, context, at);
            case LocalVariable local:
                return LocalLane(local, lane, context, at, depth);
            default:
                return null;
        }
    }

    private static IOperand AsFloat(IOperand operand) => operand switch
    {
        DoubleLiteral d => new FloatLiteral((float)d.Value),
        Immediate i => new FloatLiteral(BitConverter.Int32BitsToSingle(unchecked((int)i.Value))),
        _ => operand,
    };

    // the field a by-ref holder (nested = &this.position) addresses: its single definition, or the nearest one above
    // `at` in its block when the same holder local is reused for several fields
    private static FieldReference? HolderTarget(LocalVariable holder, MatchContext context, Instruction at)
    {
        if (context.Definition(holder) is { OpCode: OpCode.Move, Operands: [_, AddressOf { Target: FieldReference outer }] })
            return outer;
        if (!context.HomeBlock.TryGetValue(at, out var block))
            return null;
        for (var i = block.Instructions.IndexOf(at) - 1; i >= 0; i--)
            if (block.Instructions[i] is { OpCode: OpCode.Move, Operands: [LocalVariable defined, AddressOf { Target: FieldReference target }] } && ReferenceEquals(defined, holder))
                return target;
        return null;
    }

    private static LaneValue? FieldLane(FieldReference field, int lane, MatchContext context, Instruction at)
    {
        var type = field.Field.FieldType;
        if (FloatComponents(type) is > 0 and var components)
            return lane < components ? new MemberLane(field, type, 4 * lane) : null;
        if (type.FullName == "System.Single")
        {
            // a member of a float struct read through its address (nested.y with nested = &this.position) or off
            // a struct local: the struct's lane, so it compares with the other lanes of the same struct
            if (field.Field.DeclaringType is { } declaring && FloatComponents(declaring) is > 0 and var owned && field.Local is { } holder)
            {
                var offset = field.Field.Offset + 4 * lane;
                if (offset >= 4 * owned)
                    return null;
                if (HolderTarget(holder, context, at) is { } outer && FloatComponents(outer.Field.FieldType) == owned)
                    return new MemberLane(outer, outer.Field.FieldType, offset);
                if (context.TypeOf(holder) is { } holderType && FloatComponents(holderType) == owned && (holder.Register.Name ?? "") != "NESTED")
                    return new MemberLane(holder, declaring, offset);
            }
            if (lane == 0)
                return new ScalarLane(field);
            // a D load at a float field reads its neighbour too
            var neighbour = field.Field.DeclaringType?.Fields.FirstOrDefault(f => f.IsStatic == field.Field.IsStatic && f.Offset == field.Field.Offset + 4 * lane && f.FieldType.FullName == "System.Single");
            return neighbour == null ? null : new ScalarLane(new FieldReference(neighbour, field.Local, neighbour.Offset));
        }
        return null;
    }

    private static LaneValue? LocalLane(LocalVariable local, int lane, MatchContext context, Instruction at, int depth)
    {
        var name = local.Register.Name ?? "";
        if (System.Environment.GetEnvironmentVariable("CPP2IL_LANE_DEBUG") != null)
            Logging.Logger.VerboseNewline($"lane algebra: {local} lane {lane} name='{name}' def={context.Definition(local)?.ToString() ?? "null"} type={context.TypeOf(local)?.FullName}", "Idiom");
        // v2.s[1]: lane 1 of whatever v2 held at this point
        var dot = name.IndexOf(".S", StringComparison.Ordinal);
        if (dot > 0 && int.TryParse(name[(dot + 2)..], out var element))
        {
            if (lane != 0 || ReachingDefinition(name[..dot], at, context) is not { } holder)
                return null;
            return Lane(holder, element, context, at, depth + 1);
        }

        // the direct definition: a copy is followed one step at a time below (Definition() would return null for a
        // copy chain ending in a lane register nobody defines)
        var definition = context.Definitions.TryGetValue(local, out var direct) && !context.MultiplyDefined.Contains(local) ? direct : context.Definition(local);
        var type = context.TypeOf(local);
        if (definition == null)
            return Typed(local, type, lane);

        switch (definition.OpCode)
        {
            // Removing an initialization guard can leave a phi with one surviving edge. It is a copy,
            // not a join to sink HFA construction through (and it may live in an earlier block).
            case OpCode.Phi when definition.Operands.Count == 2:
                return Lane(definition.Operands[1], lane, context, definition, depth + 1);
            case OpCode.Phi:
                return new PhiLane(definition, lane);
            case OpCode.Move when definition.Operands is [_, var source]:
                if (definition.FloatingMoveWidth == 32 && lane > 0) return new ScalarLane(new FloatLiteral(0));
                return Lane(source, lane, context, definition, depth + 1);
            case OpCode.Call when VectorIdioms.SimdName(definition) is { } simd:
                switch (simd)
                {
                    case "SimdEXTRACTS2" when definition.Operands is [_, _, var parent, Immediate { Value: >= 0 and < 4 } index]:
                        return lane == 0 ? Lane(parent, (int)index.Value, context, definition, depth + 1) : null;
                    case "SimdFMUL2" or "SimdFADD2" or "SimdFSUB2" or "SimdFDIV2":
                    {
                        if (lane > 1)
                            return null;
                        var a = Lane(definition.Operands[2], definition.NativeSimdOperation?.FirstLane ?? lane, context, definition, depth + 1);
                        var b = Lane(definition.Operands[3], definition.NativeSimdOperation?.SecondLane ?? lane, context, definition, depth + 1);
                        return a == null || b == null ? null : new OpLane(OpCodeOf(simd), a, b);
                    }
                    case "SimdREV641":
                        return lane > 1 ? null : Lane(definition.Operands[2], 1 - lane, context, definition, depth + 1);
                    case "SimdDUP1" or "SimdMOVI1":
                        return Lane(definition.Operands[2], definition.NativeSimdOperation?.FirstLane ?? 0, context, definition, depth + 1);
                    default:
                        return null;
                }
            case OpCode.Multiply or OpCode.Add or OpCode.Subtract or OpCode.Divide when definition.Operands is [_, var x, var y]:
            {
                if (lane != 0)
                    return null;
                var a = Lane(x, 0, context, definition, depth + 1);
                var b = Lane(y, 0, context, definition, depth + 1);
                if (a == null || b == null)
                    Logging.Logger.VerboseNewline($"lane algebra: scalar op {definition} lanes {a?.ToString() ?? "?"} / {b?.ToString() ?? "?"} (x def={(x is LocalVariable lx ? context.Definition(lx)?.ToString() : x.ToString())}, y def={(y is LocalVariable ly ? context.Definition(ly)?.ToString() : y.ToString())})", "Idiom");
                return a == null || b == null ? null : new OpLane(definition.OpCode, a, b);
            }
            default:
                Logging.Logger.VerboseNewline($"lane algebra: {local} := {definition} lane {lane} not a lane source", "Idiom");
                return Typed(local, type, lane);
        }
    }

    private static LaneValue? Typed(LocalVariable local, TypeAnalysisContext? type, int lane)
    {
        if (FloatComponents(type) is > 0 and var components)
            return lane < components ? new MemberLane(local, type!, 4 * lane) : null;
        return lane == 0 && type?.FullName is "System.Single" or null ? new ScalarLane(local) : null;
    }

    public static OpCode OpCodeOf(string simdName) => simdName.Contains("SUB") ? OpCode.Subtract : simdName.Contains("MUL") ? OpCode.Multiply : simdName.Contains("DIV") ? OpCode.Divide : OpCode.Add;

    // the local holding register `name` at `at`: the nearest definition above it in its block, then up single predecessors
    private static LocalVariable? ReachingDefinition(string name, Instruction at, MatchContext context)
    {
        if (!context.HomeBlock.TryGetValue(at, out var block))
            return null;
        var index = block.Instructions.IndexOf(at);
        for (var hop = 0; hop < 6 && block != null; hop++)
        {
            for (var i = index - 1; i >= 0; i--)
                if (block.Instructions[i].Destination is LocalVariable defined && defined.Register.Name == name)
                    return defined;
            block = block.Predecessors.Count == 1 ? block.Predecessors[0] : null;
            index = block?.Instructions.Count ?? 0;
        }
        return null;
    }

    /// <summary>Materializes a lane as an operand, adding the scalar instructions it needs before <c>anchor</c>.</summary>
    public static IOperand? Materialize(LaneValue lane, MatchContext context, List<Instruction> inserted)
    {
        switch (lane)
        {
            case ScalarLane scalar:
                return AsFloat(scalar.Scalar);
            case MemberLane member:
            {
                var field = GenericInstanceFieldLayout.FindFieldAtOffset(member.StructType, member.ByteOffset);
                if (field == null)
                    return null;
                switch (member.Owner)
                {
                    case LocalVariable local:
                        return new FieldReference(field, local, field.Offset);
                    case FieldReference owner:
                    {
                        var holder = new LocalVariable("nested", new Register(null, "NESTED")) { Type = new ByRefTypeAnalysisContext(member.StructType) };
                        inserted.Add(new Instruction(-1, OpCode.Move, holder, new AddressOf(new FieldReference(owner.Field, owner.Local, owner.Offset))));
                        return new FieldReference(field, holder, field.Offset);
                    }
                    default:
                        return null;
                }
            }
            case OpLane op:
            {
                var a = Materialize(op.A, context, inserted);
                var b = Materialize(op.B, context, inserted);
                if (a == null || b == null)
                    return null;
                var result = context.NewLocal("lane", context.FindType("System.Single"));
                inserted.Add(new Instruction(-1, op.Op, result, a, b));
                return result;
            }
            default:
                return null;
        }
    }

    public static bool SameOwner(IOperand a, IOperand b, MatchContext context) =>
        Op.SameValue(a, b, context)
        || a is FieldReference fa && b is FieldReference fb && ReferenceEquals(fa.Field, fb.Field)
           && (fa.Local == null && fb.Local == null || fa.Local != null && fb.Local != null && Op.SameValue(fa.Local, fb.Local, context));

    public static bool ContainsPhi(LaneValue lane) => lane switch
    {
        PhiLane => true,
        OpLane op => ContainsPhi(op.A) || ContainsPhi(op.B),
        _ => false,
    };

    public static IEnumerable<Instruction> Phis(LaneValue lane) => lane switch
    {
        PhiLane phi => [phi.Phi],
        OpLane op => Phis(op.A).Concat(Phis(op.B)),
        _ => [],
    };

    /// <summary>The lane with every phi replaced by its input from predecessor <c>index</c>, evaluated there.</summary>
    public static LaneValue? AtPredecessor(LaneValue lane, int index, MatchContext context, Instruction at, int depth = 0)
    {
        if (depth > 12)
            return null;
        switch (lane)
        {
            case PhiLane phi:
                return phi.Phi.Operands.Count > 1 + index ? Lane(phi.Phi.Operands[1 + index], phi.Lane, context, at) : null;
            case OpLane op:
            {
                var a = AtPredecessor(op.A, index, context, at, depth + 1);
                var b = AtPredecessor(op.B, index, context, at, depth + 1);
                return a == null || b == null ? null : new OpLane(op.Op, a, b);
            }
            default:
                return lane;
        }
    }
}
