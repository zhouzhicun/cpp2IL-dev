using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>Reconstruct a two-register integer aggregate from its metadata layout before raw call slots disappear.</summary>
internal static class IntegerPairArgumentRecovery
{
    internal sealed record Leaf(long Offset, TypeAnalysisContext Type, IReadOnlyList<(FieldAnalysisContext Field, long Offset)> Path);

    // Every integral leaf must fit wholly within an eight-byte ABI lane. Padding is irrelevant
    // to the managed value. Proven explicit-layout integer aliases are all reconstructed
    // from the same bits; floating/reference aliases and unknown offsets stay unresolved.
    internal static List<Leaf>? Layout(TypeAnalysisContext type)
    {
        if (!type.IsValueType || type.IsEnumType || type is ByRefTypeAnalysisContext or PointerTypeAnalysisContext
            || type.AppContext.Binary.PointerSizeBytes != 8 || !type.AppContext.Binary.IsLittleEndian
            || TypeSizes.UnboxedSize(type, 8) is <= 8 or > 16) return null;
        var leaves = new List<Leaf>();
        if (!Visit(type, 0, [], 0) || leaves.Count == 0
            || !leaves.Any(l => l.Offset < 8) || !leaves.Any(l => l.Offset >= 8)) return null;
        return leaves;

        bool Visit(TypeAnalysisContext current, long offset, List<(FieldAnalysisContext, long)> path, int depth)
        {
            if (depth > 8 || current is GenericParameterTypeAnalysisContext) return false;
            if (Scalar(current))
            {
                var size = TypeSizes.SizeAndAlignment(current, 8)?.Size ?? 0;
                if (path.Count == 0 || size is <= 0 or > 8 || offset % 8 + size > 8) return false;
                leaves.Add(new Leaf(offset, current, path));
                return true;
            }
            if (!current.IsValueType || current is ByRefTypeAnalysisContext) return false;
            var explicitLayout = (current.Attributes & TypeAttributes.LayoutMask) == TypeAttributes.ExplicitLayout;
            // Computed generic layouts do not prove explicit offsets. For a native
            // definition require every field's actual metadata record below.
            if (explicitLayout && (current.Definition == null || current is GenericInstanceTypeAnalysisContext)) return false;
            // GenericInstanceFieldLayout computes natural alignment. A declared packing override needs its own
            // layout proof; do not silently interpret a packed generic aggregate using that computed layout.
            if (current is GenericInstanceTypeAnalysisContext { GenericType.Definition.SpecifiedPackingSize: > 0 }) return false;
            var sizeOf = TypeSizes.UnboxedSize(current, 8);
            var fields = GenericInstanceFieldLayout.Layout(current, 8).OrderBy(f => f.Offset).ToList();
            var definition = current is GenericInstanceTypeAnalysisContext generic ? generic.GenericType : current;
            if (sizeOf == 0 || fields.Count == 0 || fields.Count != definition.Fields.Count(f => !f.IsStatic)) return false;
            long end = 0;
            foreach (var field in fields)
            {
                var size = TypeSizes.SizeAndAlignment(field.Type, 8)?.Size ?? 0;
                if (field.Offset < 0 || !explicitLayout && field.Offset < end || size <= 0 || field.Offset + size > sizeOf
                    || explicitLayout && field.Field.BackingData?.FieldOffset != field.Offset) return false;
                end = System.Math.Max(end, field.Offset + size);
                var next = new List<(FieldAnalysisContext, long)>(path) { (field.Field, field.Offset) };
                if (!Visit(field.Type, offset + field.Offset, next, depth + 1)) return false;
            }
            return true;
        }
    }

    private static bool Scalar(TypeAnalysisContext type) => type is PointerTypeAnalysisContext
        || type.FullName is "System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16" or "System.Char"
            or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr";

    private static bool PackedLane(TypeAnalysisContext type) =>
        PackedStructValueEmission.Layout(type, type.AppContext.SystemTypes.SystemUInt64Type, false) != null;

    internal static Dictionary<int, IOperand> Prepare(MethodAnalysisContext caller, Instruction call,
        MethodAnalysisContext callee, Arm64CallingConventionResolver convention)
    {
        var replacements = new Dictionary<int, IOperand>();
        if (Arm64RawArgumentMap.Read(call, callee, convention, caller.ParameterLocals) is not { } argumentMap) return replacements;
        var block = caller.ControlFlowGraph!.Blocks.FirstOrDefault(b => b.Instructions.Contains(call));
        if (block == null) return replacements;
        var firstArgument = call.OpCode == OpCode.CallVoid ? 1 : 2;
        var thisOffset = callee.IsStatic ? 0 : 1;
        var inserted = new List<Instruction>();
        for (var p = 0; p < callee.Parameters.Count; p++)
        {
            var parameter = callee.Parameters[p];
            if (convention.IntegerLanes(parameter) != 2
                || Layout(parameter.ParameterType) is not { } layout) continue;
            var inputs = argumentMap.Arguments[p + thisOffset];
            if (inputs.Length != 2 || inputs.Any(input => OperandType(input) is { } known
                && !Scalar(known) && !PackedLane(known) && known is not ByRefTypeAnalysisContext)) continue;
            var value = Assemble(caller, call, parameter.ParameterType, layout,
                inputs, inserted);
            replacements[firstArgument + thisOffset + p] = value;
        }
        if (inserted.Count != 0)
        {
            // Call resolution can be enumerating this block. Replace the list, preserving the existing instruction
            // objects, so that it can finish safely and the next fixpoint iteration observes the new definitions.
            var updated = block.Instructions.ToList();
            updated.InsertRange(updated.IndexOf(call), inserted);
            block.Instructions = updated;
        }
        return replacements;

    }

    public static bool LowerPacks(MethodAnalysisContext method)
    {
        var changed = false;
        foreach (var block in method.ControlFlowGraph!.Blocks)
        foreach (var pack in block.Instructions.ToList())
        {
            if (pack is not { OpCode: OpCode.PackIntegerPair, Operands: [LocalVariable destination, TypeAnalysisContext type, var low, var high] }
                || Layout(type) is not { } layout) continue;
            if (new[] { low, high }.Any(lane => OperandType(lane) is { } known && !Scalar(known)
                && !PackedLane(known) && known is not ByRefTypeAnalysisContext && !SameType(known, type))) continue;
            if (!ConstructorArgumentPlacement.TryFind(method, pack, out var placement, out var before)) continue;
            var inserted = new List<Instruction>();
            var lanes = new[] { low, high };
            var value = Assemble(method, pack, type, layout, lanes, inserted);
            destination.Type = type;
            pack.OpCode = OpCode.Move;
            pack.SetOperands(destination, value);
            if (!ReferenceEquals(before, pack))
            {
                block.Instructions.Remove(pack);
                inserted.Add(pack);
            }
            placement.Instructions.InsertRange(placement.Instructions.IndexOf(before), inserted);
            changed = true;
        }
        return changed;
    }

    private static bool SameType(TypeAnalysisContext a, TypeAnalysisContext b) => ReferenceEquals(a, b)
        || a.FullName == b.FullName && ReferenceEquals(a.DeclaringAssembly, b.DeclaringAssembly);

    private static IOperand ReadLeaf(MethodAnalysisContext method, Instruction anchor, IOperand source,
        TypeAnalysisContext type, Leaf leaf, List<Instruction> inserted)
    {
        LocalVariable Local(TypeAnalysisContext localType)
        {
            var local = new LocalVariable("argumentLane", new Register(null, $"PAIRREAD_{anchor.Index}_{method.Locals.Count}"), localType);
            method.Locals.Add(local);
            return local;
        }
        void Move(IOperand destination, IOperand value) => inserted.Add(new Instruction(-1, OpCode.Move, destination, value) { Address = anchor.Address });
        var owner = source as LocalVariable;
        if (owner == null)
        {
            owner = Local(type);
            Move(owner, source);
        }
        foreach (var member in leaf.Path.Take(leaf.Path.Count - 1))
        {
            var address = Local(new ByRefTypeAnalysisContext(member.Field.FieldType));
            Move(address, new AddressOf(new FieldReference(member.Field, owner, (int)member.Offset)));
            owner = address;
        }
        var final = leaf.Path[leaf.Path.Count - 1];
        return new FieldReference(final.Field, owner, (int)final.Offset);
    }

    private static LocalVariable Assemble(MethodAnalysisContext caller, Instruction anchor, TypeAnalysisContext type,
        IReadOnlyList<Leaf> layout, IReadOnlyList<IOperand> lanes, List<Instruction> inserted)
    {
        var value = Local(type);
        // Every managed leaf is assigned. A zero Move before field writes would be treated as an immutable
        // default value by the old SSA copy propagation; do not introduce such a definition.
        foreach (var leaf in layout)
        {
            var owner = value;
            for (var depth = 0; depth < leaf.Path.Count - 1; depth++)
            {
                var member = leaf.Path[depth];
                var addressed = Local(new ByRefTypeAnalysisContext(member.Field.FieldType));
                Emit(OpCode.Move, addressed, new AddressOf(new FieldReference(member.Field, owner, (int)member.Offset)));
                owner = addressed;
            }
            var scalar = Local(leaf.Type);
            var lane = lanes[(int)(leaf.Offset / 8)];
            // A complete managed value in a lane supplies only this lane's metadata
            // fields. Another ABI lane may have been independently overwritten.
            if (OperandType(lane) is { } wholeType && SameType(wholeType, type))
                lane = ReadLeaf(caller, anchor, lane, type, leaf, inserted);
            else if (leaf.Offset % 8 != 0)
            {
                var bits = Local(caller.AppContext.SystemTypes.SystemUInt64Type);
                Emit(OpCode.Convert, bits, caller.AppContext.SystemTypes.SystemUInt64Type, lane);
                var shifted = Local(caller.AppContext.SystemTypes.SystemUInt64Type);
                inserted.Add(new(-1, OpCode.ShiftRightUnsigned, shifted, bits, new Immediate(leaf.Offset % 8 * 8))
                    { Address = anchor.Address, IntegerShiftWidth = 64 });
                lane = shifted;
            }
            Emit(OpCode.Convert, scalar, leaf.Type, lane);
            var final = leaf.Path[leaf.Path.Count - 1];
            Emit(OpCode.Move, new FieldReference(final.Field, owner, (int)final.Offset), scalar);
        }
        return value;

        LocalVariable Local(TypeAnalysisContext localType)
        {
            var local = new LocalVariable("argumentPart", new Register(null, $"PAIRARG_{anchor.Index}_{caller.Locals.Count}"), localType);
            caller.Locals.Add(local);
            return local;
        }
        void Emit(OpCode opCode, params IOperand[] operands) => inserted.Add(new Instruction(-1, opCode, [.. operands]) { Address = anchor.Address });
    }

    private static TypeAnalysisContext? OperandType(IOperand operand) => operand switch
    {
        LocalVariable local => local.Type,
        FieldReference field => field.Field.FieldType,
        _ => null,
    };
}
