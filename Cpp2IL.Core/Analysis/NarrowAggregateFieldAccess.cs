using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>A scalar load/store at an aggregate's start accesses its first leaf, not the whole aggregate.</summary>
internal static class NarrowAggregateFieldAccess
{
    internal static List<(FieldAnalysisContext Field, long Offset)>? Path(TypeAnalysisContext type, int width, int pointerSize)
    {
        if (width <= 0 || !type.IsValueType || TypeSizes.UnboxedSize(type, pointerSize) <= width) return null;
        // Share the same exact-span/alias proof used at nonzero nested offsets.
        // Explicit layout alone is not ambiguity: two names of the same typed
        // storage select the same scalar. Different same-span views still fail.
        var result = new List<(FieldAnalysisContext Field, long Offset)>();
        while (result.Count < 8)
        {
            var path = RecursiveFieldAccess.Path(type, 0, width, pointerSize, result.Count);
            if (path is not { Count: > 0 }) return null;
            result.AddRange(path);
            type = path[^1].Field.FieldType;
            if (IsLeaf(type)) return result;
            // A pointer wrapper may itself exactly fill the requested span;
            // continue to its scalar leaf rather than returning the wrapper.
        }
        return null;
    }

    public static FieldReference? Resolve(FieldReference aggregate, int width, int pointerSize, Instruction instruction,
        List<(Instruction Before, Instruction Inserted)> insertions)
    {
        var path = Path(aggregate.Field.FieldType, width, pointerSize);
        if (path == null || instruction.NativeMemoryAccess is { Ordered: true }) return null;
        var leaf = path[path.Count - 1].Field.FieldType;
        var pointer = leaf is ByRefTypeAnalysisContext or PointerTypeAnalysisContext
            || leaf.FullName is "System.IntPtr" or "System.UIntPtr";
        // Only an exact scalar transfer selects a leaf. Wide SIMD loads still retain their lane model,
        // and an unannotated whole-value copy must remain a whole value.
        if (pointer ? width != pointerSize
            : instruction.OpCode != OpCode.Move || instruction.NativeMemoryAccess is not { } native
                || native.ByteCount != width || native.Floating != (leaf.FullName is "System.Single" or "System.Double")
                || leaf.IsValueType && !ScalarMemoryRecovery.IsScalar(leaf)) return null;
        // Before selecting the native leaf, inference may have copied the enclosing
        // aggregate type to the load's result. It cannot survive a proved partial
        // transfer. Likewise a by-value aggregate in a GP register contributes only
        // its low component to a narrow store, not a managed cast of the whole value.
        if (instruction.Operands[0] is LocalVariable result
            && Inference.ReferenceTypeConstraints.Same(result.Type, aggregate.Field.FieldType))
            result.Type = leaf;
        if (instruction.Operands[0] is not LocalVariable
            && instruction.Operands[1] is LocalVariable { Type: { IsValueType: true } sourceType } source
            && Inference.ReferenceTypeConstraints.Same(sourceType, aggregate.Field.FieldType))
        {
            FieldReference? component = null;
            var owner = source;
            foreach (var part in path)
            {
                if (component != null)
                {
                    var nested = new LocalVariable("sourceComponent", new Register(null, "SCALARSOURCE"),
                        new ByRefTypeAnalysisContext(component.Field.FieldType));
                    insertions.Add((instruction, new Instruction(-1, OpCode.Move, nested, new AddressOf(component)) { Address = instruction.Address }));
                    owner = nested;
                }
                component = new FieldReference(part.Field, owner, (int)part.Offset);
            }
            instruction.SetOperand(1, component!);
        }
        var current = aggregate;
        foreach (var (field, offset) in path)
        {
            var holder = new LocalVariable("componentOwner", new Register(null, "SCALARFIELD"), new ByRefTypeAnalysisContext(current.Field.FieldType));
            insertions.Add((instruction, new Instruction(-1, OpCode.Move, holder, new AddressOf(current))));
            current = new FieldReference(field, holder, (int)offset);
        }
        return current;
    }

    private static bool IsLeaf(TypeAnalysisContext type) => !type.IsValueType || type.IsEnumType || type is ByRefTypeAnalysisContext or PointerTypeAnalysisContext
        || type.FullName is "System.Boolean" or "System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16" or "System.Char"
            or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr" or "System.Single" or "System.Double";
}
