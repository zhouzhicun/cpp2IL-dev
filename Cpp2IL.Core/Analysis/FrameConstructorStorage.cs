using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>A resolved value constructor and an agreed frame receiver define a typed region on normal return.</summary>
internal static class FrameConstructorStorage
{
    internal static bool Run(MethodAnalysisContext method)
    {
        var changed = false;
        var receivers = method.GetExtraData<Dictionary<Instruction, long>>(FramePointerDereference.CallFrameReceiverKey);
        if (receivers == null) return false;
        foreach (var (call, offset) in receivers)
        {
            var target = call.Operands[0] as MethodAnalysisContext ?? call.PreResolvedMethod;
            if (target is not { Name: ".ctor", IsStatic: false, IsVoid: true, DeclaringType: { IsValueType: true } type }
                || call.OpCode != OpCode.CallVoid || call.Operands.Count < 2
                || target is ConcreteGenericMethodAnalysisContext { IsPartialInstantiation: true }) continue;
            if (type.HasAnyGenericParameters()
                || type is not GenericInstanceTypeAnalysisContext && type.GenericParameters.Count != 0) continue;
            var pointerSize = method.AppContext.Binary.PointerSizeBytes;
            var size = type is GenericInstanceTypeAnalysisContext
                ? StorageLayout(type, pointerSize, 0)?.Size ?? 0
                : TypeSizes.UnboxedSize(type, pointerSize);
            if (size <= 0 || size > 4096) continue;
            var slot = new Register(null, offset < 0 ? $"stack_-{-offset:X}" : $"stack_{offset:X}");
            call.SetOperand(0, target);
            call.SetOperand(1, new AddressOf(slot));
            call.AggregateStoreSize = size;
            changed = true;
        }
        return changed;
    }

    // This pass needs the whole storage extent, not individual field offsets. For AutoLayout,
    // equal field sizes/alignments make that extent invariant under field reordering. Mixed
    // AutoLayout, explicit/packed layouts and unresolved type arguments need other evidence.
    // Compute nested alignment from fields; min(structSize, pointerSize) is not an alignment proof.
    internal static (long Size, long Alignment)? StorageLayout(TypeAnalysisContext type, int pointerSize, int depth)
    {
        if (depth > 8 || type.HasAnyGenericParameters()
            || type is not GenericInstanceTypeAnalysisContext && type.GenericParameters.Count != 0) return null;
        if (type is PointerTypeAnalysisContext || !type.IsValueType) return (pointerSize, pointerSize);
        if (type.IsEnumType)
            return type.Fields.FirstOrDefault(f => !f.IsStatic) is { } underlying
                ? StorageLayout(underlying.FieldType, pointerSize, depth + 1) : null;
        if (type.FullName is "System.Boolean" or "System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16"
            or "System.Char" or "System.Int32" or "System.UInt32" or "System.Single" or "System.Int64" or "System.UInt64"
            or "System.Double" or "System.IntPtr" or "System.UIntPtr") return TypeSizes.SizeAndAlignment(type, pointerSize);

        var generic = type as GenericInstanceTypeAnalysisContext;
        var definition = generic?.GenericType ?? type;
        if (generic != null && generic.GenericArguments.Count != definition.GenericParameters.Count
            || definition.Definition is { SpecifiedPackingSize: > 0 } or { ClassSizeIsDefault: false }) return null;
        var layout = definition.Attributes & TypeAttributes.LayoutMask;
        if (layout is not (TypeAttributes.AutoLayout or TypeAttributes.SequentialLayout)) return null;
        long offset = 0, alignment = 1;
        (long Size, long Alignment)? first = null;
        foreach (var field in definition.Fields.Where(f => !f.IsStatic))
        {
            var fieldType = generic == null ? field.FieldType : GenericInstantiation.Instantiate(field.FieldType, generic.GenericArguments, []);
            if (StorageLayout(fieldType, pointerSize, depth + 1) is not { } part) return null;
            if (layout == TypeAttributes.AutoLayout && first is { } previous && previous != part) return null;
            first ??= part;
            offset = (offset + part.Alignment - 1) & ~(part.Alignment - 1);
            offset += part.Size;
            alignment = System.Math.Max(alignment, part.Alignment);
            if (offset > 4096) return null;
        }
        if (offset == 0) return null;
        var size = (offset + alignment - 1) & ~(alignment - 1);
        if (generic == null && TypeSizes.UnboxedSize(type, pointerSize) != size) return null;
        return (size, alignment);
    }
}
