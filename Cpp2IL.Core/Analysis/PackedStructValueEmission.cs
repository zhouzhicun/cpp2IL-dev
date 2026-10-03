using System;
using System.Collections.Generic;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Utils.AsmResolver;

namespace Cpp2IL.Core.Analysis;

/// <summary>Reconstruct a small aggregate carried as integer register bits, rather than emitting an invalid numeric cast.</summary>
internal static class PackedStructValueEmission
{
    internal static List<(long Offset, FieldAnalysisContext Field, TypeAnalysisContext Type)>? Layout(
        TypeAnalysisContext? target, TypeAnalysisContext? source, bool immediate)
    {
        if (target is not { IsValueType: true, IsEnumType: false }
            || target is GenericParameterTypeAnalysisContext or ByRefTypeAnalysisContext or PointerTypeAnalysisContext
            || IntegerSize(target) != 0 || target.FullName is "System.Boolean" or "System.Single" or "System.Double") return null;
        var size = TypeSizes.UnboxedSize(target, target.AppContext.Binary.PointerSizeBytes);
        if (size is < 1 or > 8 || !immediate && IntegerSize(source) < size) return null;
        var fields = GenericInstanceFieldLayout.Layout(target, target.AppContext.Binary.PointerSizeBytes).ToList();
        var covered = new bool[size];
        foreach (var field in fields)
        {
            var width = IntegerSize(field.Type);
            if (width == 0 || field.Offset < 0 || field.Offset + width > size) return null;
            for (var b = field.Offset; b < field.Offset + width; b++) covered[b] = true;
        }
        if (!covered.All(b => b)) return null;
        // A public byte/halfword view can cover a private whole-word overlay.
        // Prefer that complete view for both packing and reconstruction, avoiding
        // illegal cross-type field access without changing metadata visibility.
        var visible = fields.Where(f => f.Field.Visibility == System.Reflection.FieldAttributes.Public).ToList();
        if (Enumerable.Range(0, (int)size).All(b => visible.Any(f => f.Offset <= b && b < f.Offset + IntegerSize(f.Type))))
            return visible;
        return fields;
    }

    public static bool TryEmit(IOperand operand, TypeAnalysisContext? source, TypeAnalysisContext? target,
        MethodDefinition method, Action loadBits)
    {
        var fields = Layout(target, source, operand is Immediate);
        if (fields == null) return false;
        // Prefer an exact overlay (e.g. Color32.rgba); otherwise reconstruct every integral component.
        var size = TypeSizes.UnboxedSize(target!, target!.AppContext.Binary.PointerSizeBytes);
        var whole = fields.FirstOrDefault(f => f.Offset == 0 && IntegerSize(f.Type) == size);
        if (whole.Field != null) fields = [whole];
        Emit(method.CilMethodBody!, target.ToTypeSignature(), method.DeclaringModule!.CorLibTypeFactory.UInt64,
            fields.Select(f => (f.Offset, f.Field.ToFieldDescriptor(), f.Type.FullName)).ToList(), loadBits);
        return true;
    }

    internal static void Emit(CilMethodBody body, TypeSignature target, TypeSignature bitsType,
        IReadOnlyList<(long Offset, IFieldDescriptor Field, string Type)> fields, Action loadBits)
    {
        var value = new CilLocalVariable(target);
        var bits = new CilLocalVariable(bitsType);
        body.LocalVariables.Add(value); body.LocalVariables.Add(bits);
        var il = body.Instructions;
        loadBits(); il.Add(CilOpCodes.Conv_U8); il.Add(CilOpCodes.Stloc, bits);
        il.Add(CilOpCodes.Ldloca, value); il.Add(CilOpCodes.Initobj, target.ToTypeDefOrRef());
        foreach (var field in fields)
        {
            il.Add(CilOpCodes.Ldloca, value); il.Add(CilOpCodes.Ldloc, bits);
            if (field.Offset != 0) { il.Add(CilOpCodes.Ldc_I4, (int)field.Offset * 8); il.Add(CilOpCodes.Shr_Un); }
            il.Add(field.Type switch
            {
                "System.Byte" => CilOpCodes.Conv_U1, "System.SByte" => CilOpCodes.Conv_I1,
                "System.UInt16" or "System.Char" => CilOpCodes.Conv_U2, "System.Int16" => CilOpCodes.Conv_I2,
                "System.UInt32" => CilOpCodes.Conv_U4, "System.Int32" => CilOpCodes.Conv_I4,
                "System.UInt64" => CilOpCodes.Conv_U8, _ => CilOpCodes.Conv_I8
            });
            il.Add(CilOpCodes.Stfld, field.Field);
        }
        il.Add(CilOpCodes.Ldloc, value);
    }

    private static int IntegerSize(TypeAnalysisContext? type) => type?.FullName switch
    {
        "System.Byte" or "System.SByte" => 1,
        "System.Int16" or "System.UInt16" or "System.Char" => 2,
        "System.Int32" or "System.UInt32" => 4,
        "System.Int64" or "System.UInt64" => 8,
        _ => 0
    };
}
