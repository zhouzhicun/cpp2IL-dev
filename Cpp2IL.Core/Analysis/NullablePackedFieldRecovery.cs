using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>Project exactly selected bytes of a captured Nullable value onto its metadata fields.</summary>
internal static class NullablePackedFieldRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        if (method.AppContext.Binary.PointerSizeBytes != 8 || !method.AppContext.Binary.IsLittleEndian
            || !method.Locals.Concat(method.ParameterLocals).Any(l => l.Type is GenericInstanceTypeAnalysisContext
                { GenericType.FullName: "System.Nullable`1" } nullable && !nullable.HasAnyGenericParameters())) return false;
        MatchContext? context = null;
        Dictionary<LocalVariable, Instruction>? nullableConversions = null;
        var changed = false;
        foreach (var block in method.ControlFlowGraph!.Blocks)
        foreach (var instruction in block.Instructions.ToArray())
        {
            if (instruction.Operands is not [LocalVariable destination, LocalVariable operand, Immediate amount]
                || instruction.MemoryAccessSize != 0 || instruction.NativeMemoryAccess != null
                || instruction.NativeMemoryLane != null || instruction.NativeSimdOperation != null) continue;
            var mask = instruction.OpCode == OpCode.And && instruction.IntegerArithmeticWidth is 32 or 64;
            var shift = instruction.OpCode == OpCode.ShiftRightUnsigned && instruction.IntegerShiftWidth == 64;
            if (!mask && !shift) continue;
            if (mask && operand.Type is not GenericInstanceTypeAnalysisContext { GenericType.FullName: "System.Nullable`1" }) continue;
            var source = operand;
            Instruction? conversion = null;
            // The shift lifter inserts an unsigned conversion first. Bypass only that
            // exact conversion of an immutable value, never a reload of its former owner.
            if (shift && operand.Type is not GenericInstanceTypeAnalysisContext { GenericType.FullName: "System.Nullable`1" })
            {
                nullableConversions ??= method.ControlFlowGraph.Instructions.Where(i => i is
                    { OpCode: OpCode.Convert, MemoryAccessSize: 0, NativeMemoryAccess: null, NativeMemoryLane: null,
                        Operands: [LocalVariable, TypeAnalysisContext { FullName: "System.UInt64" },
                            LocalVariable { Type: GenericInstanceTypeAnalysisContext { GenericType.FullName: "System.Nullable`1" } }] })
                    .GroupBy(i => (LocalVariable)i.Operands[0]).Where(g => g.Count() == 1).ToDictionary(g => g.Key, g => g.Single());
                if (!nullableConversions.TryGetValue(operand, out conversion)) continue;
                source = (LocalVariable)conversion.Operands[2];
            }
            context ??= new MatchContext(method);
            if (conversion != null && (context.MultiplyDefined.Contains(operand)
                || !context.Definitions.TryGetValue(operand, out var actualConversion) || !ReferenceEquals(conversion, actualConversion)
                || !context.Dominates(conversion, instruction))) continue;
            if (!ArrayElementAddressRecovery.Stable(source, context)
                || source.Type is not GenericInstanceTypeAnalysisContext nullable
                || nullable.GenericType.FullName != "System.Nullable`1" || nullable.GenericArguments.Count != 1
                || !ReferenceEquals(nullable.GenericType.DeclaringAssembly, method.AppContext.SystemTypes.SystemObjectType.DeclaringAssembly)
                || nullable.GenericType.Definition == null || !nullable.IsValueType || nullable.HasAnyGenericParameters()
                || !nullable.GenericArguments[0].IsValueType
                || TypeSizes.UnboxedSize(nullable, 8) is not (> 0 and <= 8 and var size)
                || !WholeValue(source, nullable, size, instruction, context, [])) continue;
            var layout = GenericInstanceFieldLayout.Layout(nullable, 8).ToArray();
            if (layout.Length != 2
                || layout.Count(f => f.Field.Name is "hasValue" or "has_value" && f.Type.FullName == "System.Boolean") != 1
                || layout.Count(f => f.Field.Name == "value" && Inference.ReferenceTypeConstraints.Same(f.Type, nullable.GenericArguments[0])) != 1)
                continue;
            long start; int count; int resultWidth;
            if (mask)
            {
                start = 0;
                count = amount.Value switch { 0xFF => 1, 0xFFFF => 2, 0xFFFFFFFF => 4, _ => 0 };
                resultWidth = instruction.IntegerArithmeticWidth;
                if (count == 0 || count * 8 > resultWidth) continue;
            }
            else
            {
                // No mask follows this shift: every remaining bit must belong to
                // one complete field. Padding and unused ABI high bits are not values.
                if (size != 8 || amount.Value is not (8 or 16 or 32)) continue;
                start = amount.Value / 8; count = 8 - (int)start; resultWidth = 64;
            }
            var candidates = layout.Where(f => f.Offset == start && TypeSizes.UnboxedSize(f.Type, 8) == count).ToArray();
            if (candidates is not [var part]
                || layout.Any(f => f.Field != part.Field && f.Offset < start + count
                    && f.Offset + TypeSizes.UnboxedSize(f.Type, 8) > start)
                || part.Type.IsEnumType && part.Type.EnumUnderlyingType == null) continue;
            var scalar = part.Type.IsEnumType ? part.Type.EnumUnderlyingType! : part.Type;
            if (scalar.FullName is not ("System.Boolean" or "System.Byte" or "System.SByte" or "System.Char"
                or "System.Int16" or "System.UInt16" or "System.Int32" or "System.UInt32")) continue;
            var unsigned = count switch { 1 => method.AppContext.SystemTypes.SystemByteType,
                2 => method.AppContext.SystemTypes.SystemUInt16Type, _ => method.AppContext.SystemTypes.SystemUInt32Type };
            var field = new FieldReference(part.Field, source, (int)part.Offset);
            var bits = new LocalVariable("nullableBits", new Register(null, "NULLABLE_BITS_" + method.Locals.Count), unsigned);
            method.Locals.Add(bits);
            block.Instructions.Insert(block.Instructions.IndexOf(instruction),
                new(-1, OpCode.Convert, bits, unsigned, field, part.Type) { Address = instruction.Address });
            var resultType = resultWidth == 64 ? method.AppContext.SystemTypes.SystemUInt64Type : method.AppContext.SystemTypes.SystemUInt32Type;
            destination.Type = resultType;
            instruction.OpCode = OpCode.Convert;
            instruction.SetOperands(destination, resultType, bits, unsigned);
            changed = true;
        }
        return changed;
    }

    private static bool WholeValue(LocalVariable source, TypeAnalysisContext type, long size,
        Instruction at, MatchContext context, HashSet<LocalVariable> seen)
    {
        if (!seen.Add(source) || seen.Count > 16 || !ArrayElementAddressRecovery.Stable(source, context)
            || source.Type == null || !Inference.ReferenceTypeConstraints.Same(source.Type, type)) return false;
        if (!context.Definitions.TryGetValue(source, out var definition))
            return context.Method.ParameterLocals.Contains(source);
        if (!context.Dominates(definition, at)) return false;
        if (definition is { OpCode: OpCode.Call, Operands: [MethodAnalysisContext called, _, ..] })
            return Inference.ReferenceTypeConstraints.Same(called.ReturnType, type);
        if (definition is not { OpCode: OpCode.Move, Operands: [_, var value] }
            || definition.MemoryAccessSize != 0 && definition.MemoryAccessSize != size
            || definition.IntegerMoveWidth != 0 && definition.IntegerMoveWidth < size * 8
            || definition.FloatingMoveWidth != 0 || definition.IntegerToFloatBitMoveWidth != 0
            || definition.SimdMoveWidth != 0 || definition.NativeSimdOperation != null
            || definition.NativeMemoryAccess is { } native && (native.ByteCount != size
                || native.RegisterWidth < size * 8 || native.Signed || native.Floating || native.Ordered)
            || definition.NativeMemoryLane != null) return false;
        if (value is LocalVariable copied)
            return WholeValue(copied, type, size, definition, context, seen);
        // A resolved managed field is a complete by-value snapshot. A raw address
        // with an inferred Nullable type does not prove which bytes were captured.
        return value is FieldReference field && Inference.ReferenceTypeConstraints.Same(field.Field.FieldType, type);
    }
}
