using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>Project a captured integral aggregate into the actual W/X bits read by a native operation.</summary>
internal static class PackedIntegerOperandRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        if (method.AppContext.Binary.PointerSizeBytes != 8 || !method.AppContext.Binary.IsLittleEndian) return false;
        var changed = false;
        var t = method.AppContext.SystemTypes;
        foreach (var block in method.ControlFlowGraph!.Blocks)
        foreach (var instruction in block.Instructions.ToArray())
        {
            var width = instruction.IntegerArithmeticWidth;
            var operands = new[] { 1, 2 };
            var scalarMove = instruction is { OpCode: OpCode.Move, Operands: [LocalVariable { Type.FullName:
                "System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16" or "System.Char"
                or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" }, _] };
            var scalarStore = instruction is { OpCode: OpCode.Move, Operands: [FieldReference storedField, _],
                    NativeMemoryAccess: { Ordered: false, Signed: false, Floating: false } access }
                && access.ByteCount is 1 or 2 or 4 or 8 && access.ByteCount == instruction.MemoryAccessSize
                && access.RegisterWidth == System.Math.Max(32, access.ByteCount * 8)
                && TypeSizes.SizeAndAlignment(storedField.Field.FieldType, 8)?.Size == access.ByteCount
                && storedField.Field.FieldType.FullName is "System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16"
                    or "System.Char" or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64";
            if (scalarStore) { width = instruction.NativeMemoryAccess!.RegisterWidth; operands = [1]; }
            else if (scalarMove && instruction.MemoryAccessSize == 0 && instruction.NativeMemoryAccess == null
                && instruction.FloatingMoveWidth == 0 && instruction.IntegerToFloatBitMoveWidth == 0
                && instruction.NativeMemoryLane == null && instruction.NativeSimdOperation == null)
            { width = instruction.IntegerMoveWidth; operands = [1]; }
            else if (scalarMove && FrameSlots.OffsetOf((LocalVariable)instruction.Operands[0]) != null
                && instruction.NativeMemoryAccess is { ByteCount: 4 or 8, Floating: false, Ordered: false, Signed: false } native
                && instruction.MemoryAccessSize == native.ByteCount && native.RegisterWidth == native.ByteCount * 8
                && TypeSizes.UnboxedSize(((LocalVariable)instruction.Operands[0]).Type!, 8) == native.ByteCount)
            { width = native.RegisterWidth; operands = [1]; }
            else if (instruction.OpCode is >= OpCode.CheckEqual and <= OpCode.CheckLessOrEqual)
                width = instruction.IntegerComparisonWidth;
            else if (instruction.OpCode is OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned)
            { width = instruction.IntegerShiftWidth; operands = [1]; }
            else if (instruction.OpCode == OpCode.Negate)
                operands = [1];
            else if (instruction.OpCode == OpCode.Convert && instruction.Operands.Count == 3
                && instruction.Operands[1] is TypeAnalysisContext { FullName: "System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16"
                    or "System.Char" or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" })
            { width = 64; operands = [2]; }
            else if (instruction.OpCode is not (OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.Divide
                or OpCode.DivideUnsigned or OpCode.Modulo or OpCode.And or OpCode.Or or OpCode.Xor)) continue;
            if (width is not (32 or 64) || instruction.Operands.Count != (scalarMove || scalarStore || instruction.OpCode == OpCode.Negate ? 2 : 3)) continue;
            foreach (var index in operands)
            {
                var source = instruction.Operands[index];
                // The native register for a value-type instance receiver contains
                // its address, not the integral bits of its fields.
                if (source is LocalVariable { IsThis: true }) continue;
                var type = source switch { LocalVariable l => l.Type, FieldReference f => f.Field.FieldType, _ => null };
                if (type == null || type.HasAnyGenericParameters()) continue;
                var layout = PackedStructValueEmission.Layout(type, t.SystemUInt64Type, false)
                    ?? LowIntegralLane(type, width, method.AppContext.Binary.PointerSizeBytes);
                if (layout is not { Count: > 0 }) continue;
                // Do not duplicate a field read: snapshot the full value before extracting its members.
                var added = new List<Instruction>();
                var value = source as LocalVariable;
                if (value == null)
                { value = Local(type); added.Add(new(-1, OpCode.Move, value, source)); }
                var size = TypeSizes.UnboxedSize(type, 8);
                var whole = layout.FirstOrDefault(f => f.Offset == 0 && TypeSizes.UnboxedSize(f.Type, 8) == size);
                if (whole.Field != null) layout = [whole];
                IOperand? bits = null;
                foreach (var field in layout.OrderBy(f => f.Offset))
                {
                    if (field.Offset * 8 >= width) continue;
                    var fieldWidth = (int)TypeSizes.UnboxedSize(field.Type, 8) * 8;
                    var part = Local(t.SystemUInt64Type);
                    added.Add(new(-1, OpCode.Convert, part, t.SystemUInt64Type, new FieldReference(field.Field, value, (int)field.Offset)));
                    IOperand word = part;
                    if (fieldWidth < 64)
                    {
                        var masked = Local(t.SystemUInt64Type);
                        added.Add(new(-1, OpCode.And, masked, word, new Immediate((1L << fieldWidth) - 1)) { IntegerArithmeticWidth = 64 }); word = masked;
                    }
                    if (field.Offset != 0)
                    {
                        var shifted = Local(t.SystemUInt64Type);
                        added.Add(new(-1, OpCode.ShiftLeft, shifted, word, new Immediate(field.Offset * 8)) { IntegerShiftWidth = 64 }); word = shifted;
                    }
                    if (bits == null) bits = word;
                    else
                    {
                        var combined = Local(t.SystemUInt64Type);
                        added.Add(new(-1, OpCode.Or, combined, bits, word) { IntegerArithmeticWidth = 64 }); bits = combined;
                    }
                }
                if (bits == null) continue;
                if (width == 32)
                {
                    var low = Local(t.SystemUInt32Type);
                    added.Add(new(-1, OpCode.Convert, low, t.SystemUInt32Type, bits)); bits = low;
                }
                foreach (var addedInstruction in added) addedInstruction.Address = instruction.Address;
                block.Instructions.InsertRange(block.Instructions.IndexOf(instruction), added);
                instruction.SetOperand(index, bits);
                changed = true;
            }
        }
        return changed;
        LocalVariable Local(TypeAnalysisContext type)
        {
            var local = new LocalVariable("aggregateBits", new Register(null, "AGGREGATE_BITS_" + method.Locals.Count), type);
            method.Locals.Add(local); return local;
        }
    }

    // A 16-byte Rect2i may be returned in X0/X1. W0 and X0 still contain only
    // the low one/two 32-bit fields; projecting them from the whole managed value
    // is valid only when metadata completely covers the native register lane.
    private static List<(long Offset, FieldAnalysisContext Field, TypeAnalysisContext Type)>? LowIntegralLane(
        TypeAnalysisContext type, int width, int pointerSize)
    {
        if (!type.IsValueType || type.IsEnumType || width is not (32 or 64)
            || TypeSizes.UnboxedSize(type, pointerSize) <= 8) return null;
        var bytes = width / 8;
        var covered = new bool[bytes];
        var fields = new List<(long Offset, FieldAnalysisContext Field, TypeAnalysisContext Type)>();
        foreach (var field in GenericInstanceFieldLayout.Layout(type, pointerSize))
        {
            if (field.Offset < 0 || field.Offset >= bytes) continue;
            var size = field.Type.FullName switch
            {
                "System.Byte" or "System.SByte" => 1,
                "System.Int16" or "System.UInt16" or "System.Char" => 2,
                "System.Int32" or "System.UInt32" => 4,
                "System.Int64" or "System.UInt64" => 8,
                _ => 0
            };
            if (size == 0 || field.Offset + size > bytes) return null;
            for (var i = field.Offset; i < field.Offset + size; i++)
            {
                if (covered[i]) return null;
                covered[i] = true;
            }
            fields.Add(field);
        }
        return covered.All(b => b) ? fields : null;
    }
}
