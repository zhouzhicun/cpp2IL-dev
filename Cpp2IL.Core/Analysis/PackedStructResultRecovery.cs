using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>Keep integer computation separate from a struct type propagated backwards from its consumer.</summary>
internal static class PackedStructResultRecovery
{
    public static bool Run(MethodAnalysisContext method)
    {
        var changed = false;
        MatchContext? context = null;
        foreach (var block in method.ControlFlowGraph!.Blocks)
        foreach (var instruction in block.Instructions.ToList())
        {
            // A phi edge can retain an eight-byte aggregate view while its incoming
            // W-register producer has already been recovered as a scalar. W writes
            // zero the upper X half; explicitly widen those proved bits before packing.
            if (instruction is { OpCode: OpCode.Move, MemoryAccessSize: 0, NativeMemoryAccess: null,
                    Operands: [LocalVariable { Type: { } movedType }, LocalVariable { Type.FullName: "System.Int32" or "System.UInt32" } source] }
                && PackedStructValueEmission.Layout(movedType, method.AppContext.SystemTypes.SystemUInt64Type, false) != null
                && Utils.TypeSizes.UnboxedSize(movedType, method.AppContext.Binary.PointerSizeBytes) == 8)
            {
                context ??= new MatchContext(method);
                if (instruction.IntegerMoveWidth == 32
                    || !context.MultiplyDefined.Contains(source) && context.Definitions.TryGetValue(source, out var producer)
                    && context.Dominates(producer, instruction)
                    && (producer is { OpCode: OpCode.Move, IntegerMoveWidth: 32, MemoryAccessSize: 0, NativeMemoryAccess: null }
                        or { OpCode: OpCode.Move, MemoryAccessSize: 4, NativeMemoryLane: null,
                            NativeMemoryAccess: { ByteCount: 4, RegisterWidth: 32, Signed: false, Floating: false, Ordered: false } }
                        or { OpCode: OpCode.Convert, Operands: [_, TypeAnalysisContext { FullName: "System.UInt32" }, _, ..] }))
                {
                    var before = block.Instructions.IndexOf(instruction);
                    var word = source;
                    if (source.Type!.FullName == "System.Int32")
                    {
                        word = new LocalVariable("unsignedWord", new Register(null, "UNSIGNED_WORD_" + method.Locals.Count), method.AppContext.SystemTypes.SystemUInt32Type);
                        method.Locals.Add(word);
                        block.Instructions.Insert(before++, new(-1, OpCode.Convert, word, word.Type!, source, source.Type!) { Address = instruction.Address });
                    }
                    var widened = new LocalVariable("wordBits", new Register(null, "WORD_BITS_" + method.Locals.Count), method.AppContext.SystemTypes.SystemUInt64Type);
                    method.Locals.Add(widened);
                    block.Instructions.Insert(before,
                        new(-1, OpCode.Convert, widened, widened.Type!, word, word.Type!) { Address = instruction.Address });
                    instruction.SetOperand(1, widened); changed = true;
                }
            }
            if (instruction.OpCode is not (OpCode.And or OpCode.Or or OpCode.Xor or OpCode.Add or OpCode.Subtract
                or OpCode.Multiply or OpCode.Divide or OpCode.DivideUnsigned or OpCode.Modulo
                or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned)
                || instruction.Operands is not [LocalVariable { Type: { IsValueType: true, IsEnumType: false } targetType } target, var left, var right]) continue;
            // A complete four-byte integral aggregate (e.g. Scene) already represents exactly
            // the low word. Masking unused ABI upper bits preserves the whole managed value.
            // Wider aggregates and scalar integers must retain their actual bit operation.
            if (instruction.OpCode == OpCode.And && instruction.IntegerArithmeticWidth == 64
                && right is Immediate { Value: 4294967295 }
                && left is LocalVariable { Type: { } sourceType }
                && Inference.ReferenceTypeConstraints.Same(sourceType, targetType)
                && Utils.TypeSizes.UnboxedSize(targetType, method.AppContext.Binary.PointerSizeBytes) == 4
                && PackedStructValueEmission.Layout(targetType, method.AppContext.SystemTypes.SystemUInt32Type, false) != null)
            {
                instruction.OpCode = OpCode.Move; instruction.SetOperands(target, left);
                instruction.AggregateStoreSize = 4; changed = true; continue;
            }
            var a = Width(left); var b = Width(right);
            if (a == 0 || b == 0) continue;
            var shift = instruction.OpCode is OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned;
            var nativeWidth = shift ? instruction.IntegerShiftWidth : instruction.IntegerArithmeticWidth;
            var width = nativeWidth is 32 or 64 ? nativeWidth : shift ? a : System.Math.Max(a, b);
            var widenWord = nativeWidth == 32 && Utils.TypeSizes.UnboxedSize(targetType, method.AppContext.Binary.PointerSizeBytes) == 8;
            var scalar = widenWord ? method.AppContext.SystemTypes.SystemUInt32Type
                : width == 64 ? method.AppContext.SystemTypes.SystemInt64Type : method.AppContext.SystemTypes.SystemInt32Type;
            if (PackedStructValueEmission.Layout(targetType, widenWord ? method.AppContext.SystemTypes.SystemUInt64Type : scalar, false) == null) continue;
            var bits = new LocalVariable("packedBits", new Register(null, $"PACKEDRESULT_{instruction.Index}"), scalar);
            method.Locals.Add(bits);
            instruction.SetOperand(0, bits);
            var after = block.Instructions.IndexOf(instruction) + 1;
            var packed = bits;
            if (widenWord)
            {
                packed = new LocalVariable("wordBits", new Register(null, "WORD_BITS_" + method.Locals.Count), method.AppContext.SystemTypes.SystemUInt64Type);
                method.Locals.Add(packed);
                block.Instructions.Insert(after++, new(-1, OpCode.Convert, packed, packed.Type!, bits) { Address = instruction.Address });
            }
            block.Instructions.Insert(after, new Instruction(-1, OpCode.Move, target, packed) { Address = instruction.Address });
            changed = true;
        }
        return changed;
    }

    private static int Width(IOperand value)
    {
        if (value is Immediate immediate) return immediate.Value is >= int.MinValue and <= int.MaxValue ? 32 : 64;
        if (value is ArrayLength) return 32;
        var type = value switch
        {
            LocalVariable local => local.Type,
            FieldReference field => field.Field.FieldType,
            ArrayAccess { Array.Type: SzArrayTypeAnalysisContext array } => array.ElementType,
            _ => null
        };
        return type?.FullName switch
        {
            "System.Byte" or "System.SByte" or "System.Char" or "System.Int16" or "System.UInt16" or "System.Int32" or "System.UInt32" => 32,
            "System.Int64" or "System.UInt64" => 64,
            _ => 0
        };
    }
}
