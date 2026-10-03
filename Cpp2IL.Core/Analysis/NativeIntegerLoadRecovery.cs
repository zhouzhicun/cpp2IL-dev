using System.Linq;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>A typed field/cell load still has the extension semantics of its native transfer.</summary>
internal static class NativeIntegerLoadRecovery
{
    public static bool Run(MethodAnalysisContext method)
    {
        MatchContext? context = null;
        var changed = false;
        foreach (var block in method.ControlFlowGraph!.Blocks)
        foreach (var instruction in block.Instructions.ToArray())
        {
            // A W comparison can infer Int32 before an earlier LDR X field is
            // resolved. That inference cannot discard half of a proved complete
            // aggregate; keep the whole captured value and project W consumers later.
            if (instruction is { OpCode: OpCode.Move, NativeMemoryLane: null, MemoryAccessSize: 8,
                    NativeMemoryAccess: { ByteCount: 8, RegisterWidth: 64, Signed: false, Floating: false, Ordered: false },
                    Operands: [LocalVariable { Type.FullName: "System.Int32" or "System.UInt32" } captured,
                        FieldReference { Field.FieldType: { } wholeType }] }
                && Utils.TypeSizes.UnboxedSize(wholeType, method.AppContext.Binary.PointerSizeBytes) == 8
                && PackedStructValueEmission.Layout(wholeType, method.AppContext.SystemTypes.SystemUInt64Type, false) != null)
            {
                context ??= new MatchContext(method);
                if (!context.MultiplyDefined.Contains(captured) && !method.ParameterLocals.Contains(captured)
                    && FrameSlots.OffsetOf(captured) == null && !MutableValueStorage.Collect(method.ControlFlowGraph).Contains(captured))
                {
                    captured.Type = wholeType;
                    changed = true;
                    continue;
                }
            }
            // At a native-register phi, one edge can carry a complete packed
            // aggregate and another an LDR W scalar. Keep the latter's zero upper
            // word explicit instead of assigning a scalar to the managed struct.
            if (instruction is { OpCode: OpCode.Move, NativeMemoryLane: null, MemoryAccessSize: 4,
                    NativeMemoryAccess: { ByteCount: 4, RegisterWidth: 32, Signed: false, Floating: false, Ordered: false },
                    Operands: [LocalVariable { Type: { } packedType } packedResult,
                        FieldReference { Field.FieldType.FullName: "System.Int32" or "System.UInt32" }] }
                && Utils.TypeSizes.UnboxedSize(packedType, method.AppContext.Binary.PointerSizeBytes) == 8
                && PackedStructValueEmission.Layout(packedType, method.AppContext.SystemTypes.SystemUInt64Type, false) != null)
            {
                context ??= new MatchContext(method);
                if (!context.MultiplyDefined.Contains(packedResult) && !method.ParameterLocals.Contains(packedResult))
                {
                    var word = context.NewLocal("nativeWord", method.AppContext.SystemTypes.SystemUInt32Type);
                    var bits = context.NewLocal("nativeWordBits", method.AppContext.SystemTypes.SystemUInt64Type);
                    method.Locals.AddRange([word, bits]);
                    instruction.SetOperand(0, word);
                    block.Instructions.InsertRange(block.Instructions.IndexOf(instruction) + 1,
                    [
                        new(-1, OpCode.Convert, bits, bits.Type!, word, word.Type!) { Address = instruction.Address },
                        new(-1, OpCode.Move, packedResult, bits) { Address = instruction.Address },
                    ]);
                    changed = true;
                    continue;
                }
            }
            if (instruction is not { OpCode: OpCode.Move, Operands: [LocalVariable result, var source],
                NativeMemoryAccess: { Signed: true, Floating: false, Ordered: false, ByteCount: 1 or 2 or 4, RegisterWidth: 32 or 64 } access }) continue;
            var type = source switch
            {
                LocalVariable local => local.Type,
                FieldReference field => field.Field.FieldType,
                ArrayAccess { Array.Type: SzArrayTypeAnalysisContext array } => array.ElementType,
                ArrayLength => method.AppContext.SystemTypes.SystemInt32Type,
                _ => null,
            };
            if (type is { IsEnumType: true }) type = type.EnumUnderlyingType;
            var size = type?.FullName switch
            {
                "System.SByte" or "System.Byte" or "System.Boolean" => 1,
                "System.Int16" or "System.UInt16" or "System.Char" => 2,
                "System.Int32" or "System.UInt32" => 4,
                _ => 0,
            };
            if (size != access.ByteCount) continue; // no partial fields, raw pointers, floats or guessed layouts
            var types = method.AppContext.SystemTypes;
            var narrow = size == 1 ? types.SystemSByteType : size == 2 ? types.SystemInt16Type : types.SystemInt32Type;
            if (access.RegisterWidth == 32 && type!.FullName == narrow.FullName) continue;
            context ??= new MatchContext(method);
            if (context.MultiplyDefined.Contains(result) || method.ParameterLocals.Contains(result)) continue;
            var wide = access.RegisterWidth == 64 ? types.SystemInt64Type : types.SystemInt32Type;
            var needsNarrow = type!.FullName != narrow.FullName;
            instruction.OpCode = OpCode.Convert;
            if (needsNarrow && access.RegisterWidth == 64)
            {
                var temp = new LocalVariable("nativeRead" + method.Locals.Count, new Register(null, "nativeRead" + method.Locals.Count), narrow);
                method.Locals.Add(temp);
                instruction.SetOperands(temp, narrow, source);
                block.Instructions.Insert(block.Instructions.IndexOf(instruction) + 1,
                    new Instruction(-1, OpCode.Convert, result, wide, temp) { Address = instruction.Address });
            }
            else instruction.SetOperands(result, access.RegisterWidth == 64 ? wide : narrow, source);
            IntegerResultRetyping.Set(result, wide, context, propagate: false);
            changed = true;
        }
        return changed;
    }
}
