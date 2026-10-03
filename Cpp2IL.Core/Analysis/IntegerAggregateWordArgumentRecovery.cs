using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// An ARM64 scalar argument can use Wn, the low word of an eight-byte value-type
/// result in Xn. Recover the metadata field selected by that exact word.
/// </summary>
internal static class IntegerAggregateWordArgumentRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        if (method.AppContext.Binary.PointerSizeBytes != 8 || !method.AppContext.Binary.IsLittleEndian) return false;
        var context = new MatchContext(method);
        var changed = false;
        foreach (var call in context.Cfg.Instructions.ToArray())
        {
            if (call.OpCode is not (OpCode.Call or OpCode.CallVoid)
                || !call.HasSignatureArguments || call.CallArgumentLayout != CallArgumentLayout.Signature
                || call.Operands[0] is not MethodAnalysisContext callee) continue;
            var first = (call.OpCode == OpCode.Call ? 2 : 1) + (callee.IsStatic ? 0 : 1);
            if (call.Operands.Count != first + callee.Parameters.Count) continue;
            for (var p = 0; p < callee.Parameters.Count; p++)
            {
                var expected = callee.Parameters[p].ParameterType;
                if (expected.FullName is not ("System.Int32" or "System.UInt32")
                    || call.Operands[first + p] is not LocalVariable { Type: { } sourceType } source
                    || sourceType.HasAnyGenericParameters() || ScalarMemoryRecovery.IsScalar(sourceType)
                    || TypeSizes.UnboxedSize(sourceType, 8) != 8
                    || !ArrayElementAddressRecovery.Stable(source, context)
                    || !CompleteGpValue(source, sourceType, call, [])
                    || LowWord(sourceType, expected) is not { } field) continue;
                var local = context.NewLocal("aggregateWord", expected);
                method.Locals.Add(local);
                context.InsertBefore(call, new Instruction(-1, OpCode.Move, local,
                    new FieldReference(field, source, 0)) { Address = call.Address });
                call.SetOperand(first + p, local);
                context.Rewrote(call);
                changed = true;
            }
        }
        return changed;

        bool CompleteGpValue(LocalVariable value, TypeAnalysisContext type, Instruction at,
            System.Collections.Generic.HashSet<LocalVariable> seen)
        {
            if (value.IsThis || !seen.Add(value) || seen.Count > 16
                || !ArrayElementAddressRecovery.Stable(value, context)
                || !ConstructorInitializationSummary.SameType(value.Type, type)) return false;
            if (context.Definitions.TryGetValue(value, out var origin))
            {
                if (!context.Dominates(origin, at)) return false;
                if (origin is { OpCode: OpCode.Call, Operands: [MethodAnalysisContext producer, LocalVariable result, ..] })
                    return ReferenceEquals(result, value) && ConstructorInitializationSummary.SameType(producer.ReturnType, type);
                return origin is { OpCode: OpCode.Move, MemoryAccessSize: 0, NativeMemoryAccess: null,
                    NativeMemoryLane: null, FloatingMoveWidth: 0, IntegerToFloatBitMoveWidth: 0,
                    SimdMoveWidth: 0, IntegerMoveWidth: 0 or 64, Operands: [_, LocalVariable copy] }
                    && CompleteGpValue(copy, type, origin, seen);
            }
            var p = value.ParameterIndex;
            var operand = p + (method.IsStatic ? 0 : 1);
            // A by-value integral aggregate arriving in one X register contains its
            // first scalar word. A struct receiver/byref instead contains an address.
            return method.ParameterLocals.Contains(value) && p >= 0 && p < method.Parameters.Count
                && ConstructorInitializationSummary.SameType(method.Parameters[p].ParameterType, type)
                && Arm64HfaLayout.Get(type) == null && operand < method.ParameterOperands.Count
                && method.ParameterOperands[operand] is Register { Name: var name }
                && name.Length == 2 && name[0] == 'X' && name[1] is >= '0' and <= '7';
        }
    }

    private static FieldAnalysisContext? LowWord(TypeAnalysisContext type, TypeAnalysisContext expected)
    {
        var fields = GenericInstanceFieldLayout.Layout(type, 8).Where(f => f.Offset == 0).ToArray();
        if (fields.Length == 0 || fields.Any(f => f.Type.FullName != expected.FullName
                || TypeSizes.SizeAndAlignment(f.Type, 8)?.Size != 4)) return null;
        // Explicit-layout aliases such as Vector2i.x/width occupy the same four
        // bytes. Selecting either named field preserves the native argument.
        return fields[0].Field;
    }
}
