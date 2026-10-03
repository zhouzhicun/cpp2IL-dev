using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.Analysis.Patterns;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// Preserve a proved full value copy before offset-zero lookup chooses a scalar field.
// This does not infer a value type from the width or from a native register name.
internal static class WholeValueMemoryAccess
{
    internal static TypeAnalysisContext? Referent(LocalVariable address) => address switch
    {
        { Type: ByRefTypeAnalysisContext reference } => reference.ElementType,
        { IsThis: true, Type: { IsValueType: true } value } => value,
        _ => null,
    };

    internal static bool IsLoad(Instruction instruction, MethodAnalysisContext method, int pointerSize)
    {
        if (instruction is not { OpCode: OpCode.Move, NativeMemoryLane: null,
                NativeMemoryAccess: { Ordered: false, Signed: false, Floating: false } native,
                Operands: [LocalVariable result, MemoryOperand
                    { Base: LocalVariable address,
                        Index: null, Scale: 0, Addend: 0 }] }
            || Referent(address) is not { IsValueType: true } source
            || ScalarMemoryRecovery.IsScalar(source) || source.HasAnyGenericParameters()
            || native.ByteCount is not (1 or 2 or 4 or 8) || native.RegisterWidth != (native.ByteCount <= 4 ? 32 : 64)
            || instruction.MemoryAccessSize != native.ByteCount
            || TypeSizes.SizeAndAlignment(source, pointerSize) is not { Size: var size } || size != native.ByteCount)
            return false;
        if (result.Type != null && ReferenceTypeConstraints.Same(source, result.Type)) return true;
        // A native GP register is not itself an integer type. A uniquely defined
        // value used only as this exact managed return can carry the entire struct.
        // Do not reinterpret arithmetic, escaped storage or conflicting consumers.
        if (!ReferenceTypeConstraints.Same(source, method.ReturnType) || result.ParameterIndex >= 0)
            return false;
        var returned = false;
        foreach (var other in method.ControlFlowGraph!.Instructions)
        {
            if (other != instruction && ReferenceEquals(other.Destination, result)) return false;
            if (!MatchContext.ReadLocals(other).Contains(result)) continue;
            if (other is not { OpCode: OpCode.Return, Operands: [LocalVariable value] } || value != result)
                return false;
            returned = true;
        }
        return returned;
    }

    internal static bool IsStore(Instruction instruction, int pointerSize)
    {
        if (instruction is { OpCode: OpCode.Move, AggregateStoreSize: > 0, MemoryAccessSize: 0,
                NativeMemoryAccess: null, Operands: [MemoryOperand { Base: LocalVariable { Type: ByRefTypeAnalysisContext reference },
                    Index: null, Scale: 0, Addend: 0 }, var operand] }
            && (operand switch {
                LocalVariable local => local.Type,
                ArrayAccess { Array.Type: SzArrayTypeAnalysisContext array } => array.ElementType,
                FieldReference field => field.Field.FieldType,
                _ => null }) is { } value
            && reference.ElementType.IsValueType && !reference.ElementType.HasAnyGenericParameters()
            && ReferenceTypeConstraints.Same(reference.ElementType, value)
            && TypeSizes.UnboxedSize(value, pointerSize) == instruction.AggregateStoreSize)
            return true;
        if (instruction is not { OpCode: OpCode.Move, NativeMemoryLane: null,
                NativeMemoryAccess: { Ordered: false, Signed: false, Floating: false } native,
                Operands: [MemoryOperand { Base: LocalVariable { Type: ByRefTypeAnalysisContext { ElementType: var target } },
                    Index: null, Scale: 0, Addend: 0 }, LocalVariable { Type: var source }] }
            || source == null || !target.IsValueType || ScalarMemoryRecovery.IsScalar(target)
            || target.HasAnyGenericParameters() || !ReferenceTypeConstraints.Same(target, source)
            || native.ByteCount is not (1 or 2 or 4 or 8) || native.RegisterWidth != (native.ByteCount <= 4 ? 32 : 64)
            || instruction.MemoryAccessSize != native.ByteCount
            || TypeSizes.SizeAndAlignment(target, pointerSize) is not { Size: var size } || size != native.ByteCount)
            return false;
        return true;
    }
}
