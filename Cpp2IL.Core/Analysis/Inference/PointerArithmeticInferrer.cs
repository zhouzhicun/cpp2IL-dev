using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis.Inference;

/// <summary>ISIL address arithmetic uses byte offsets; its result is a native address, not the pointee or an aggregate.</summary>
internal static class PointerArithmeticInferrer
{
    internal static bool Infer(Instruction instruction, MethodAnalysisContext method)
    {
        if (instruction.Destination is not LocalVariable { Type: null } destination
            || destination.ParameterIndex >= 0 || destination.IsThis || destination.IsMethodInfo || method.ParameterLocals.Contains(destination)
            || destination.ReferenceTypeResolution is { HasConflict: true } or { PendingSource: true }
            || !ReferenceTypeConstraints.Allows(destination, method.AppContext.SystemTypes.SystemIntPtrType)
            || !TryGetPointerOperand(instruction, method.AppContext.Binary.PointerSizeBytes, out var pointer)
            || !StableNativeRoot(pointer)) return false;
        destination.Type = method.AppContext.SystemTypes.SystemIntPtrType;
        return true;
    }

    internal static bool TryGetPointerOperand(Instruction instruction, int pointerSize, out IOperand pointer)
    {
        pointer = null!;
        if (pointerSize is not (4 or 8) || instruction.OpCode is not (OpCode.Add or OpCode.Subtract)
            || instruction.Operands is not [LocalVariable, var left, var right]
            || instruction.IntegerArithmeticWidth != pointerSize * 8 && (instruction.IntegerArithmeticWidth != 0 || instruction.Address != 0)
            || instruction.IntegerMoveWidth != 0 || instruction.IntegerShiftWidth != 0 || instruction.IntegerComparisonWidth != 0 || instruction.FloatingArithmeticWidth != 0
            || instruction.FloatingMoveWidth != 0 || instruction.SimdMoveWidth != 0 || instruction.IntegerToFloatBitMoveWidth != 0
            || instruction.MemoryAccessSize != 0 || instruction.NativeMemoryAccess != null || instruction.NativeMemoryLane != null
            || instruction.NativeSimdOperation != null || instruction.AggregateStoreSize != 0 || instruction.ImplicitDefinition != null
            || instruction.PreserveAggregateLanes || instruction.IntegerAggregateLowLaneType != null || instruction.IntegerAggregateReturnCall != null
            || instruction.AggregateFrameDefinitions is { Count: > 0 }) return false;
        if (Integer(right)) { pointer = left; return true; }
        if (instruction.OpCode == OpCode.Add && Integer(left)) { pointer = right; return true; }
        return false;
    }

    private static TypeAnalysisContext? Type(IOperand operand) => operand switch
    {
        LocalVariable local when local.ReferenceTypeResolution is not { HasConflict: true } and not { PendingSource: true } => local.Type,
        FieldReference field => field.Field.FieldType,
        _ => null,
    };
    internal static bool Pointer(IOperand operand) => operand is AddressOf
        || Type(operand) is ByRefTypeAnalysisContext or PointerTypeAnalysisContext
        || Type(operand)?.FullName is "System.IntPtr" or "System.UIntPtr";

    // A native address value is not interchangeable with a GC-tracked interior
    // byref. Inferring IntPtr from a field/array address or a byref would lose
    // relocation tracking across calls and loop safepoints. Only explicit native
    // values and addresses of actual local/argument storage are roots here.
    // Value-type this is already a byref, despite its apparent value type.
    internal static bool StableNativeRoot(IOperand operand)
    {
        if (operand is LocalVariable { IsThis: true, Type.IsValueType: true }) return false;
        if (operand is AddressOf { Target: LocalVariable storage })
            return !(storage.IsThis && storage.Type?.IsValueType == true)
                && storage.Type is not ByRefTypeAnalysisContext
                && storage.ReferenceTypeResolution is not { HasConflict: true } and not { PendingSource: true };
        return Type(operand) is PointerTypeAnalysisContext
            || Type(operand)?.FullName is "System.IntPtr" or "System.UIntPtr";
    }
    private static bool Integer(IOperand operand) => operand is Immediate or ArrayLength or RuntimeTypeSize
        || Type(operand)?.FullName is "System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16" or "System.Char"
            or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64";
}
