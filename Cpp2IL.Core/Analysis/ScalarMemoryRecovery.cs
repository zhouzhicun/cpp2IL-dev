using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// A primitive byref is an address, not proof of the transfer width. Preserve scalar native reads/writes before
/// field resolution can reinterpret them as accesses to a primitive's implementation field.
/// </summary>
internal static class ScalarMemoryRecovery
{
    public static bool TryLift(Instruction instruction, int pointerSize)
    {
        if (instruction.OpCode != OpCode.Move || instruction.NativeMemoryAccess is not { } access
            || instruction.Operands.Count != 2)
            return false;
        var read = instruction.Operands[1] is MemoryOperand;
        if (instruction.Operands[read ? 1 : 0] is not MemoryOperand
            { Base: LocalVariable { Type: WrappedTypeAnalysisContext { ElementType: { } pointee } wrapper }, Index: null, Scale: 0 } memory
            || wrapper is not (ByRefTypeAnalysisContext or PointerTypeAnalysisContext)
            || !IsScalar(pointee))
            return false;
        var value = instruction.Operands[read ? 0 : 1];
        if (read && value is not LocalVariable) return false;
        var valueType = value switch
        {
            LocalVariable local => local.Type,
            FieldReference field => field.Field.FieldType,
            _ => null,
        };
        if (!read && valueType != null && (!IsScalar(valueType)
            && valueType is not (ByRefTypeAnalysisContext or PointerTypeAnalysisContext)
            || valueType.FullName is "System.Single" or "System.Double"
                && TypeSizes.SizeAndAlignment(valueType, pointerSize)?.Size != access.ByteCount)) return false;

        var types = pointee.AppContext.SystemTypes;
        TypeAnalysisContext resultType = access.Floating
            ? access.ByteCount == 4 ? types.SystemSingleType : types.SystemDoubleType
            : access.Signed
                ? access.RegisterWidth == 64 ? types.SystemInt64Type : types.SystemUInt32Type
                : access.RegisterWidth == 64 ? types.SystemUInt64Type : types.SystemUInt32Type;
        // LDRB/LDRH still define an entire W/X register. A byte/ushort result
        // would narrow other reaching definitions when SSA is merged, even
        // though this individual load can only produce a small value.
        // Keep W producers unsigned: subsequent X uses observe the zero-extended register even after LDRSB W.
        // Equal-width 64-bit managed views and native FP values preserve bits without losing that fact.
        bool Compatible(TypeAnalysisContext? type) => type != null && IsScalar(type)
            && (access.RegisterWidth == 64 || access.Floating)
            && TypeSizes.SizeAndAlignment(type, pointerSize)?.Size == access.ByteCount
            && (access.Floating == (type.FullName is "System.Single" or "System.Double"))
            && access.ByteCount * 8 == access.RegisterWidth;
        if (Compatible(valueType)) resultType = valueType!;
        else if (Compatible(pointee)) resultType = pointee;

        instruction.OpCode = read ? OpCode.ReadMemory : OpCode.WriteMemory;
        instruction.SetOperands(read ? [value, resultType, memory] : [resultType, memory, value]);
        instruction.NativeMemoryAccess = access;
        instruction.MemoryAccessSize = access.ByteCount;
        if (read && value is LocalVariable result) result.Type = resultType;
        return true;
    }

    internal static bool IsScalar(TypeAnalysisContext type) => type.IsEnumType || type.FullName is
        "System.Boolean" or "System.Char" or "System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16"
        or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr"
        or "System.Single" or "System.Double";
}
