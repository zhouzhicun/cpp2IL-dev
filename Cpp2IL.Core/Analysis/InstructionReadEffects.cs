using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>Observable reads survive even when their result is dead. This is deliberately
/// independent of whether an opcode also defines an SSA value.</summary>
internal static class InstructionReadEffects
{
    internal static bool MustRetain(Instruction instruction)
    {
        if (instruction.NativeMemoryAccess is { Ordered: true } || instruction.NativeMemoryLane is { Ordered: true }) return true;
        if (instruction.ReadEffectsRepresentedBy is { OpCode: OpCode.Move }) return false;
        foreach (var operand in instruction.Sources)
        {
            if (operand is MemoryOperand memory && IsRuntimeDescriptorRead(instruction, memory)) continue;
            if (MayThrowOrReadExternalStorage(operand)) return true;
        }
        return false;
    }

    // A typed runtime descriptor is an established metadata handle, not a nullable
    // managed receiver. Reading its validated fixed header has no managed side effect.
    // Do not extend this to object headers, unknown addresses, indexed tables or MMIO.
    private static bool IsRuntimeDescriptorRead(Instruction instruction, MemoryOperand memory)
    {
        if (memory is not { Base: LocalVariable { Type: { } type }, Index: null, Scale: 0, Addend: >= 0 }
            || instruction.MemoryAccessSize <= 0 || instruction.NativeMemoryAccess is not { Ordered: false } access
            || access.ByteCount != instruction.MemoryAccessSize) return false;
        var key = type switch
        {
            RuntimeClassTypeAnalysisContext => "Il2CppClass.size",
            RuntimeMethodInfoAnalysisContext => "MethodInfo.size",
            _ => null
        };
        return key != null && RuntimeLayoutContract.Get(type.AppContext) is { } layout
            && layout.TryGetOffset(key, out var size) && memory.Addend <= (long)size - access.ByteCount;
    }

    private static bool MayThrowOrReadExternalStorage(IOperand operand) => operand switch
    {
        ArrayAccess or ArrayLength or MemoryOperand => true,
        FieldReference field => field.Field == null || field.Field.IsStatic || field.Local.Type is not { IsValueType: true }
            || field.Local.Type is WrappedTypeAnalysisContext,
        AddressOf address => MayThrowOrReadExternalStorage(address.Target),
        _ => false,
    };
}
