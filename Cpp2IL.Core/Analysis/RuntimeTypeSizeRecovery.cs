using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

internal static class RuntimeTypeSizeRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        var layout = RuntimeLayoutContract.Get(method.AppContext);
        if (layout == null) return false;
        var hasStackSize = layout.Offsets.TryGetValue("Il2CppClass.stack_slot_size", out var stackSize);
        var hasElementSize = layout.Offsets.TryGetValue("Il2CppClass.element_size", out var elementSize);
        if (!hasStackSize && !hasElementSize) return false;
        var changed = false;
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction is not { OpCode: OpCode.Move, MemoryAccessSize: 4,
                    NativeMemoryAccess: { ByteCount: 4, RegisterWidth: 32, Signed: false, Floating: false, Ordered: false },
                    Operands: [LocalVariable destination, MemoryOperand { Index: null, Scale: 0, Base: LocalVariable owner } memory] }
                || owner.Type is not RuntimeClassTypeAnalysisContext metadata) continue;
            TypeAnalysisContext? represented = null;
            if (hasStackSize && memory.Addend == stackSize)
                represented = metadata.RepresentedType;
            else if (hasElementSize && memory.Addend == elementSize
                && metadata.RepresentedType is SzArrayTypeAnalysisContext array)
                // Array element stride describes T, not the T[] object's reference size.
                // Keep it symbolic for open generics: T can be a value or a reference.
                represented = array.ElementType;
            if (represented == null) continue;
            instruction.SetOperand(1, new RuntimeTypeSize(represented));
            instruction.MemoryAccessSize = 0; instruction.NativeMemoryAccess = null; instruction.NativeMemoryLane = null;
            destination.Type = method.AppContext.SystemTypes.SystemUInt32Type;
            changed = true;
        }
        return changed;
    }
}
