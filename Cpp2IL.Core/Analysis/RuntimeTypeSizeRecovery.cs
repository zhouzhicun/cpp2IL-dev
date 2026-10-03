using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

internal static class RuntimeTypeSizeRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        var layout = RuntimeLayoutContract.Get(method.AppContext);
        if (layout?.Offsets.TryGetValue("Il2CppClass.stack_slot_size", out var offset) != true) return false;
        var changed = false;
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction is not { OpCode: OpCode.Move, MemoryAccessSize: 4,
                    NativeMemoryAccess: { ByteCount: 4, RegisterWidth: 32, Signed: false, Floating: false, Ordered: false },
                    Operands: [LocalVariable destination, MemoryOperand { Index: null, Scale: 0, Base: LocalVariable owner } memory] }
                || memory.Addend != offset || owner.Type is not RuntimeClassTypeAnalysisContext metadata) continue;
            instruction.SetOperand(1, new RuntimeTypeSize(metadata.RepresentedType));
            instruction.MemoryAccessSize = 0; instruction.NativeMemoryAccess = null; instruction.NativeMemoryLane = null;
            destination.Type = method.AppContext.SystemTypes.SystemUInt32Type;
            changed = true;
        }
        return changed;
    }
}
