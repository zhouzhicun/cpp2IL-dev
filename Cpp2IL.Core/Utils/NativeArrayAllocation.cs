using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Utils;

/// <summary>The result is the array class supplied in argument zero, not the allocator's native void* ABI.</summary>
internal static class NativeArrayAllocation
{
    internal static bool IsAllocatorName(string? name) =>
        name is "SzArrayNew" or "il2cpp_vm_array_new_specific" or "il2cpp_array_new_specific";

    internal static bool IsAllocator(ApplicationAnalysisContext app, ulong? address, string? name)
    {
        if (IsAllocatorName(name)) return true;
        if (address is not > 0) return false;
        var functions = app.GetOrCreateKeyFunctionAddresses();
        var canonical = functions.CanonicalAddress(address.Value);
        return canonical != 0 && (canonical == functions.SzArrayNew || canonical == functions.il2cpp_array_new_specific
            || canonical == functions.il2cpp_vm_array_new_specific);
    }

    internal static SzArrayTypeAnalysisContext? ResultType(Instruction call)
    {
        if (call.OpCode is not (OpCode.Call or OpCode.IndirectCall) || call.Operands.Count < 4
            || call.Operands[1] is not LocalVariable
            || !(call.ResultIsArrayClassArgument || IsAllocatorName(call.ResolvedCallName)
                || call.Operands[0] is StringLiteral name && IsAllocatorName(name.Value))) return null;
        var type = call.Operands[2] switch
        {
            RuntimeClassTypeAnalysisContext c => c.RepresentedType,
            TypeAnalysisContext t => t,
            LocalVariable { Type: RuntimeClassTypeAnalysisContext c } => c.RepresentedType,
            MemoryOperand { Index: null, Scale: 0, Addend: 0, Base: LocalVariable { Type: RuntimeClassTypeAnalysisContext c } } => c.RepresentedType,
            _ => null
        };
        return type as SzArrayTypeAnalysisContext;
    }
}
