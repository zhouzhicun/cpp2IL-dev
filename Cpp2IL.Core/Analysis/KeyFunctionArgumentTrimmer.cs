using System.Collections.Generic;
using Cpp2IL.Core.Il2CppApiFunctions;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// A call to a runtime function of unknown signature is lifted with every argument register as an operand. Once
/// the function is known to be one of the key functions, its real arity is known too, and the surplus registers
/// are stale reads that would otherwise keep unrelated values (a vtable lookup's temporaries, say) alive and block
/// the passes that want to delete them.
/// </summary>
public static class KeyFunctionArgumentTrimmer
{
    private static readonly Dictionary<string, int> Arity = new()
    {
        [nameof(BaseKeyFunctionAddresses.il2cpp_object_new)] = 1,
        [nameof(BaseKeyFunctionAddresses.il2cpp_vm_object_new)] = 1,
        [nameof(BaseKeyFunctionAddresses.il2cpp_codegen_object_new)] = 1,
        [nameof(BaseKeyFunctionAddresses.il2cpp_array_new_specific)] = 2,
        [nameof(BaseKeyFunctionAddresses.il2cpp_vm_array_new_specific)] = 2,
        [nameof(BaseKeyFunctionAddresses.SzArrayNew)] = 2,
        [nameof(BaseKeyFunctionAddresses.il2cpp_value_box)] = 2,
        [nameof(BaseKeyFunctionAddresses.il2cpp_vm_object_box)] = 2,
        [nameof(BaseKeyFunctionAddresses.il2cpp_object_unbox)] = 1,
        [nameof(BaseKeyFunctionAddresses.il2cpp_vm_object_unbox)] = 1,
        [nameof(BaseKeyFunctionAddresses.il2cpp_vm_object_is_inst)] = 2,
        [nameof(BaseKeyFunctionAddresses.il2cpp_codegen_object_is_inst)] = 2,
        [nameof(BaseKeyFunctionAddresses.il2cpp_runtime_class_init_export)] = 1,
        [nameof(BaseKeyFunctionAddresses.il2cpp_runtime_class_init_actual)] = 1,
        [nameof(BaseKeyFunctionAddresses.il2cpp_codegen_runtime_class_init)] = 1,
        [nameof(BaseKeyFunctionAddresses.il2cpp_codegen_initialize_method)] = 1,
        [nameof(BaseKeyFunctionAddresses.il2cpp_codegen_initialize_runtime_metadata)] = 1,
        [nameof(BaseKeyFunctionAddresses.il2cpp_codegen_initialize_runtime_metadata_inline)] = 1,
        [nameof(BaseKeyFunctionAddresses.il2cpp_vm_metadatacache_initializemethodmetadata)] = 1,
        [nameof(BaseKeyFunctionAddresses.il2cpp_raise_exception)] = 1,
        [nameof(BaseKeyFunctionAddresses.il2cpp_vm_exception_raise)] = 1,
        [nameof(BaseKeyFunctionAddresses.il2cpp_codegen_raise_exception)] = 1,
        [nameof(BaseKeyFunctionAddresses.il2cpp_string_new)] = 1,
        [nameof(BaseKeyFunctionAddresses.il2cpp_vm_string_new)] = 1,
        [nameof(BaseKeyFunctionAddresses.il2cpp_string_new_wrapper)] = 1,
        [nameof(BaseKeyFunctionAddresses.il2cpp_vm_string_newWrapper)] = 1,
        [nameof(BaseKeyFunctionAddresses.il2cpp_codegen_string_new_wrapper)] = 1,
        [nameof(BaseKeyFunctionAddresses.il2cpp_type_get_object)] = 1,
        [nameof(BaseKeyFunctionAddresses.il2cpp_vm_reflection_get_type_object)] = 1,
        [nameof(BaseKeyFunctionAddresses.il2cpp_resolve_icall)] = 1,
        [nameof(BaseKeyFunctionAddresses.InternalCalls_Resolve)] = 1,
        [nameof(BaseKeyFunctionAddresses.il2cpp_codegen_write_barrier)] = 2,
        [nameof(BaseKeyFunctionAddresses.il2cpp_codegen_memory_barrier)] = 0,
        [nameof(BaseKeyFunctionAddresses.il2cpp_codegen_null_check)] = 1,
        [nameof(BaseKeyFunctionAddresses.il2cpp_codegen_atomic_compare_exchange)] = 3,
    };

    public static void Run(MethodAnalysisContext method)
    {
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (!instruction.IsCall || instruction.Operands is not [StringLiteral { Value: var name }, ..] || !Arity.TryGetValue(name, out var arity))
                continue;

            var keep = (instruction.OpCode == OpCode.CallVoid ? 1 : 2) + arity;
            while (instruction.Operands.Count > keep)
                instruction.RemoveOperandAt(instruction.Operands.Count - 1);
            instruction.CallArgumentLayout = CallArgumentLayout.Signature;
        }
    }
}
