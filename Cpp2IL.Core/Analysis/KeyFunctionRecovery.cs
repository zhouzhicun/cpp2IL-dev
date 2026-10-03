using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Il2CppApiFunctions;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Maps calls to KeyFunctionAddresses to their underlying IL opcodes. E.g. il2cpp_codegen_object_new => newobj.
/// Eventually will include box/unbox/throw/etc
/// </summary>
public static class KeyFunctionRecovery
{
    //All of these have the same params in the same order so we treat them as equal.
    private static readonly HashSet<string> ObjectNewFunctions =
    [
        "il2cpp_object_new",
        "il2cpp_vm_object_new",
        "il2cpp_codegen_object_new",
    ];

    //These all take the exception to throw as their only real argument.
    private static readonly HashSet<string> RaiseExceptionFunctions =
    [
        nameof(BaseKeyFunctionAddresses.il2cpp_raise_exception),
        nameof(BaseKeyFunctionAddresses.il2cpp_vm_exception_raise),
        nameof(BaseKeyFunctionAddresses.il2cpp_codegen_raise_exception),
    ];

    //Both take the object and the class to test against.
    private static readonly HashSet<string> IsInstFunctions =
    [
        nameof(BaseKeyFunctionAddresses.il2cpp_vm_object_is_inst),
        nameof(BaseKeyFunctionAddresses.il2cpp_codegen_object_is_inst),
    ];
    //Both take the boxed object and return a pointer to its value.
    private static readonly HashSet<string> UnboxFunctions =
    [
        nameof(BaseKeyFunctionAddresses.il2cpp_object_unbox),
        nameof(BaseKeyFunctionAddresses.il2cpp_vm_object_unbox),
    ];
    //Both take the class to box as and a pointer to the value.
    private static readonly HashSet<string> BoxFunctions =
    [
        nameof(BaseKeyFunctionAddresses.il2cpp_value_box),
        nameof(BaseKeyFunctionAddresses.il2cpp_vm_object_box),
    ];

    public static void Run(MethodAnalysisContext method)
    {
        Patterns.MatchContext? typeTestContext = null;
        foreach (var instruction in method.ControlFlowGraph!.Blocks.SelectMany(block => block.Instructions))
        {
            if (instruction.NativeHelperSummary?.Kind == Utils.NativeHelperKind.AtomicCompareExchange)
            {
                RewriteCompareExchange(instruction, method);
                continue;
            }
            if (instruction.Operands is not [StringLiteral { Value: var keyFunction }, ..])
                continue;

            if (ObjectNewFunctions.Contains(keyFunction))
                RewriteObjectNew(instruction);
            else if(keyFunction==nameof(BaseKeyFunctionAddresses.il2cpp_codegen_memory_barrier))
            {
                var fence=method.DeclaringType?.DeclaringAssembly.GetTypeByFullName(IlGenerator.HelpersFullName)?.Methods
                    .FirstOrDefault(m=>m.Name=="NativeMemoryBarrier");
                if(fence!=null)
                {
                    instruction.OpCode=OpCode.CallVoid;
                    instruction.SetOperands(fence,new Immediate(15));
                    instruction.CallArgumentLayout=CallArgumentLayout.Signature;
                }
            }
            else if (keyFunction is nameof(BaseKeyFunctionAddresses.il2cpp_codegen_write_barrier) or nameof(BaseKeyFunctionAddresses.il2cpp_codegen_null_check))
                RemoveWriteBarrier(instruction);
            else if (RaiseExceptionFunctions.Contains(keyFunction))
                RewriteRaiseException(instruction);
            else if (BoxFunctions.Contains(keyFunction))
                RewriteBox(instruction);
            else if (IsInstFunctions.Contains(keyFunction))
                RewriteIsInst(instruction, method, ref typeTestContext);
            else if (keyFunction == nameof(BaseKeyFunctionAddresses.il2cpp_codegen_atomic_compare_exchange))
                RewriteCompareExchange(instruction, method);
            else if (UnboxFunctions.Contains(keyFunction))
                RewriteUnbox(instruction, method);
            else if (keyFunction == nameof(BaseKeyFunctionAddresses.il2cpp_vm_reflection_get_type_object))
                RewriteTypeObject(instruction);
            else if (keyFunction == nameof(BaseKeyFunctionAddresses.InternalCalls_Resolve))
                RewriteInternalCallResolve(instruction, method);
        }
    }

    private static void RemoveWriteBarrier(Instruction instruction)
    {
        instruction.OpCode = OpCode.Nop;
        instruction.SetOperands();
    }
    
    private static void RewriteRaiseException(Instruction instruction)
    {
        // A void call has no return value operand, so the exception is one slot earlier
        var exceptionIndex = instruction.OpCode == OpCode.CallVoid ? 1 : 2;

        if (!instruction.IsCall || instruction.Operands.Count <= exceptionIndex)
            return;

        var exception = instruction.Operands[exceptionIndex];

        instruction.OpCode = OpCode.Throw;
        instruction.SetOperands(exception);
    }

    private static void RewriteUnbox(Instruction instruction, MethodAnalysisContext method)
    {
        // function name, result (a pointer to the value), object. The value type comes from the isinst/castclass
        // that guards the unbox on the same object; the loads through the pointer then read the unboxed value.
        if (instruction.OpCode != OpCode.Call || instruction.Operands is not [_, LocalVariable pointer, LocalVariable boxed, ..])
            return;

        var instructions = method.ControlFlowGraph!.Instructions.ToList();
        var valueType = instructions
            .Where(i => i is { OpCode: OpCode.IsInst, Operands: [_, TypeAnalysisContext { IsValueType: true }, LocalVariable tested] } && ReferenceEquals(tested, boxed))
            .Select(i => (TypeAnalysisContext)i.Operands[1])
            .FirstOrDefault();

        if (valueType == null)
            return;

        RewriteUnboxAs(instruction, method, valueType);
    }

    /// <summary>Preserves the managed address returned by a native unbox helper for a known value type.</summary>
    internal static void RewriteUnboxAs(Instruction instruction, MethodAnalysisContext method, TypeAnalysisContext valueType)
    {
        if (instruction.OpCode != OpCode.Call || instruction.Operands is not [_, LocalVariable pointer, LocalVariable boxed, ..])
            return;

        // The native helper returns the address of the boxed storage. Preserve that
        // identity for aliases, nonzero field offsets and writes through the pointer.
        // A value snapshot at the helper call would observe the wrong time/storage.
        if (valueType.IsValueType && valueType is not GenericParameterTypeAnalysisContext)
        {
            pointer.Type = new ByRefTypeAnalysisContext(valueType);
            instruction.OpCode = OpCode.UnboxAddress;
            instruction.SetOperands(pointer, valueType, boxed);
            return;
        }

        var instructions = method.ControlFlowGraph!.Instructions.ToList();
        var value = new LocalVariable("unboxed", new Register(null, "UNBOXED"), valueType);

        instruction.OpCode = OpCode.Unbox;
        instruction.SetOperands(value, valueType, boxed);

        foreach (var load in instructions)
        {
            for (var i = 0; i < load.Operands.Count; i++)
            {
                if (load.Operands[i] is MemoryOperand { Index: null, Scale: 0, Addend: 0, Base: LocalVariable through } && ReferenceEquals(through, pointer))
                    load.SetOperand(i, value);
            }
        }
    }

    internal static void RewriteCompareExchange(Instruction instruction, MethodAnalysisContext method)
    {
        if (instruction.Operands.Count > 0 && instruction.Operands[0] is MethodAnalysisContext) return;
        if (instruction.OpCode != OpCode.Call || instruction.Operands is not [_, var result, var location, var value, var comparand, ..])
            return;
        if (instruction.NativeHelperSummary?.AtomicEffects is { } effects
            && (effects.LocationArgument != 0 || effects.ReplacementArgument != 1 || effects.ComparandArgument != 2
                || effects.Ordering != Utils.NativeAtomicOrdering.SequentiallyConsistent)) return;

        var index = Cpp2IL.Core.Model.MetadataQueryIndex.GetOrCreate(method.AppContext);
        // A static-storage pointer is also the address of its first field. This matters before
        // type propagation knows the native helper's byref signature.
        var storage = location switch
        {
            LocalVariable { Type: StaticFieldStorageTypeAnalysisContext statics } => statics.OwnerType,
            MemoryOperand { Index: null, Scale: 0, Base: LocalVariable { Type: RuntimeClassTypeAnalysisContext klass } } load
                when load.Addend == RuntimeLayoutContract.Offset(method.AppContext, "Il2CppClass.static_fields", method.AppContext.Binary.is32Bit ? 0x5C : 0xB8) => klass.RepresentedType,
            _ => null
        };
        if (storage != null && index.FindFieldAtOffset(storage, 0, true) is { } field)
            location = new AddressOf(new FieldReference(field, new LocalVariable("atomicStatic", new Register(null, "ATOMIC_STATIC")), 0));

        var element = location switch
        {
            AddressOf { Target: FieldReference fieldAddress } => fieldAddress.Field.FieldType,
            AddressOf { Target: LocalVariable addressed } => addressed.Type,
            LocalVariable { Type: ByRefTypeAnalysisContext byref } => byref.ElementType,
            _ => null
        };
        // Do not replace unknown native storage with an object& local: that would exchange a copy.
        // The next inference round may recover the field address and make this call provable.
        if (element == null || element is RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext)
            return;
        if(instruction.NativeHelperSummary?.AtomicAccessBytes is {} accessBytes)
        {
            var managedBytes=element.IsValueType ? TypeSizes.SizeAndAlignment(element,method.AppContext.Binary.PointerSizeBytes)?.Size
                : method.AppContext.Binary.PointerSizeBytes;
            if(managedBytes!=accessBytes) return;
        }
        var interlocked = index.FindType("System.Threading.Interlocked");
        MethodAnalysisContext? compareExchange;
        if (!element.IsValueType && element is not PointerTypeAnalysisContext and not ByRefTypeAnalysisContext)
        {
            var generic = interlocked?.Methods.FirstOrDefault(m => m.Name == "CompareExchange" && m.IsStatic && m.GenericParameters.Count == 1
                && m.Parameters.Count == 3 && m.Parameters[0].ParameterType is ByRefTypeAnalysisContext { ElementType: GenericParameterTypeAnalysisContext }
                && m.Parameters[1].ParameterType is GenericParameterTypeAnalysisContext && m.Parameters[2].ParameterType is GenericParameterTypeAnalysisContext);
            compareExchange = generic == null ? null : new ConcreteGenericMethodAnalysisContext(generic, [], [element]);
        }
        else
            compareExchange = interlocked?.Methods.FirstOrDefault(m => m.Name == "CompareExchange" && m.IsStatic && m.GenericParameters.Count == 0
                && m.Parameters.Count == 3 && m.Parameters[0].ParameterType is ByRefTypeAnalysisContext reference
                && reference.ElementType.FullName == element.FullName && m.Parameters[1].ParameterType.FullName == element.FullName
                && m.Parameters[2].ParameterType.FullName == element.FullName);
        if (compareExchange == null) return;
        instruction.SetOperands(compareExchange, result, location, value, comparand);
        instruction.CallArgumentLayout = CallArgumentLayout.Signature;
        if (result is LocalVariable resultLocal) resultLocal.Type = element;
    }

    private static void RewriteIsInst(Instruction instruction, MethodAnalysisContext method, ref Patterns.MatchContext? context)
    {
        // function name, result, object, class.
        if (instruction.OpCode != OpCode.Call || instruction.Operands is not [_, var result, var value, var klass, ..])
            return;

        // Missing metadata is not proof that an object satisfies the test. Leave
        // the call intact for a later type round (or an explicit diagnostic).
        // Even a runtime array-element class needs a proven covariance-store
        // pattern before its guard can be removed; the address alone is insufficient.
        if ((AsManagedType(klass) ?? ExactArrayElementType.Resolve(method, instruction, klass, context ??= new(method))) is not { } testedType)
        {
            ArrayElementIsInstRecovery.TryRewrite(method, instruction, klass, context ??= new(method));
            return;
        }
        instruction.OpCode = OpCode.IsInst;
        instruction.SetOperands(result, testedType, value);
        if (result is LocalVariable local)
            local.Type = Inference.TypeTestResultInferrer.ResultType(testedType);
    }

    /// <summary>
    /// The managed type an Il2CppClass* operand stands for: either the metadata usage itself or a local that was
    /// typed as holding it. Runtime-class wrappers are unwrapped to the type they represent.
    /// </summary>
    internal static TypeAnalysisContext? AsManagedType(IOperand operand) =>
        operand switch
        {
            RuntimeClassTypeAnalysisContext runtimeClass => runtimeClass.RepresentedType,
            TypeAnalysisContext type => type,
            LocalVariable { Type: RuntimeClassTypeAnalysisContext runtimeClassLocal } => runtimeClassLocal.RepresentedType,
            _ => null
        };
    private static void RewriteBox(Instruction instruction)
    {
        // function name, result, class, address of value.
        if (instruction.OpCode != OpCode.Call || instruction.Operands is not [_, var result, TypeAnalysisContext boxedType, var value, ..])
            return;

        instruction.OpCode = OpCode.Box;
        instruction.SetOperands(result, boxedType, value);
    }

    private static void RewriteTypeObject(Instruction instruction)
    {
        if (instruction.OpCode != OpCode.Call || instruction.Operands is not [_, var result, TypeAnalysisContext type, ..])
            return;

        instruction.OpCode = OpCode.Move;
        instruction.SetOperands(result, type);
    }

    private static void RewriteInternalCallResolve(Instruction instruction, MethodAnalysisContext method)
    {
        if (instruction.OpCode != OpCode.Call || instruction.Operands is not [_, var result, Immediate nameAddress, ..])
            return;

        if (ThrowHelperRecovery.ReadCStringAtVirtualAddress(method.AppContext, nameAddress.UnsignedValue, 256) is not { } name)
            return;

        if (ResolveInternalCallName(method.AppContext, name) is not { DeclaringType.DeclaringAssembly: { } assembly } resolved)
            return;

        var pointer = new RuntimeMethodInfoAnalysisContext(resolved, assembly);

        instruction.OpCode = OpCode.Move;
        instruction.SetOperands(result, pointer);

        RewriteCachedPointerLoads(method, result, pointer);
    }

    private static void RewriteCachedPointerLoads(MethodAnalysisContext method, IOperand result, RuntimeMethodInfoAnalysisContext pointer)
    {
        var cache = method.ControlFlowGraph!.Instructions
            .Where(i => i is { OpCode: OpCode.Move, Operands: [MemoryOperand { IsConstant: true }, _] })
            .Where(i => ReferenceEquals(i.Operands[1], result))
            .Select(i => ((MemoryOperand)i.Operands[0]).Addend)
            .Distinct()
            .ToList();

        if (cache.Count != 1)
            return;

        foreach (var instruction in method.ControlFlowGraph.Instructions)
        {
            if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable destination, MemoryOperand { IsConstant: true } load] }
                && load.Addend == cache[0])
                instruction.SetOperands(destination, pointer);
        }
    }

    internal static MethodAnalysisContext? ResolveInternalCallName(ApplicationAnalysisContext appContext, string name)
    {
        var separator = name.IndexOf("::", StringComparison.Ordinal);

        if (separator < 0)
            return null;

        var typeName = name[..separator];
        var signature = name[(separator + 2)..];
        var parenthesis = signature.IndexOf('(');
        var methodName = parenthesis < 0 ? signature : signature[..parenthesis];

        if (appContext.LibCpp2IlContext.ReflectionCache.GetTypeByFullName(typeName) is not { } typeDefinition
            || appContext.ResolveContextForType(typeDefinition) is not { } type)
            return null;

        var candidates = type.Methods.Where(m => m.Name == methodName).ToList();

        if (candidates.Count <= 1)
            return candidates.FirstOrDefault();

        // Overloaded, so fall back on the parameter list in the name
        var parameters = parenthesis < 0 ? "" : signature[(parenthesis + 1)..].TrimEnd(')');
        var count = parameters.Length == 0 ? 0 : parameters.Split(',').Length;

        var byParameterCount = candidates.Where(m => m.Parameters.Count == count).ToList();

        return byParameterCount.Count == 1 ? byParameterCount[0] : null;
    }

    private static void RewriteObjectNew(Instruction instruction)
    {
        // Needs the function name, the result, and the class argument.
        if (instruction.OpCode != OpCode.Call || instruction.Operands.Count < 3)
            return;

        var result = instruction.Operands[1];
        var klass = instruction.Operands[2];

        instruction.OpCode = OpCode.Newobj;
        instruction.SetOperands(result, klass);
    }
}
