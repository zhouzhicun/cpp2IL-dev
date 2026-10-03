using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

//Recovers IndirectCall (call reg) for delegate invoke back to actual calls on Invoke
public static class DelegateInvokeRecovery
{
    public static void Run(MethodAnalysisContext method)
    {


        var instructions = method.ControlFlowGraph!.Blocks.SelectMany(block => block.Instructions).ToList();

        // Il2CppObject is two pointers (klass, monitor), then method_ptr, then invoke_impl.
        var invokeImplOffset = (method.AppContext.Binary.is32Bit ? 4 : 8) * 3;

        foreach (var instruction in instructions)
        {
            if (instruction.OpCode != OpCode.IndirectCall)
                continue;

            LocalVariable? delegateLocal;
            if (GetInvokeImplField(instruction, instructions) is { } invokeImplField)
            {
                delegateLocal = invokeImplField.Local;
            }
            else
            {
                if (GetInvokeImplLoad(instruction, instructions) is not { } memory)
                    continue;

                if (memory.Addend != invokeImplOffset || memory.Index != null || memory.Scale != 0)
                    continue;

                delegateLocal = memory.Base as LocalVariable;
            }

            // the call's own receiver register (a phi of the delegates on a shared tail) is the delegate to invoke
            if (instruction.Operands.Count > 2 && instruction.Operands[2] is LocalVariable { Type.IsDelegate: true } receiver && !ReferenceEquals(receiver, delegateLocal))
                delegateLocal = receiver;

            if (delegateLocal?.Type is not { IsDelegate: true } delegateType)
            {
                Logging.Logger.VerboseNewline($"delegate invoke in {method.FullName}: receiver {delegateLocal} register {delegateLocal?.Register} field-owner {(GetInvokeImplField(instruction, instructions)?.Field.DeclaringType?.FullName ?? "-")} call {instruction}", "Delegate");
                Logging.Logger.VerboseNewline($"delegate invoke in {method.FullName}: receiver {delegateLocal} type {delegateLocal?.Type?.FullName} ({delegateLocal?.Type?.GetType().Name}) is not a delegate", "Delegate");
                continue;
            }

            // a generic delegate instance (Action<T>) keeps its methods on the generic definition
            var definitionMethods = delegateType is GenericInstanceTypeAnalysisContext { GenericType: { } genericDelegate } ? genericDelegate.Methods : delegateType.Methods;
            if (definitionMethods.FirstOrDefault(m => m.Name == "Invoke") is not { } invokeDefinition)
                continue;

            var invoke = delegateType is GenericInstanceTypeAnalysisContext { GenericArguments: { } delegateArguments }
                ? invokeDefinition.MakeConcreteGenericMethod(delegateArguments, [])
                : invokeDefinition;

            RewriteAsInvoke(method, instruction, delegateLocal, invoke);
        }
    }

    // The invoke_impl field once field resolution has named it, directly or through the local that loaded it
    private static FieldReference? GetInvokeImplField(Instruction call, List<Instruction> instructions)
    {
        if (call.Operands.Count == 0)
            return null;

        if (call.Operands[0] is FieldReference { Field.Name: "invoke_impl" } direct)
            return direct;

        if (call.Operands[0] is not LocalVariable target)
            return null;

        var definition = instructions.FirstOrDefault(i => ReferenceEquals(i.Destination, target));
        if (definition is { OpCode: OpCode.Move, Operands: [_, FieldReference { Field.Name: "invoke_impl" } loaded] })
            return loaded;

        // a shared tail (two delegates invoked through one epilogue) merges the invoke_impl loads in a phi
        if (definition is { OpCode: OpCode.Phi } phi && phi.Operands.Count > 1)
        {
            FieldReference? first = null;
            for (var i = 1; i < phi.Operands.Count; i++)
            {
                if (phi.Operands[i] is not LocalVariable input
                    || instructions.FirstOrDefault(x => ReferenceEquals(x.Destination, input)) is not { OpCode: OpCode.Move, Operands: [_, FieldReference { Field.Name: "invoke_impl" } inputLoad] })
                    return null;
                first ??= inputLoad;
            }

            return first;
        }

        return null;
    }

    // The address being called, whether it is still a separate load or has been inlined
    private static MemoryOperand? GetInvokeImplLoad(Instruction call, List<Instruction> instructions)
    {
        if (call.Operands.Count == 0)
            return null;

        if (call.Operands[0] is MemoryOperand folded)
            return folded;

        if (call.Operands[0] is not LocalVariable target)
            return null;

        var definition = instructions.FirstOrDefault(i => ReferenceEquals(i.Destination, target));

        return definition is { OpCode: OpCode.Move, Operands: [_, MemoryOperand loaded] } ? loaded : null;
    }

    private static void RewriteAsInvoke(MethodAnalysisContext method, Instruction call, LocalVariable delegateLocal, MethodAnalysisContext invoke)
    {
        if (invoke.AppContext.InstructionSet.CallingConventionResolver is not { } callingConventions
            || !callingConventions.HasRawArgumentLayout(call, invoke.AppContext, method.ParameterLocals))
        {
            Logging.Logger.VerboseNewline($"delegate invoke: raw argument layout not intact for {call}", "Delegate");
            return;
        }

        if (invoke.IsVoid)
            call.RemoveOperandAt(1);

        call.OpCode = invoke.IsVoid ? OpCode.CallVoid : OpCode.Call;
        call.SetOperand(0, invoke);

        // the receiver register holds invoke_impl_this rather than the delegate itself
        call.SetOperand(invoke.IsVoid ? 1 : 2, delegateLocal);

        RawHfaArgumentRecovery.Remap(method, call, invoke);
    }
}
