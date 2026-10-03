using System;
using System.Collections.Generic;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Utils;

/// <summary>Protect one void call after evaluating its arguments; move a proven cleanup into finally.</summary>
internal static class CilCallFinally
{
    internal static bool TryApply(CilMethodBody body, IReadOnlyList<CilInstruction> callGroup,
        IReadOnlyList<CilInstruction> cleanup, TypeSignature? receiverType = null,
        Action<IReadOnlyList<CilInstruction>>? mapCleanup = null)
    {
        if (body.ExceptionHandlers.Count != 0 || callGroup.Count == 0 || cleanup.Count == 0) return false;
        var calls = callGroup.Where(i => i.OpCode == CilOpCodes.Call || i.OpCode == CilOpCodes.Callvirt).ToArray();
        if (calls.Length != 1 || calls[0].Operand is not IMethodDescriptor { Signature: { } signature } target
            || signature.ReturnType.ElementType != ElementType.Void
            || signature.SentinelParameterTypes.Count != 0 || signature.ExplicitThis) return false;
        var call = calls[0]; var instructions = body.Instructions;
        var first = Index(callGroup[0]); var last = Index(callGroup[^1]);
        var cleanFirst = Index(cleanup[0]);
        if (first < 0 || last - first + 1 != callGroup.Count || cleanFirst <= last
            || !callGroup.Select((i, n) => ReferenceEquals(instructions[first + n], i)).All(x => x)
            || cleanFirst + cleanup.Count > instructions.Count
            || !cleanup.Select((i, n) => ReferenceEquals(instructions[cleanFirst + n], i)).All(x => x)) return false;
        // Straight-line, individually balanced ISIL emission. No branch may enter its middle
        // or the old cleanup: those paths would bypass argument capture or execute cleanup twice.
        var interior = new HashSet<CilInstruction>(callGroup.Skip(1).Concat(cleanup),
            (IEqualityComparer<CilInstruction>)ReferenceEqualityComparer.Instance);
        foreach (var i in instructions)
        {
            if (i.Operand is ICilLabel label && (label is not CilInstructionLabel resolved || resolved.Instruction == null || interior.Contains(resolved.Instruction))) return false;
            if (i.Operand is IList<ICilLabel> labels && labels.Any(l => l is not CilInstructionLabel resolved || resolved.Instruction == null || interior.Contains(resolved.Instruction))) return false;
        }
        if (!Balanced(callGroup, body) || !Balanced(cleanup, body)
            || callGroup.SkipWhile(i => !ReferenceEquals(i, call)).Skip(1).Any(i => i.OpCode != CilOpCodes.Nop)) return false;
        var parameters = signature.InstantiateGenericTypes(GenericContext.FromMethod(target)).ParameterTypes.ToList();
        if (signature.HasThis)
        {
            // The analysis caller supplies the metadata-backed receiver type; do not guess
            // class/value-type encoding by resolving a possibly unavailable external assembly.
            if (receiverType == null || receiverType.IsValueType || receiverType.FullName != target.DeclaringType?.FullName) return false;
            parameters.Insert(0, receiverType);
        }
        // A byref-like/managed-pointer lifetime across a handler requires a separate proof.
        if (parameters.Any(t => t is ByReferenceTypeSignature || t.ElementType is
                ElementType.TypedByRef)) return false;
        var depth = 0;
        foreach (var i in callGroup.TakeWhile(i => !ReferenceEquals(i, call))) depth += i.GetStackPushCount() - i.GetStackPopCount(body);
        if (depth != parameters.Count) return false;

        var locals = parameters.Select(t => new CilLocalVariable(t)).ToArray();
        var prefix = locals.Reverse().Select(l => new CilInstruction(CilOpCodes.Stloc, l)).ToList();
        var loads = locals.Select(l => new CilInstruction(CilOpCodes.Ldloc, l)).ToList();
        var handler = cleanup.Select(i => new CilInstruction(i.OpCode, i.Operand)).ToList();
        handler.Add(new CilInstruction(CilOpCodes.Endfinally));
        var continuation = new CilInstruction(CilOpCodes.Nop);
        var leave = new CilInstruction(CilOpCodes.Leave, new CilInstructionLabel(continuation));
        var at = Index(call);
        foreach (var local in locals) body.LocalVariables.Add(local);
        foreach (var i in prefix.Concat(loads)) instructions.Insert(at++, i);
        at++; // original call, with the same source identity
        instructions.Insert(at++, leave);
        foreach (var i in handler) instructions.Insert(at++, i);
        instructions.Insert(at, continuation);
        foreach (var i in cleanup) { i.OpCode = CilOpCodes.Nop; i.Operand = null; }
        body.ExceptionHandlers.Add(new CilExceptionHandler
        {
            HandlerType = CilExceptionHandlerType.Finally,
            TryStart = new CilInstructionLabel(loads.FirstOrDefault() ?? call),
            TryEnd = new CilInstructionLabel(handler[0]),
            HandlerStart = new CilInstructionLabel(handler[0]),
            HandlerEnd = new CilInstructionLabel(continuation)
        });
        mapCleanup?.Invoke(handler);
        return true;

        int Index(CilInstruction wanted)
        {
            for (var n = 0; n < instructions.Count; n++) if (ReferenceEquals(instructions[n], wanted)) return n;
            return -1;
        }
    }

    private static bool Balanced(IReadOnlyList<CilInstruction> group, CilMethodBody body)
    {
        var depth = 0;
        foreach (var i in group)
        {
            if (i.OpCode.FlowControl is not (CilFlowControl.Next or CilFlowControl.Call)
                || i.OpCode == CilOpCodes.Jmp || i.OpCode == CilOpCodes.Calli) return false;
            var pop = i.GetStackPopCount(body); var push = i.GetStackPushCount();
            if (pop < 0 || push < 0 || depth < pop) return false;
            depth = depth - pop + push;
        }
        return depth == 0;
    }
}
