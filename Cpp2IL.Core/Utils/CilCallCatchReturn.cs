using System;
using System.Collections.Generic;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Utils;

/// <summary>Protect independently proved calls; on a matching exception return the
/// proved default value. Arguments stay outside try and normal results survive in locals.</summary>
internal static class CilCallCatchReturn
{
    internal sealed record CallGroup(IReadOnlyList<CilInstruction> Instructions, TypeSignature? ReceiverType);

    internal static bool TryApply(CilMethodBody body, IReadOnlyList<CilInstruction> group, ITypeDefOrRef catchType,
        TypeSignature? receiverType = null, Action<IReadOnlyList<CilInstruction>, IReadOnlyList<CilInstruction>>? map = null)
        => TryApplyMany(body, [new(group, receiverType)], catchType, CatchReturnKind.Void,
            (_, normal, handler) => map?.Invoke(normal, handler));

    internal static bool TryApplyMany(CilMethodBody body, IReadOnlyList<CallGroup> groups, ITypeDefOrRef catchType,
        CatchReturnKind returnKind,
        Action<int, IReadOnlyList<CilInstruction>, IReadOnlyList<CilInstruction>>? map = null)
    {
        if (groups.Count == 0 || body.ExceptionHandlers.Count != 0 || !ReturnMatches(body, returnKind)) return false;
        var members = new HashSet<CilInstruction>(ReferenceEqualityComparer.Instance);
        var commits = new List<Action>();
        for (var n = 0; n < groups.Count; n++)
        {
            var index = n; var group = groups[n];
            if (group.Instructions.Any(i => !members.Add(i)) || !Prepare(body, group.Instructions, catchType,
                    group.ReceiverType, returnKind, (normal, handler) => map?.Invoke(index, normal, handler), out var commit)) return false;
            commits.Add(commit!);
        }
        // All scopes and stack entries were checked against the unmodified method.
        // No early successful call may leave a partial catch when a later one fails.
        foreach (var commit in commits) commit();
        return true;
    }

    private static bool ReturnMatches(CilMethodBody body, CatchReturnKind kind)
    {
        var type = body.Owner?.Signature?.ReturnType;
        return type != null && kind switch
        {
            CatchReturnKind.Void => type.ElementType == ElementType.Void,
            CatchReturnKind.Reference => type.ElementType is ElementType.Class or ElementType.Object or ElementType.String
                or ElementType.SzArray or ElementType.Array || type is GenericInstanceTypeSignature { IsValueType: false },
            CatchReturnKind.Int32 => type.ElementType is ElementType.Boolean or ElementType.Char or ElementType.I1 or ElementType.U1
                or ElementType.I2 or ElementType.U2 or ElementType.I4 or ElementType.U4,
            CatchReturnKind.Int64 => type.ElementType is ElementType.I8 or ElementType.U8,
            CatchReturnKind.Float32 => type.ElementType == ElementType.R4,
            CatchReturnKind.Float64 => type.ElementType == ElementType.R8,
            _ => false
        };
    }

    private static bool Prepare(CilMethodBody body, IReadOnlyList<CilInstruction> group, ITypeDefOrRef catchType,
        TypeSignature? receiverType, CatchReturnKind returnKind,
        Action<IReadOnlyList<CilInstruction>, IReadOnlyList<CilInstruction>>? map, out Action? commit)
    {
        commit = null;
        if (body.ExceptionHandlers.Count != 0
            || group.Count == 0 || catchType == null) return false;
        var code = body.Instructions.ToArray();
        var indices = new Dictionary<CilInstruction, int>(ReferenceEqualityComparer.Instance);
        for (var n = 0; n < code.Length; n++) if (!indices.TryAdd(code[n], n)) return false;
        if (!indices.TryGetValue(group[0], out var first) || first + group.Count >= code.Length
            || group.Where((i, n) => !ReferenceEquals(i, code[first + n])).Any()
            || !CheckedStack()) return false;
        var calls = group.Where(i => i.OpCode == CilOpCodes.Call || i.OpCode == CilOpCodes.Callvirt).ToArray();
        if (calls.Length != 1 || calls[0].Operand is not IMethodDescriptor { Signature: { } signature } target
            || signature.SentinelParameterTypes.Count != 0 || signature.ExplicitThis
            || signature.ReturnType is ByReferenceTypeSignature || signature.ReturnType.ElementType == ElementType.TypedByRef) return false;
        var call = calls[0];
        // Result materialization must not introduce another observable operation in try.
        if (group.SkipWhile(i => !ReferenceEquals(i, call)).Skip(1).Any(i => i.OpCode.Code is not
                (CilCode.Nop or CilCode.Pop or CilCode.Stloc or CilCode.Stloc_S or CilCode.Stloc_0 or CilCode.Stloc_1 or CilCode.Stloc_2 or CilCode.Stloc_3))
            || group.Any(i => i.OpCode.OpCodeType == CilOpCodeType.Prefix)) return false;
        var interior = group.Skip(1).ToHashSet(ReferenceEqualityComparer.Instance);
        foreach (var i in code)
        {
            if (i.Operand is ICilLabel label && !Valid(label)) return false;
            if (i.Operand is IList<ICilLabel> labels && labels.Any(l => !Valid(l))) return false;
        }
        var parameters = signature.InstantiateGenericTypes(GenericContext.FromMethod(target)).ParameterTypes.ToList();
        if (signature.HasThis)
        {
            if (receiverType == null || receiverType.IsValueType || receiverType.FullName != target.DeclaringType?.FullName) return false;
            parameters.Insert(0, receiverType);
        }
        if (parameters.Any(t => t is ByReferenceTypeSignature || t.ElementType is ElementType.TypedByRef)) return false;
        var depth = group.TakeWhile(i => !ReferenceEquals(i, call)).Sum(i => i.GetStackPushCount() - i.GetStackPopCount(body));
        if (depth != parameters.Count || code[^1].OpCode.FlowControl is not (CilFlowControl.Return or CilFlowControl.Throw or CilFlowControl.Branch)) return false;

        var locals = parameters.Select(t => new CilLocalVariable(t)).ToArray();
        var entryGate = new CilInstruction(CilOpCodes.Nop);
        var stores = locals.Reverse().Select(l => new CilInstruction(CilOpCodes.Stloc, l)).ToArray();
        var loads = locals.Select(l => new CilInstruction(CilOpCodes.Ldloc, l)).ToArray();
        var continuation = new CilInstruction(CilOpCodes.Nop);
        var returnCode = new List<CilInstruction>();
        switch (returnKind)
        {
            case CatchReturnKind.Reference: returnCode.Add(new(CilOpCodes.Ldnull)); break;
            case CatchReturnKind.Int32: returnCode.Add(new(CilOpCodes.Ldc_I4_0)); break;
            case CatchReturnKind.Int64: returnCode.Add(new(CilOpCodes.Ldc_I8, 0L)); break;
            case CatchReturnKind.Float32: returnCode.Add(new(CilOpCodes.Ldc_R4, 0f)); break;
            case CatchReturnKind.Float64: returnCode.Add(new(CilOpCodes.Ldc_R8, 0d)); break;
        }
        returnCode.Add(new(CilOpCodes.Ret));
        var exit = returnCode[0];
        var handler = new[] { new CilInstruction(CilOpCodes.Pop), new CilInstruction(CilOpCodes.Leave, new CilInstructionLabel(exit)) };
        var leave = new CilInstruction(CilOpCodes.Leave, new CilInstructionLabel(continuation));
        commit = () =>
        {
            var instructions = body.Instructions;
            foreach (var local in locals) body.LocalVariables.Add(local);
            var at = Enumerable.Range(0, instructions.Count).Single(n => ReferenceEquals(instructions[n], call));
            // With zero arguments the original call may itself be an ordinary branch
            // target. Redirect that entry outside try, then enter the region by fallthrough.
            foreach (var instruction in code)
            {
                if (instruction.Operand is CilInstructionLabel label && ReferenceEquals(label.Instruction, call))
                    instruction.Operand = new CilInstructionLabel(entryGate);
                else if (instruction.Operand is IList<ICilLabel> labels)
                    for (var n = 0; n < labels.Count; n++)
                        if (labels[n] is CilInstructionLabel item && ReferenceEquals(item.Instruction, call))
                            labels[n] = new CilInstructionLabel(entryGate);
            }
            foreach (var i in new[] { entryGate }.Concat(stores).Concat(loads)) instructions.Insert(at++, i);
            at = Enumerable.Range(0, instructions.Count).Single(n => ReferenceEquals(instructions[n], group[^1])) + 1;
            foreach (var i in new[] { leave }.Concat(handler).Append(continuation)) instructions.Insert(at++, i);
            instructions.AddRange(returnCode);
            body.ExceptionHandlers.Add(new CilExceptionHandler
            {
                HandlerType = CilExceptionHandlerType.Exception, ExceptionType = catchType,
                TryStart = new CilInstructionLabel(loads.FirstOrDefault() ?? call), TryEnd = new CilInstructionLabel(handler[0]),
                HandlerStart = new CilInstructionLabel(handler[0]), HandlerEnd = new CilInstructionLabel(continuation)
            });
            map?.Invoke(new[] { entryGate }.Concat(stores).Concat(loads).Append(leave).Append(continuation).ToArray(), handler.Concat(returnCode).ToArray());
        };
        return true;

        bool Valid(ICilLabel label) => label is CilInstructionLabel { Instruction: { } destination }
            && indices.ContainsKey(destination) && !interior.Contains(destination);
        bool CheckedStack()
        {
            try { return CilCallFinally.HasEmptyEntryStack(body, group[0]) && CilCallFinally.Balanced(group, body); }
            catch (Exception error) when (error is ArgumentException or InvalidOperationException or NotSupportedException) { return false; }
        }
    }
}
