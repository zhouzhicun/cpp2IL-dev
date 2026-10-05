using System.Collections.Generic;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils.AsmResolver;
using Disarm;

namespace Cpp2IL.Core.Utils;

internal static class Arm64CallCatchReturn
{
    internal static bool Apply(MethodAnalysisContext method, MethodDefinition definition,
        Dictionary<Instruction, List<CilInstruction>> generated)
    {
        if (Arm64TypedCatch.FindReturning(method) is not { } proof) return false;
        var nativeCalls = Disassembler.Disassemble(method.RawBytes.ToArray(), method.UnderlyingPointer, new(true, true, false))
            .Where(i => i.Address >= proof.ProtectedStart && i.Address < proof.ProtectedEnd
                && i.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR).Select(i => i.Address).ToHashSet();
        var calls = generated.Keys.Where(i => i.Address >= proof.ProtectedStart && i.Address < proof.ProtectedEnd && i.IsCall)
            .OrderBy(i => i.Address).ToArray();
        if (calls.Length == 0 || calls.Length != nativeCalls.Count || !nativeCalls.SetEquals(calls.Select(i => i.Address))
            || calls.Any(i => i.Operands[0] is not MethodAnalysisContext)) return false;
        var groups = calls.Select(i => new CilCallCatchReturn.CallGroup(generated[i],
            ((MethodAnalysisContext)i.Operands[0]).IsStatic ? null : ((MethodAnalysisContext)i.Operands[0]).DeclaringType?.ToTypeSignature())).ToArray();
        if (CilCallCatchReturn.TryApplyMany(definition.CilMethodBody!, groups, proof.CatchType.ToTypeSignature().ToTypeDefOrRef(),
            proof.ReturnKind, (index, normal, handler) =>
            {
                generated[calls[index]].AddRange(normal);
                generated.Add(new Instruction(-1, OpCode.Nop) { Address = proof.HandlerStart }, handler.ToList());
            }))
        {
            method.PutExtraData("NativeCallCatchReturnProof", proof);
            return true;
        }
        return false;
    }
}
