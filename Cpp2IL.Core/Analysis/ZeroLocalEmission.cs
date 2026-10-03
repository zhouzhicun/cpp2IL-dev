using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;

namespace Cpp2IL.Core.Analysis;

internal static class ZeroLocalEmission
{
    // A raw zero store must agree with the local signature chosen by the emitter, including its object fallback.
    // initobj represents all-zero storage without inventing an integer-to-reference conversion.
    public static void Emit(CilInstructionCollection instructions, CilLocalVariable local)
    {
        instructions.Add(CilOpCodes.Ldloca, local);
        instructions.Add(CilOpCodes.Initobj, local.VariableType.ToTypeDefOrRef());
    }
}
