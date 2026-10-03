using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;

namespace Cpp2IL.Core.Analysis;

internal static class UnsignedDivisionEmission
{
    // Stack on entry: dividend, divisor. ARM UDIV yields zero for divisor=0; IL div.un would throw.
    public static void Emit(CilInstructionCollection il, bool wide)
    {
        var divide = new CilInstruction(CilOpCodes.Div_Un);
        var done = new CilInstruction(CilOpCodes.Nop);
        il.Add(CilOpCodes.Dup);
        il.Add(CilOpCodes.Brtrue, new CilInstructionLabel(divide));
        il.Add(CilOpCodes.Pop);
        il.Add(CilOpCodes.Pop);
        if (wide) il.Add(CilOpCodes.Ldc_I8, 0L);
        else il.Add(CilOpCodes.Ldc_I4_0);
        il.Add(CilOpCodes.Br, new CilInstructionLabel(done));
        il.Add(divide);
        il.Add(done);
    }
}
