using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;

namespace Cpp2IL.Core.Analysis;

internal static class SignedDivisionEmission
{
    // ARM SDIV is total: division by zero yields zero; MIN/-1 yields MIN.
    // CIL div throws for both cases. Stack on entry is dividend, divisor.
    internal static void Emit(MethodDefinition method, bool wide)
    {
        var body = method.CilMethodBody!; var il = body.Instructions;
        var type = wide ? method.DeclaringModule!.CorLibTypeFactory.Int64 : method.DeclaringModule!.CorLibTypeFactory.Int32;
        var a = new CilLocalVariable(type); var b = new CilLocalVariable(type);
        body.LocalVariables.Add(a); body.LocalVariables.Add(b);
        il.Add(CilOpCodes.Stloc, b); il.Add(CilOpCodes.Stloc, a);
        var zero = new CilInstruction(CilOpCodes.Nop); var divide = new CilInstruction(CilOpCodes.Nop);
        var done = new CilInstruction(CilOpCodes.Nop);
        il.Add(CilOpCodes.Ldloc, b); il.Add(CilOpCodes.Brfalse, new CilInstructionLabel(zero));
        il.Add(CilOpCodes.Ldloc, a); Constant(wide ? long.MinValue : int.MinValue);
        il.Add(CilOpCodes.Bne_Un, new CilInstructionLabel(divide));
        il.Add(CilOpCodes.Ldloc, b); Constant(-1);
        il.Add(CilOpCodes.Bne_Un, new CilInstructionLabel(divide));
        Constant(wide ? long.MinValue : int.MinValue); il.Add(CilOpCodes.Br, new CilInstructionLabel(done));
        il.Add(divide); il.Add(CilOpCodes.Ldloc, a); il.Add(CilOpCodes.Ldloc, b); il.Add(CilOpCodes.Div);
        il.Add(CilOpCodes.Br, new CilInstructionLabel(done));
        il.Add(zero); Constant(0); il.Add(done);
        void Constant(long value) { if (wide) il.Add(CilOpCodes.Ldc_I8, value); else il.Add(CilOpCodes.Ldc_I4, (int)value); }
    }
}
