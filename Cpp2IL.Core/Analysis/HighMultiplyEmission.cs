using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;

namespace Cpp2IL.Core.Analysis;

internal static class HighMultiplyEmission
{
    // Stack: a,b. Four 32x32 products retain all carries without requiring Int128 in the target corlib.
    internal static void Emit(MethodDefinition method, bool signed)
    {
        var body = method.CilMethodBody!; var il = body.Instructions;
        CilLocalVariable Local() { var l = new CilLocalVariable(method.DeclaringModule!.CorLibTypeFactory.UInt64); body.LocalVariables.Add(l); return l; }
        var a = Local(); var b = Local(); var t = Local(); var w = Local(); var high = Local();
        il.Add(CilOpCodes.Stloc, b); il.Add(CilOpCodes.Stloc, a);
        // t = a.low*b.low; w = a.high*b.low + (t>>32)
        Half(a, false); Half(b, false); il.Add(CilOpCodes.Mul); il.Add(CilOpCodes.Stloc, t);
        Half(a, true); Half(b, false); il.Add(CilOpCodes.Mul); Half(t, true); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stloc, w);
        // t = a.low*b.high + w.low; hi = a.high*b.high + w.high + t.high
        Half(a, false); Half(b, true); il.Add(CilOpCodes.Mul); Half(w, false); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stloc, t);
        Half(a, true); Half(b, true); il.Add(CilOpCodes.Mul); Half(w, true); il.Add(CilOpCodes.Add); Half(t, true); il.Add(CilOpCodes.Add);
        if (signed)
        {
            il.Add(CilOpCodes.Stloc, high); il.Add(CilOpCodes.Ldloc, high);
            il.Add(CilOpCodes.Ldloc, a); il.Add(CilOpCodes.Ldc_I4, 63); il.Add(CilOpCodes.Shr);
            il.Add(CilOpCodes.Ldloc, b); il.Add(CilOpCodes.And); il.Add(CilOpCodes.Sub);
            il.Add(CilOpCodes.Ldloc, b); il.Add(CilOpCodes.Ldc_I4, 63); il.Add(CilOpCodes.Shr);
            il.Add(CilOpCodes.Ldloc, a); il.Add(CilOpCodes.And); il.Add(CilOpCodes.Sub);
        }
        void Half(CilLocalVariable value, bool upper)
        {
            il.Add(CilOpCodes.Ldloc, value);
            if (upper) { il.Add(CilOpCodes.Ldc_I4, 32); il.Add(CilOpCodes.Shr_Un); }
            else { il.Add(CilOpCodes.Ldc_I8, 0xFFFFFFFFL); il.Add(CilOpCodes.And); }
        }
    }
}
