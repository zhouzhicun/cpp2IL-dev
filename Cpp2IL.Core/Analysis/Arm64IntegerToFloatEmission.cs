using System;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>Exact integer/fixed-point conversion with one nearest-even rounding, independent of CLR intermediate FP precision.</summary>
internal static class Arm64IntegerToFloatEmission
{
    internal static void Emit(Instruction instruction, MethodDefinition method, Action<IOperand, TypeAnalysisContext> load)
    {
        if (instruction.Operands is not [_, TypeAnalysisContext target, var input, TypeAnalysisContext source, Immediate scale]
            || target.FullName is not ("System.Single" or "System.Double")
            || source.FullName is not ("System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64"))
            throw new InvalidOperationException("Invalid integer-to-float contract.");
        var wide = source.FullName is "System.Int64" or "System.UInt64";
        var signed = source.FullName is "System.Int32" or "System.Int64";
        if (scale.Value < 0 || scale.Value > (wide ? 64 : 32)) throw new InvalidOperationException("Invalid fixed-point scale.");
        var single = target.FullName == "System.Single";
        var fraction = single ? 23 : 52; var bias = single ? 127 : 1023;
        var body = method.CilMethodBody!; var il = body.Instructions; var types = method.DeclaringModule!.CorLibTypeFactory;
        CilLocalVariable U() { var l = new CilLocalVariable(types.UInt64); body.LocalVariables.Add(l); return l; }
        CilLocalVariable I() { var l = new CilLocalVariable(types.Int32); body.LocalVariables.Add(l); return l; }
        var magnitude = U(); var probe = U(); var sign = U(); var significand = U(); var remainder = U(); var half = U();
        var exponent = I(); var shift = I();
        var nonnegative = new CilInstruction(CilOpCodes.Nop); var count = new CilInstruction(CilOpCodes.Nop);
        var counted = new CilInstruction(CilOpCodes.Nop); var exact = new CilInstruction(CilOpCodes.Nop);
        var increment = new CilInstruction(CilOpCodes.Nop); var rounded = new CilInstruction(CilOpCodes.Nop);
        var pack = new CilInstruction(CilOpCodes.Nop); var zero = new CilInstruction(CilOpCodes.Nop); var end = new CilInstruction(CilOpCodes.Nop);
        void C(long n) => il.Add(CilOpCodes.Ldc_I8,n);
        void N(int n) => il.Add(CilOpCodes.Ldc_I4,n);
        void Get(CilLocalVariable l) => il.Add(CilOpCodes.Ldloc,l);
        void Set(CilLocalVariable l) => il.Add(CilOpCodes.Stloc,l);
        void B(CilOpCode code,CilInstruction label) => il.Add(code,new CilInstructionLabel(label));
        load(input,source);
        if (!wide) il.Add(signed ? CilOpCodes.Conv_I4 : CilOpCodes.Conv_U4);
        il.Add(signed ? CilOpCodes.Conv_I8 : CilOpCodes.Conv_U8); Set(magnitude);
        C(0); Set(sign);
        if (signed)
        {
            Get(magnitude); C(0); B(CilOpCodes.Bge,nonnegative);
            C(1); Set(sign); Get(magnitude); il.Add(CilOpCodes.Neg); Set(magnitude);
            il.Add(nonnegative);
        }
        Get(magnitude); B(CilOpCodes.Brfalse,zero);
        Get(magnitude); Set(probe); N(0); Set(exponent);
        il.Add(count); Get(probe); C(1); B(CilOpCodes.Ble_Un,counted);
        Get(probe); N(1); il.Add(CilOpCodes.Shr_Un); Set(probe);
        Get(exponent); N(1); il.Add(CilOpCodes.Add); Set(exponent); B(CilOpCodes.Br,count);
        il.Add(counted); Get(exponent); N(fraction); il.Add(CilOpCodes.Sub); Set(shift);
        Get(shift); N(0); B(CilOpCodes.Ble,exact);
        Get(magnitude); Get(shift); il.Add(CilOpCodes.Shr_Un); Set(significand);
        Get(magnitude); C(1); Get(shift); il.Add(CilOpCodes.Shl); C(1); il.Add(CilOpCodes.Sub); il.Add(CilOpCodes.And); Set(remainder);
        C(1); Get(shift); N(1); il.Add(CilOpCodes.Sub); il.Add(CilOpCodes.Shl); Set(half);
        Get(remainder); Get(half); B(CilOpCodes.Bgt_Un,increment);
        Get(remainder); Get(half); B(CilOpCodes.Bne_Un,rounded);
        Get(significand); C(1); il.Add(CilOpCodes.And); B(CilOpCodes.Brfalse,rounded);
        il.Add(increment); Get(significand); C(1); il.Add(CilOpCodes.Add); Set(significand);
        il.Add(rounded); Get(significand); C(1L << (fraction+1)); B(CilOpCodes.Bne_Un,pack);
        Get(significand); N(1); il.Add(CilOpCodes.Shr_Un); Set(significand);
        Get(exponent); N(1); il.Add(CilOpCodes.Add); Set(exponent); B(CilOpCodes.Br,pack);
        il.Add(exact); Get(magnitude); Get(shift); il.Add(CilOpCodes.Neg); il.Add(CilOpCodes.Shl); Set(significand);
        il.Add(pack);
        // For 32/64-bit integers and 0..width fractional bits, every nonzero result is normal in S and D.
        Get(sign); N(single ? 31 : 63); il.Add(CilOpCodes.Shl);
        Get(exponent); N(bias - (int)scale.Value); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Conv_U8); N(fraction); il.Add(CilOpCodes.Shl); il.Add(CilOpCodes.Or);
        Get(significand); C((1L << fraction)-1); il.Add(CilOpCodes.And); il.Add(CilOpCodes.Or); B(CilOpCodes.Br,end);
        il.Add(zero); C(0); il.Add(end);
        var bits = new CilLocalVariable(single ? types.UInt32 : types.UInt64); body.LocalVariables.Add(bits);
        if (single) il.Add(CilOpCodes.Conv_U4);
        Set(bits); il.Add(CilOpCodes.Ldloca,bits); il.Add(single ? CilOpCodes.Ldind_R4 : CilOpCodes.Ldind_R8);
    }
}
