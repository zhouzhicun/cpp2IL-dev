using System;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>ARM FP conversion value semantics under the default managed FP environment.</summary>
internal static class Arm64FloatToIntegerEmission
{
    internal static void Emit(Instruction instruction, MethodDefinition method, Action<IOperand, TypeAnalysisContext> load)
    {
        if (instruction.Operands is not [_, TypeAnalysisContext target, var input, TypeAnalysisContext source,
                Immediate { Value: >= 0 and <= 4 } mode, Immediate { Value: >= 0 and <= 64 } scale]
            || source.FullName is not ("System.Single" or "System.Double")
            || target.FullName is not ("System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64"))
            throw new InvalidOperationException("Invalid ARM FP conversion contract.");
        var wide = target.FullName is "System.Int64" or "System.UInt64";
        var unsigned = target.FullName is "System.UInt32" or "System.UInt64";
        var body = method.CilMethodBody!; var il = body.Instructions;
        var corlib = method.DeclaringModule!.CorLibTypeFactory;
        var value = new CilLocalVariable(corlib.Double); body.LocalVariables.Add(value);
        load(input, source); il.Add(CilOpCodes.Conv_R8);
        if (scale.Value != 0) { il.Add(CilOpCodes.Ldc_R8, Math.Pow(2, scale.Value)); il.Add(CilOpCodes.Mul); }
        var name = mode.Value switch { 0 => "Truncate", 1 => "Floor", 2 => "Ceiling", _ => "Round" };
        var math = corlib.CorLibScope.CreateTypeReference("System", "Math");
        var signature = MethodSignature.CreateStatic(corlib.Double, [corlib.Double]);
        if (mode.Value == 4)
        {
            il.Add(CilOpCodes.Ldc_I4_1); // MidpointRounding.AwayFromZero
            signature = MethodSignature.CreateStatic(corlib.Double, [corlib.Double,
                new TypeDefOrRefSignature(corlib.CorLibScope.CreateTypeReference("System", "MidpointRounding"), true)]);
        }
        il.Add(CilOpCodes.Call, math.CreateMemberReference(name, signature)); il.Add(CilOpCodes.Stloc, value);
        var nan = new CilInstruction(CilOpCodes.Nop); var lower = new CilInstruction(CilOpCodes.Nop);
        var upper = new CilInstruction(CilOpCodes.Nop); var end = new CilInstruction(CilOpCodes.Nop);
        // ARM maps NaN to zero and saturates overflows. CIL unchecked conversions alone
        // have runtime-dependent exceptional behavior, so bound the finite conversion explicitly.
        il.Add(CilOpCodes.Ldloc, value); il.Add(CilOpCodes.Ldloc, value); il.Add(CilOpCodes.Ceq);
        il.Add(CilOpCodes.Brfalse, new CilInstructionLabel(nan));
        var magnitudeBits = (wide ? 64 : 32) - (unsigned ? 0 : 1);
        il.Add(CilOpCodes.Ldloc, value); il.Add(CilOpCodes.Ldc_R8, Math.Pow(2, magnitudeBits));
        il.Add(CilOpCodes.Bge, new CilInstructionLabel(upper));
        il.Add(CilOpCodes.Ldloc, value); il.Add(CilOpCodes.Ldc_R8, unsigned ? 0d : -Math.Pow(2, magnitudeBits));
        il.Add(CilOpCodes.Ble, new CilInstructionLabel(lower));
        il.Add(CilOpCodes.Ldloc, value);
        il.Add(wide ? unsigned ? CilOpCodes.Conv_U8 : CilOpCodes.Conv_I8 : unsigned ? CilOpCodes.Conv_U4 : CilOpCodes.Conv_I4);
        il.Add(CilOpCodes.Br, new CilInstructionLabel(end));
        il.Add(upper);
        Constant(unsigned ? -1L : wide ? long.MaxValue : int.MaxValue);
        il.Add(CilOpCodes.Br, new CilInstructionLabel(end));
        il.Add(lower);
        Constant(unsigned ? 0 : wide ? long.MinValue : int.MinValue);
        il.Add(CilOpCodes.Br, new CilInstructionLabel(end));
        il.Add(nan); Constant(0); il.Add(end);
        void Constant(long bits)
        { if (wide) il.Add(CilOpCodes.Ldc_I8, bits); else il.Add(CilOpCodes.Ldc_I4, unchecked((int)bits)); }
    }
}
