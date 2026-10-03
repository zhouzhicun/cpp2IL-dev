using System;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// FMIN/FMAX/FMINNM/FMAXNM result bits for FPCR.DN/FZ/AH = 0. Integer classification
/// preserves NaN sign/payload and signaling-NaN priority without host FP arithmetic.
/// FPSR invalid-operation state and enabled FP traps are outside this value contract.
/// </summary>
internal static class Arm64FloatMinMaxEmission
{
    internal static void Emit(Instruction instruction, MethodDefinition method, Action<IOperand, TypeAnalysisContext> load)
    {
        if (instruction.Operands is not [_, TypeAnalysisContext type, var left, var right, Immediate { Value: >= 0 and <= 3 } mode]
            || type.FullName is not ("System.Single" or "System.Double"))
            throw new InvalidOperationException("Invalid ARM floating min/max contract.");
        var single = type.FullName == "System.Single";
        var minimum = (mode.Value & 1) == 0;
        var numberPreferred = (mode.Value & 2) != 0;
        var sign = single ? 0x80000000UL : 0x8000000000000000UL;
        var infinity = single ? 0x7F800000UL : 0x7FF0000000000000UL;
        var quiet = single ? 0x00400000UL : 0x0008000000000000UL;
        var fullMask = single ? uint.MaxValue : ulong.MaxValue;
        var body = method.CilMethodBody!; var il = body.Instructions;
        var types = method.DeclaringModule!.CorLibTypeFactory;
        CilLocalVariable U()
        { var local = new CilLocalVariable(types.UInt64); body.LocalVariables.Add(local); return local; }
        var a = U(); var b = U(); var absA = U(); var absB = U(); var keyA = U(); var keyB = U();
        void C(ulong value) => il.Add(CilOpCodes.Ldc_I8, unchecked((long)value));
        void Get(CilLocalVariable local) => il.Add(CilOpCodes.Ldloc, local);
        void Set(CilLocalVariable local) => il.Add(CilOpCodes.Stloc, local);
        void Branch(CilOpCode op, CilInstruction label) => il.Add(op, new CilInstructionLabel(label));
        var quietA = new CilInstruction(CilOpCodes.Nop); var quietB = new CilInstruction(CilOpCodes.Nop);
        var nanA = new CilInstruction(CilOpCodes.Nop); var nanB = new CilInstruction(CilOpCodes.Nop);
        var takeA = new CilInstruction(CilOpCodes.Nop); var takeB = new CilInstruction(CilOpCodes.Nop);
        var done = new CilInstruction(CilOpCodes.Nop);

        // Capture both inputs before any result write, including Vd == Vn/Vm.
        Capture(left, a, absA); Capture(right, b, absB);
        SignalingNaN(a, absA, quietA); SignalingNaN(b, absB, quietB);
        Get(absA); C(infinity); Branch(CilOpCodes.Bgt_Un, nanA);
        Get(absB); C(infinity); Branch(CilOpCodes.Bgt_Un, nanB);
        OrderedKey(a, keyA); OrderedKey(b, keyB);
        Get(keyA); Get(keyB); Branch(minimum ? CilOpCodes.Ble_Un : CilOpCodes.Bge_Un, takeA);
        Branch(CilOpCodes.Br, takeB);
        il.Add(nanA);
        if (numberPreferred)
        {
            Get(absB); C(infinity); Branch(CilOpCodes.Bgt_Un, takeA);
            Branch(CilOpCodes.Br, takeB);
        }
        else Branch(CilOpCodes.Br, takeA);
        il.Add(nanB); Branch(CilOpCodes.Br, numberPreferred ? takeA : takeB);
        il.Add(quietA); Get(a); C(quiet); il.Add(CilOpCodes.Or); Branch(CilOpCodes.Br, done);
        il.Add(quietB); Get(b); C(quiet); il.Add(CilOpCodes.Or); Branch(CilOpCodes.Br, done);
        il.Add(takeA); Get(a); Branch(CilOpCodes.Br, done);
        il.Add(takeB); Get(b); il.Add(done);
        var result = new CilLocalVariable(single ? types.UInt32 : types.UInt64); body.LocalVariables.Add(result);
        if (single) il.Add(CilOpCodes.Conv_U4);
        Set(result); il.Add(CilOpCodes.Ldloca, result); il.Add(single ? CilOpCodes.Ldind_R4 : CilOpCodes.Ldind_R8);

        void Capture(IOperand operand, CilLocalVariable bits, CilLocalVariable magnitude)
        {
            var fp = new CilLocalVariable(single ? types.Single : types.Double); body.LocalVariables.Add(fp);
            load(operand, type); Set(fp); il.Add(CilOpCodes.Ldloca, fp);
            il.Add(single ? CilOpCodes.Ldind_U4 : CilOpCodes.Ldind_I8);
            if (single) il.Add(CilOpCodes.Conv_U8);
            Set(bits); Get(bits); C(sign - 1); il.Add(CilOpCodes.And); Set(magnitude);
        }
        void SignalingNaN(CilLocalVariable bits, CilLocalVariable magnitude, CilInstruction target)
        {
            var next = new CilInstruction(CilOpCodes.Nop);
            Get(magnitude); C(infinity); Branch(CilOpCodes.Ble_Un, next);
            Get(bits); C(quiet); il.Add(CilOpCodes.And); Branch(CilOpCodes.Brfalse, target);
            il.Add(next);
        }
        void OrderedKey(CilLocalVariable bits, CilLocalVariable key)
        {
            var positive = new CilInstruction(CilOpCodes.Nop); var end = new CilInstruction(CilOpCodes.Nop);
            Get(bits); C(sign); il.Add(CilOpCodes.And); Branch(CilOpCodes.Brfalse, positive);
            Get(bits); C(fullMask); il.Add(CilOpCodes.Xor); Branch(CilOpCodes.Br, end);
            il.Add(positive); Get(bits); C(sign); il.Add(CilOpCodes.Or);
            il.Add(end); Set(key);
        }
    }
}
