using System;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

internal static class BitCastEmission
{
    public static void Emit(Instruction instruction, MethodDefinition method, Action<IOperand, TypeAnalysisContext> load)
    {
        var target = (TypeAnalysisContext)instruction.Operands[1];
        var source = (TypeAnalysisContext)instruction.Operands[3];
        var factory = method.DeclaringModule!.CorLibTypeFactory;
        var (name, from, to) = (source.FullName, target.FullName) switch
        {
            ("System.Single", "System.Int32" or "System.UInt32") => ("SingleToInt32Bits", factory.Single, factory.Int32),
            ("System.Double", "System.Int64" or "System.UInt64") => ("DoubleToInt64Bits", factory.Double, factory.Int64),
            ("System.Int32" or "System.UInt32", "System.Single") => ("Int32BitsToSingle", factory.Int32, factory.Single),
            ("System.Int64" or "System.UInt64", "System.Double") => ("Int64BitsToDouble", factory.Int64, factory.Double),
            _ => throw new InvalidOperationException("Unsupported scalar bit reinterpretation."),
        };
        load(instruction.Operands[2], source);
        // Constant intrinsic folding on the tested CLR quiets signaling NaNs. An equal-width
        // read of integer storage preserves the original representation, including those bits.
        if (instruction.Operands[2] is Immediate && ScalarBitcastEmission.TryEmit(method, source, target)) return;
        var conversion = factory.CorLibScope.CreateTypeReference("System", "BitConverter")
            .CreateMemberReference(name, MethodSignature.CreateStatic(to, [from]));
        method.CilMethodBody!.Instructions.Add(CilOpCodes.Call, conversion);
    }
}
