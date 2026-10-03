using System;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

internal static class Arm64FloatRoundEmission
{
    internal static void Emit(Instruction instruction, MethodDefinition method, Action<IOperand, TypeAnalysisContext> load)
    {
        if (instruction.Operands is not [_, TypeAnalysisContext target, var input, TypeAnalysisContext source, Immediate { Value: >=0 and <=4 } mode]
            || target.FullName != source.FullName || target.FullName is not ("System.Single" or "System.Double"))
            throw new InvalidOperationException("Invalid explicit floating rounding contract.");
        var il = method.CilMethodBody!.Instructions; var t = method.DeclaringModule!.CorLibTypeFactory;
        load(input,source); il.Add(CilOpCodes.Conv_R8);
        var signature = MethodSignature.CreateStatic(t.Double,[t.Double]);
        if (mode.Value == 4)
        {
            il.Add(CilOpCodes.Ldc_I4_1);
            signature = MethodSignature.CreateStatic(t.Double,[t.Double,
                new TypeDefOrRefSignature(t.CorLibScope.CreateTypeReference("System","MidpointRounding"),true)]);
        }
        var name = mode.Value switch {0=>"Truncate",1=>"Floor",2=>"Ceiling",_=>"Round"};
        il.Add(CilOpCodes.Call,t.CorLibScope.CreateTypeReference("System","Math").CreateMemberReference(name,signature));
        if (target.FullName == "System.Single") il.Add(CilOpCodes.Conv_R4);
    }
}
