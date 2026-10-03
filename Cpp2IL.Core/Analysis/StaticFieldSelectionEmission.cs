using System;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils.AsmResolver;

namespace Cpp2IL.Core.Analysis;

internal static class StaticFieldSelectionEmission
{
    internal static void Emit(Instruction instruction, MethodDefinition method, Action<IOperand, TypeAnalysisContext> load)
    {
        if (instruction.Operands is not [_, var index, StaticFieldChoices { Cases.Count: > 0 } choices])
            throw new InvalidOperationException("Missing exhaustive static field selection proof.");
        var body = method.CilMethodBody!; var il = body.Instructions;
        var captured = new CilLocalVariable(method.DeclaringModule!.CorLibTypeFactory.Int64);
        body.LocalVariables.Add(captured);
        load(index, choices.FieldType.AppContext.SystemTypes.SystemInt64Type);
        il.Add(CilOpCodes.Conv_I8); il.Add(CilOpCodes.Stloc, captured);
        var end = new CilInstruction(CilOpCodes.Nop);
        for (var i = 0; i < choices.Cases.Count; i++)
        {
            var (value, field) = choices.Cases[i];
            var next = new CilInstruction(CilOpCodes.Nop);
            if (i < choices.Cases.Count - 1)
            {
                il.Add(CilOpCodes.Ldloc, captured); il.Add(CilOpCodes.Ldc_I8, value);
                il.Add(CilOpCodes.Bne_Un, next.CreateLabel());
            }
            il.Add(instruction.OpCode == OpCode.AddressSelectedStaticField ? CilOpCodes.Ldsflda : CilOpCodes.Ldsfld, field.ToFieldDescriptor());
            if (i < choices.Cases.Count - 1) { il.Add(CilOpCodes.Br, end.CreateLabel()); il.Add(next); }
        }
        il.Add(end);
    }
}
