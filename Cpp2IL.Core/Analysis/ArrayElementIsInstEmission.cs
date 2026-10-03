using System;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils.AsmResolver;

namespace Cpp2IL.Core.Analysis;

internal static class ArrayElementIsInstEmission
{
    internal static void Emit(Instruction instruction, MethodDefinition method, Action<IOperand,TypeAnalysisContext> load)
    {
        if(instruction.Operands is not [_,var value,var array])
            throw new InvalidOperationException("Missing dynamic array element test operands.");
        var arrayType=(array switch { LocalVariable l => l.Type, FieldReference f => f.Field.FieldType, _ => null }) as SzArrayTypeAnalysisContext
            ?? throw new InvalidOperationException("Missing dynamic array element type.");
        var il=method.CilMethodBody!.Instructions;var t=method.DeclaringModule!.CorLibTypeFactory;
        var type=t.CorLibScope.CreateTypeReference("System","Type");var typeSignature=type.ToTypeSignature(false);
        var capturedValue=new CilLocalVariable(t.Object);method.CilMethodBody.LocalVariables.Add(capturedValue);
        load(value,arrayType.AppContext.SystemTypes.SystemObjectType);il.Add(CilOpCodes.Stloc,capturedValue);
        load(array,arrayType);
        il.Add(CilOpCodes.Callvirt,t.Object.Type.CreateMemberReference("GetType",MethodSignature.CreateInstance(typeSignature)));
        il.Add(CilOpCodes.Callvirt,type.CreateMemberReference("GetElementType",MethodSignature.CreateInstance(typeSignature)));
        il.Add(CilOpCodes.Ldloc,capturedValue);
        il.Add(CilOpCodes.Callvirt,type.CreateMemberReference("IsInstanceOfType",MethodSignature.CreateInstance(t.Boolean,[t.Object])));
        var rejected=new CilInstruction(CilOpCodes.Ldnull);var end=new CilInstruction(CilOpCodes.Nop);
        il.Add(CilOpCodes.Brfalse,rejected.CreateLabel());
        il.Add(CilOpCodes.Ldloc,capturedValue);
        il.Add(CilOpCodes.Castclass,arrayType.ElementType.ToTypeSignature().ToTypeDefOrRef());
        il.Add(CilOpCodes.Br,end.CreateLabel());il.Add(rejected);il.Add(end);
    }
}
