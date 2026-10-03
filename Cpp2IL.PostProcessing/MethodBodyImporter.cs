using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Collections;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
namespace Cpp2IL.PostProcessing;

public static class MethodBodyImporter
{
    public static CilMethodBody Clone(MethodDefinition target,MethodDefinition donor)
    {
        var module=target.DeclaringModule??throw Fail("Target has no module");
        if(!target.IsStatic||!donor.IsStatic||target.DeclaringType!.GenericParameters.Count!=0||donor.DeclaringType!.GenericParameters.Count!=0)
            throw Fail("Initial importer requires static methods without declaring-type generic context");
        var comparer=new SignatureComparer();
        if(!comparer.Equals(target.Signature,donor.Signature)||target.GenericParameters.Count!=donor.GenericParameters.Count)
            throw Fail("Donor/target signature mismatch");
        for(int g=0;g<target.GenericParameters.Count;g++)
        {
            var a=target.GenericParameters[g];var b=donor.GenericParameters[g];
            if(a.Attributes!=b.Attributes||a.Constraints.Count!=b.Constraints.Count||a.Constraints.Where((c,i)=>!comparer.Equals(c.Constraint,b.Constraints[i].Constraint)).Any())
                throw Fail("Generic parameter constraints differ");
        }
        var source=donor.CilMethodBody??throw Fail("Donor lacks CIL body");
        var importer=new BodyReferences(module,donor.DeclaringModule!);
        source.Instructions.ExpandMacros();source.Instructions.CalculateOffsets();
        var body=new CilMethodBody(){InitializeLocals=source.InitializeLocals,MaxStack=source.MaxStack,ComputeMaxStackOnBuild=true};
        var locals=new Dictionary<CilLocalVariable,CilLocalVariable>();
        foreach(var local in source.LocalVariables)
        {
            var copy=new CilLocalVariable(importer.ImportTypeSignature(local.VariableType));locals[local]=copy;body.LocalVariables.Add(copy);
        }
        var instructions=new Dictionary<CilInstruction,CilInstruction>();
        foreach(var i in source.Instructions)
        {
            var copy=new CilInstruction(i.OpCode,i.Operand);instructions[i]=copy;body.Instructions.Add(copy);
        }
        ICilLabel Label(ICilLabel label)
        {
            if(label.Offset==source.Instructions.EndLabel.Offset)return body.Instructions.EndLabel;
            var old=source.Instructions.SingleOrDefault(i=>i.Offset==label.Offset)??throw Fail("Branch/EH label is not an instruction boundary");
            return new CilInstructionLabel(instructions[old]);
        }
        foreach(var i in source.Instructions)
        {
            instructions[i].Operand=i.Operand switch
            {
                null=>null,
                ICilLabel label=>Label(label),
                IList<ICilLabel> labels=>labels.Select(Label).ToArray(),
                CilLocalVariable local=>locals.TryGetValue(local,out var value)?value:throw Fail("Foreign local"),
                Parameter p=>p.Index>=0&&p.Index<target.Parameters.Count?target.Parameters[p.Index]:throw Fail("Invalid parameter slot"),
                ITypeDefOrRef t=>importer.ImportType(t),
                // MemberReference implements both descriptors; discriminate by its signature.
                IMethodDescriptor method when method.Signature!=null=>importer.ImportMethod(method),
                IFieldDescriptor field when field.Signature!=null=>importer.ImportField(field),
                string or int or long or float or double or byte or sbyte or short or ushort=>i.Operand,
                _=>throw Fail("Unsupported operand graph: "+i.Operand.GetType().Name)
            };
        }
        foreach(var handler in source.ExceptionHandlers)
        {
            if(handler.HandlerType is not (CilExceptionHandlerType.Exception or CilExceptionHandlerType.Finally))throw Fail("Filter/fault regions require a separate proof");
            if(handler.TryStart==null||handler.HandlerStart==null||handler.TryStart.Offset>=(handler.TryEnd??source.Instructions.EndLabel).Offset
                ||handler.HandlerStart.Offset>=(handler.HandlerEnd??source.Instructions.EndLabel).Offset)throw Fail("Invalid exception boundaries");
            body.ExceptionHandlers.Add(new CilExceptionHandler{
                HandlerType=handler.HandlerType,TryStart=Label(handler.TryStart),TryEnd=Label(handler.TryEnd??source.Instructions.EndLabel),
                HandlerStart=Label(handler.HandlerStart),HandlerEnd=Label(handler.HandlerEnd??source.Instructions.EndLabel),
                ExceptionType=handler.ExceptionType==null?null:importer.ImportType(handler.ExceptionType)
            });
        }
        body.Instructions.CalculateOffsets();
        // Stack validation needs an owner signature, particularly for RET. Do not publish on failure.
        var original=target.CilMethodBody;
        try { target.CilMethodBody=body;body.ComputeMaxStack(); }
        finally { target.CilMethodBody=original; }
        return body; // Caller publishes only after serialization and independent verification.
    }
    private sealed class BodyReferences(ModuleDefinition target,ModuleDefinition donor):ReferenceImporter(target)
    {
        protected override AssemblyReference ImportAssembly(AssemblyDescriptor assembly)
        {
            if(assembly.FullName==donor.Assembly?.FullName)throw Fail("Donor assembly dependency is forbidden");
            return base.ImportAssembly(assembly);
        }
        protected override ITypeDefOrRef ImportType(TypeDefinition type)
        {
            if(type.DeclaringModule==donor)throw Fail("Donor-owned generated or helper type is forbidden");
            return base.ImportType(type);
        }
        protected override ITypeDefOrRef ImportType(TypeReference type)
        {
            if(type.Scope?.GetAssembly()?.FullName==TargetModule.Assembly?.FullName)
                return TargetModule.GetAllTypes().SingleOrDefault(t=>t.FullName==type.FullName)??throw Fail("Missing target-local type "+type.FullName);
            return base.ImportType(type);
        }
    }
    private static NotSupportedException Fail(string reason)=>new(reason);
}
