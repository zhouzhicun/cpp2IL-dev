using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Utils;
using AMethod = AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes;
using AType = AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes;

namespace Cpp2IL.Core.Tests.Analysis;

public static class CatchReturnProbe
{
    public static int Calls;
    public static Exception? Failure;
    public static void Invoke() { Calls++; if (Failure != null) throw Failure; }
}

public class CilCallCatchReturnTests
{
    private static (ModuleDefinition Module,MethodDefinition Method,CilInstruction[] Group,ITypeDefOrRef Catch) Create(Type catchType)
    {
        var module=new ModuleDefinition("catch-return.dll",new AssemblyReference("mscorlib",new Version(4,0,0,0)));
        var owner=new TypeDefinition("Generated","CatchReturn",AType.Public|AType.Abstract|AType.Sealed,module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(owner);var importer=module.DefaultImporter;
        var method=new MethodDefinition("Run",AMethod.Public|AMethod.Static,MethodSignature.CreateStatic(module.CorLibTypeFactory.Void,
            [importer.ImportTypeSignature(typeof(Func<Func<int>>)),importer.ImportTypeSignature(typeof(Action<int>))]));
        owner.Methods.Add(method);method.CilMethodBody=new CilMethodBody { InitializeLocals=true };var body=method.CilMethodBody;
        var fn=new CilLocalVariable(importer.ImportTypeSignature(typeof(Func<int>)));var result=new CilLocalVariable(module.CorLibTypeFactory.Int32);
        body.LocalVariables.Add(fn);body.LocalVariables.Add(result);
        body.Instructions.Add(CilOpCodes.Ldarg_0);body.Instructions.Add(CilOpCodes.Callvirt,importer.ImportMethod(typeof(Func<Func<int>>).GetMethod("Invoke")!));
        body.Instructions.Add(CilOpCodes.Stloc,fn);
        CilInstruction[] group=[new(CilOpCodes.Ldloc,fn),new(CilOpCodes.Callvirt,importer.ImportMethod(typeof(Func<int>).GetMethod("Invoke")!)),new(CilOpCodes.Stloc,result)];
        body.Instructions.AddRange(group);body.Instructions.Add(CilOpCodes.Ldarg_1);body.Instructions.Add(CilOpCodes.Ldloc,result);
        body.Instructions.Add(CilOpCodes.Callvirt,importer.ImportMethod(typeof(Action<int>).GetMethod("Invoke")!));body.Instructions.Add(CilOpCodes.Ret);
        return(module,method,group,importer.ImportType(catchType));
    }
    private static MethodInfo Compile(Type catchType)
    {
        var f=Create(catchType);var body=f.Method.CilMethodBody!;var original=body.Instructions.ToArray();
        Assert.That(CilCallCatchReturn.TryApply(body,f.Group,f.Catch,f.Module.DefaultImporter.ImportTypeSignature(typeof(Func<int>))),Is.True);
        Assert.That(original.All(i=>body.Instructions.Count(j=>ReferenceEquals(i,j))==1),Is.True);
        body.MaxStack=body.ComputeMaxStack();var assembly=new AssemblyDefinition("CatchReturn"+Guid.NewGuid().ToString("N"),new Version(1,0));assembly.Modules.Add(f.Module);
        using var stream=new MemoryStream();f.Module.Write(stream);
        return Assembly.Load(stream.ToArray()).GetType("Generated.CatchReturn")!.GetMethod("Run")!;
    }
    [TestCase(typeof(object))] [TestCase(typeof(Exception))] [TestCase(typeof(InvalidOperationException))]
    public void PreservesNormalResultAndSwallowsOnlyProtectedMatchingException(Type type)
    {
        var run=Compile(type);var calls=0;var result=0;
        run.Invoke(null,[new Func<Func<int>>(()=>()=>{calls++;return 42;}),new Action<int>(v=>result=v)]);
        Assert.That(calls,Is.EqualTo(1));Assert.That(result,Is.EqualTo(42));result=0;
        Assert.DoesNotThrow(()=>run.Invoke(null,[new Func<Func<int>>(()=>()=>throw new InvalidOperationException()),new Action<int>(_=>result++)]));
        Assert.That(result,Is.Zero);
        var original=new InvalidOperationException("outside");
        var before=Assert.Throws<TargetInvocationException>(()=>run.Invoke(null,[new Func<Func<int>>(()=>throw original),new Action<int>(_=>result++)]));
        Assert.That(before!.InnerException,Is.SameAs(original));
        var after=Assert.Throws<TargetInvocationException>(()=>run.Invoke(null,[new Func<Func<int>>(()=>()=>7),new Action<int>(_=>throw original)]));
        Assert.That(after!.InnerException,Is.SameAs(original));
    }
    [Test] public void NonmatchingExceptionPropagatesWithIdentity()
    {
        var run=Compile(typeof(InvalidOperationException));var original=new ArgumentException("unmatched");
        var error=Assert.Throws<TargetInvocationException>(()=>run.Invoke(null,[new Func<Func<int>>(()=>()=>throw original),new Action<int>(_=>Assert.Fail())]));
        Assert.That(error!.InnerException,Is.SameAs(original));
    }
    [TestCase(false)] [TestCase(true)]
    public void OrdinaryBranchesToZeroArgumentCallEnterTryByFallthrough(bool branch)
    {
        var f=Create(typeof(Exception));var body=f.Method.CilMethodBody!;body.Instructions.Clear();body.LocalVariables.Clear();
        f.Method.Signature=MethodSignature.CreateStatic(f.Module.CorLibTypeFactory.Void,
            [f.Module.CorLibTypeFactory.Boolean,f.Module.DefaultImporter.ImportTypeSignature(typeof(Action))]);
        var call=new CilInstruction(CilOpCodes.Call,f.Module.DefaultImporter.ImportMethod(typeof(CatchReturnProbe).GetMethod("Invoke")!));
        body.Instructions.Add(CilOpCodes.Ldarg_0);body.Instructions.Add(CilOpCodes.Brtrue,new CilInstructionLabel(call));
        body.Instructions.Add(CilOpCodes.Nop);body.Instructions.Add(CilOpCodes.Br,new CilInstructionLabel(call));body.Instructions.Add(call);
        body.Instructions.Add(CilOpCodes.Ldarg_1);body.Instructions.Add(CilOpCodes.Callvirt,f.Module.DefaultImporter.ImportMethod(typeof(Action).GetMethod("Invoke")!));body.Instructions.Add(CilOpCodes.Ret);
        Assert.That(CilCallCatchReturn.TryApply(body,[call],f.Catch),Is.True);body.MaxStack=body.ComputeMaxStack();
        var assembly=new AssemblyDefinition("ZeroCallCatch"+Guid.NewGuid().ToString("N"),new Version(1,0));assembly.Modules.Add(f.Module);
        using var stream=new MemoryStream();f.Module.Write(stream);
        var run=Assembly.Load(stream.ToArray()).GetType("Generated.CatchReturn")!.GetMethod("Run")!;
        var continued=0;CatchReturnProbe.Calls=0;CatchReturnProbe.Failure=null;
        try
        {
            run.Invoke(null,[branch,new Action(()=>continued++)]);Assert.That(continued,Is.EqualTo(1));
            CatchReturnProbe.Failure=new InvalidOperationException();run.Invoke(null,[branch,new Action(()=>continued++)]);
            Assert.That(continued,Is.EqualTo(1));Assert.That(CatchReturnProbe.Calls,Is.EqualTo(2));
        }
        finally { CatchReturnProbe.Failure=null; }
    }
    [TestCase("branch")] [TestCase("stack")] [TestCase("result-write")] [TestCase("prefix")]
    public void InvalidGroupsRejectWithoutMutation(string change)
    {
        var f=Create(typeof(Exception));var body=f.Method.CilMethodBody!;
        if(change=="branch")body.Instructions.Insert(0,new CilInstruction(CilOpCodes.Br,new CilInstructionLabel(f.Group[1])));
        if(change=="stack")body.Instructions.Insert(0,new CilInstruction(CilOpCodes.Ldc_I4_1));
        if(change=="result-write"){f.Group[^1].OpCode=CilOpCodes.Stsfld;f.Group[^1].Operand=null;}
        if(change=="prefix"){f.Group[0].OpCode=CilOpCodes.Tailcall;f.Group[0].Operand=null;}
        var code=body.Instructions.ToArray();var ops=code.Select(i=>(i.OpCode,i.Operand)).ToArray();var locals=body.LocalVariables.ToArray();
        Assert.That(CilCallCatchReturn.TryApply(body,f.Group,f.Catch,f.Module.DefaultImporter.ImportTypeSignature(typeof(Func<int>))),Is.False);
        Assert.That(body.Instructions,Is.EqualTo(code));Assert.That(body.Instructions.Select(i=>(i.OpCode,i.Operand)),Is.EqualTo(ops));
        Assert.That(body.LocalVariables,Is.EqualTo(locals));Assert.That(body.ExceptionHandlers,Is.Empty);
    }
}
