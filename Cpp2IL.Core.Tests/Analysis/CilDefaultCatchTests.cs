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

public class CilDefaultCatchTests
{
    private static (ModuleDefinition Module, MethodDefinition Method, CilCallCatchReturn.CallGroup[] Groups) Create(Type type)
    {
        var module=new ModuleDefinition("default-catch.dll",new AssemblyReference("mscorlib",new Version(4,0,0,0)));
        var owner=new TypeDefinition("Generated","DefaultCatch",AType.Public|AType.Abstract|AType.Sealed,module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(owner);var importer=module.DefaultImporter;
        var fn=typeof(Func<>).MakeGenericType(type);var signature=importer.ImportTypeSignature(type);
        var method=new MethodDefinition("Run",AMethod.Public|AMethod.Static,MethodSignature.CreateStatic(signature,
            [importer.ImportTypeSignature(fn),importer.ImportTypeSignature(fn),importer.ImportTypeSignature(typeof(Action))]));
        owner.Methods.Add(method);method.CilMethodBody=new CilMethodBody {InitializeLocals=true};var body=method.CilMethodBody;
        var result=new CilLocalVariable(signature);body.LocalVariables.Add(result);
        CilInstruction[] Group(CilOpCode argument) => [new(argument),new(CilOpCodes.Callvirt,importer.ImportMethod(fn.GetMethod("Invoke")!)),new(CilOpCodes.Stloc,result)];
        var first=Group(CilOpCodes.Ldarg_0);var second=Group(CilOpCodes.Ldarg_1);
        body.Instructions.AddRange(first);body.Instructions.Add(CilOpCodes.Ldarg_2);
        body.Instructions.Add(CilOpCodes.Callvirt,importer.ImportMethod(typeof(Action).GetMethod("Invoke")!));
        body.Instructions.AddRange(second);body.Instructions.Add(CilOpCodes.Ldloc,result);body.Instructions.Add(CilOpCodes.Ret);
        return(module,method,[new(first,importer.ImportTypeSignature(fn)),new(second,importer.ImportTypeSignature(fn))]);
    }
    private static void Execute<T>(T value, CatchReturnKind kind)
    {
        var f=Create(typeof(T));var body=f.Method.CilMethodBody!;var original=body.Instructions.ToArray();
        Assert.That(CilCallCatchReturn.TryApplyMany(body,f.Groups,f.Module.DefaultImporter.ImportType(typeof(InvalidOperationException)),kind),Is.True);
        Assert.That(original.All(i=>body.Instructions.Count(j=>ReferenceEquals(i,j))==1),Is.True);
        Assert.That(body.ExceptionHandlers.Count,Is.EqualTo(2));body.VerifyLabels(calculateOffsets:true);body.MaxStack=body.ComputeMaxStack();
        var assembly=new AssemblyDefinition("DefaultCatch"+Guid.NewGuid().ToString("N"),new Version(1,0));assembly.Modules.Add(f.Module);
        using var stream=new MemoryStream();f.Module.Write(stream);
        var run=Assembly.Load(stream.ToArray()).GetType("Generated.DefaultCatch")!.GetMethod("Run")!;
        var firstCalls=0;var secondCalls=0;var between=0;
        Func<T> first=()=>{firstCalls++;return value;};Func<T> second=()=>{secondCalls++;return value;};Action middle=()=>between++;
        Assert.That(run.Invoke(null,[first,second,middle]),Is.EqualTo(value));
        Assert.That((firstCalls,secondCalls,between),Is.EqualTo((1,1,1)));
        Assert.That(run.Invoke(null,[new Func<T>(()=>throw new InvalidOperationException()),second,middle]),Is.EqualTo(default(T)));
        Assert.That((firstCalls,secondCalls,between),Is.EqualTo((1,1,1)));
        Assert.That(run.Invoke(null,[first,new Func<T>(()=>throw new InvalidOperationException()),middle]),Is.EqualTo(default(T)));
        Assert.That((firstCalls,secondCalls,between),Is.EqualTo((2,1,2)));
        var unmatched=new ArgumentException("same identity");
        var error=Assert.Throws<TargetInvocationException>(()=>run.Invoke(null,[first,new Func<T>(()=>throw unmatched),middle]));
        Assert.That(error!.InnerException,Is.SameAs(unmatched));
        var outside=new InvalidOperationException("outside protected calls");
        error=Assert.Throws<TargetInvocationException>(()=>run.Invoke(null,[first,second,new Action(()=>throw outside)]));
        Assert.That(error!.InnerException,Is.SameAs(outside));
    }
    [Test] public void PreservesReferenceReturnAndBothExceptionPaths() => Execute("result",CatchReturnKind.Reference);
    [Test] public void PreservesGenericReferenceReturn() => Execute(new List<int>{1},CatchReturnKind.Reference);
    [Test] public void PreservesIntegerReturn() => Execute(42,CatchReturnKind.Int32);
    [Test] public void PreservesBooleanReturn() => Execute(true,CatchReturnKind.Int32);
    [Test] public void PreservesLongReturn() => Execute(0x123456789ABCDEF0L,CatchReturnKind.Int64);
    [Test] public void PreservesFloatReturn() => Execute(1.25f,CatchReturnKind.Float32);
    [Test] public void PreservesDoubleReturn() => Execute(1.23456789,CatchReturnKind.Float64);
    [TestCase(false)] [TestCase(true)]
    public void LaterRejectedCallCannotLeavePartialCatch(bool overlap)
    {
        var f=Create(typeof(string));var body=f.Method.CilMethodBody!;
        if(overlap)f.Groups[1]=f.Groups[0];
        else {f.Groups[1].Instructions[^1].OpCode=CilOpCodes.Stsfld;f.Groups[1].Instructions[^1].Operand=null;}
        var code=body.Instructions.ToArray();var ops=code.Select(i=>(i.OpCode,i.Operand)).ToArray();var locals=body.LocalVariables.ToArray();
        Assert.That(CilCallCatchReturn.TryApplyMany(body,f.Groups,f.Module.DefaultImporter.ImportType(typeof(Exception)),CatchReturnKind.Reference),Is.False);
        Assert.That(body.Instructions.ToArray(),Is.EqualTo(code));Assert.That(body.Instructions.Select(i=>(i.OpCode,i.Operand)),Is.EqualTo(ops));
        Assert.That(body.LocalVariables,Is.EqualTo(locals));Assert.That(body.ExceptionHandlers,Is.Empty);
    }
    [Test] public void RejectsIncompatibleReturnRepresentation()
    {
        var f=Create(typeof(double));Assert.That(CilCallCatchReturn.TryApplyMany(f.Method.CilMethodBody!,f.Groups,
            f.Module.DefaultImporter.ImportType(typeof(Exception)),CatchReturnKind.Int64),Is.False);
        Assert.That(f.Method.CilMethodBody!.ExceptionHandlers,Is.Empty);
    }
}
