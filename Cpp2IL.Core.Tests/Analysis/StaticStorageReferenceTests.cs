using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class StaticStorageReferenceTests
{
    [TestCase(false, false)] [TestCase(true, false)] [TestCase(false, true)] [TestCase(true, true)]
    public void StaticFieldAddressIsPassedToValueReceiverOrExplicitRef(bool explicitRef, bool mismatch)
    {
        var app=TestGameLoader.LoadSimple2019Game();var t=app.SystemTypes;
        var owner=new InjectedTypeAnalysisContext(app.Assemblies.First(),"Independent","RefCall"+Guid.NewGuid().ToString("N"),t.SystemObjectType,TypeAttributes.Public);
        var field=new MetadataLayoutTestField("Counter",mismatch?t.SystemSingleType:t.SystemInt32Type,FieldAttributes.Public|FieldAttributes.Static,owner,0);
        owner.Fields.Add(field);
        var method=owner.InjectMethodContext("Run",t.SystemStringType,MethodAttributes.Public|MethodAttributes.Static);
        var target=explicitRef ? owner.InjectMethodContext("Consume",t.SystemStringType,MethodAttributes.Public|MethodAttributes.Static,new ByRefTypeAnalysisContext(t.SystemInt32Type))
            : t.SystemInt32Type.Methods.Single(m=>m.Name=="ToString" && !m.IsStatic && m.Parameters.Count==0);
        var storage=new LocalVariable("storage",new(null,"BASE"),new StaticFieldStorageTypeAnalysisContext(owner,owner.DeclaringAssembly));
        var result=new LocalVariable("result",new(null,"RESULT"),t.SystemStringType);
        var call=new Instruction(0,OpCode.Call,target,result,storage) {CallArgumentLayout=CallArgumentLayout.Signature};
        method.ControlFlowGraph=new([call,new(1,OpCode.Return,result)]);method.Locals=[storage,result];method.ParameterLocals=[];method.AnalysisWarnings=[];
        LocalVariables.ResolveTypesAndFields(method);
        if(mismatch){Assert.That(call.Operands[2],Is.SameAs(storage));return;}
        Assert.That(call.Operands[2],Is.TypeOf<AddressOf>());
        Assert.That(((FieldReference)((AddressOf)call.Operands[2]).Target).Field,Is.SameAs(field));
        if(explicitRef)return;
        LocalVariables.RemoveUnused(method);
        var emitted=new AggregateExecutionHarness(app).Emit(method);var run=emitted.GetMethod("Run")!;
        var nativeField=emitted.Assembly.GetTypes().SelectMany(x=>x.GetFields()).Single(f=>f.Name=="Counter");
        foreach(var value in new[]{0,-123,456,int.MaxValue}){nativeField.SetValue(null,value);Assert.That(run.Invoke(null,null),Is.EqualTo(value.ToString()));}
    }

    [TestCase(false, "valid")] [TestCase(true, "valid")]
    [TestCase(false, "mismatch")] [TestCase(true, "missing")]
    public void StorageBaseProjectsOnlyToAMatchingFirstField(bool merge, string evidence)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "StaticRef" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var field = new MetadataLayoutTestField("First", evidence == "mismatch" ? t.SystemInt32Type : t.SystemSingleType,
            FieldAttributes.Public | FieldAttributes.Static, owner, evidence == "missing" ? 4 : 0);
        owner.Fields.Add(field);
        var method = owner.InjectMethodContext("Run", t.SystemSingleType, MethodAttributes.Public | MethodAttributes.Static,
            t.SystemBooleanType, t.SystemObjectType, t.SystemSingleType);
        var p = method.Parameters.Select((a, i) => new LocalVariable(a.ParameterName, new(null, "P" + i), a.ParameterType) { ParameterIndex = i }).ToArray();
        LocalVariable L(string name, TypeAnalysisContext type) => new(name, new(null, name), type);
        var storage = L("storage", new StaticFieldStorageTypeAnalysisContext(owner, owner.DeclaringAssembly));
        var boxed = L("boxed", new ByRefTypeAnalysisContext(t.SystemSingleType)); var address = L("address", boxed.Type!); var result = L("result", t.SystemSingleType);
        var start = new Block(); var fromStatic = new Block(); var fromBox = new Block(); var end = new Block();
        var projection = merge ? new Instruction(-1, OpCode.Phi, address, storage, boxed) : new(-1, OpCode.Move, address, storage);
        start.Instructions = [new(-1, OpCode.ConditionalJump, fromBox, p[0])];
        fromStatic.Instructions = [new(-1, OpCode.Jump, end)];
        fromBox.Instructions = [new(-1, OpCode.UnboxAddress, boxed, t.SystemSingleType, p[1]), new(-1, OpCode.Jump, end)];
        end.Instructions = [projection, new(-1, OpCode.Move, new MemoryOperand(address), p[2])
                { MemoryAccessSize = 4, NativeMemoryAccess = new(4, 32, false, true, false) },
            new(-1, OpCode.Move, result, new MemoryOperand(address))
                { MemoryAccessSize = 4, NativeMemoryAccess = new(4, 32, false, true, false) }, new(-1, OpCode.Return, result)];
        var cfg = method.ControlFlowGraph = new ISILControlFlowGraph([]);
        cfg.EntryBlock.Successors.Clear(); cfg.ExitBlock.Predecessors.Clear();
        cfg.Blocks = [cfg.EntryBlock, start, fromStatic, fromBox, end, cfg.ExitBlock];
        void Link(Block a, Block b) { a.Successors.Add(b); b.Predecessors.Add(a); }
        Link(cfg.EntryBlock, start); Link(start, fromBox); Link(start, fromStatic); Link(fromStatic, end); Link(fromBox, end); Link(end, cfg.ExitBlock);
        for (var i = 0; i < cfg.Blocks.Count; i++) { cfg.Blocks[i].ID = i; cfg.Blocks[i].CalculateBlockType(); }
        method.ParameterLocals = [.. p]; method.Locals = [.. p, storage, boxed, address, result]; method.AnalysisWarnings = [];
        LocalVariables.ResolveTypesAndFields(method);
        if (evidence != "valid") { Assert.That(projection.Operands[1], Is.SameAs(storage)); return; }
        Assert.That(projection.Operands[1], Is.TypeOf<AddressOf>());
        Assert.That(((FieldReference)((AddressOf)projection.Operands[1]).Target).Field, Is.SameAs(field));
        SsaForm.Remove(method); LocalVariables.RemoveUnused(method);
        var harness = new AggregateExecutionHarness(app);
        var emitted = harness.Emit(method); var run = emitted.GetMethod("Run")!;
        var runtimeField = emitted.Assembly.GetTypes().SelectMany(x => x.GetFields()).Single(f => f.Name == "First");
        runtimeField.SetValue(null, 11f);
        object box = 22f;
        Assert.That(run.Invoke(null, [false, box, 33f]), Is.EqualTo(33f));
        Assert.That(runtimeField.GetValue(null), Is.EqualTo(33f)); Assert.That(box, Is.EqualTo(22f));
        Assert.That(run.Invoke(null, [true, box, 44f]), Is.EqualTo(44f));
        Assert.That(runtimeField.GetValue(null), Is.EqualTo(merge ? 33f : 44f));
        Assert.That(box, Is.EqualTo(merge ? 44f : 22f));
    }
}
