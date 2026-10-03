using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class StaticFieldSelectionTests
{
    [TestCase(0)] [TestCase(16)]
    public void BranchSelectedFieldReadsAtOriginalPointAndKeepsUnsignedWord(int addend)
    {
        var (method, read, first, second) = Create("valid", addend);
        Assert.That(StaticFieldSelectionRecovery.Run(method), Is.True);
        Assert.That(read.OpCode, Is.EqualTo(OpCode.ReadSelectedStaticField));
        Assert.That(StaticFieldSelectionRecovery.Run(method), Is.False);
        SsaForm.Remove(method); LocalVariables.RemoveUnused(method);
        var emitted = new AggregateExecutionHarness(method.AppContext).Emit(method);
        var run = emitted.GetMethod("Run")!;
        var fields = emitted.Assembly.GetTypes().SelectMany(t => t.GetFields()).ToArray();
        var a = fields.Single(f => f.Name == first.Name); var b = fields.Single(f => f.Name == second.Name);
        foreach (var number in new[] { 0, 1, -1, int.MinValue, int.MaxValue })
        {
            a.SetValue(null, 101); b.SetValue(null, number);
            // The write to First occurs AFTER the offset is selected. Eager edge
            // loads would return 101 instead of the new field value.
            Assert.That(run.Invoke(null, new object[] { false, number }), Is.EqualTo((ulong)(uint)number));
            Assert.That(run.Invoke(null, new object[] { true, 117 }), Is.EqualTo((ulong)(uint)number));
        }
    }

    [TestCase("missing")] [TestCase("unknown")] [TestCase("cycle")]
    [TestCase("multiple")] [TestCase("partial")] [TestCase("ordered")]
    [TestCase("mismatch")] [TestCase("scale")]
    public void IncompleteProofLeavesNativeReadVisible(string reason)
    {
        var (method, read, _, _) = Create(reason, 0);
        Assert.That(StaticFieldSelectionRecovery.Run(method), Is.False);
        Assert.That(read.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(read.Operands[1], Is.TypeOf<MemoryOperand>());
    }

    [TestCase("System.String", "new", "second")]
    [TestCase("System.Double", -2.5d, 99.5d)]
    [TestCase("System.Single", -2.5f, 99.5f)]
    [TestCase("System.Int64", -1L, long.MaxValue)]
    public void CompleteReferenceAndScalarLoadsPreserveBothSelections(string kind, object firstValue, object secondValue)
    {
        var (method,read,first,second)=Create("valid",0,kind);
        Assert.That(StaticFieldSelectionRecovery.Run(method),Is.True);
        SsaForm.Remove(method);LocalVariables.RemoveUnused(method);
        var emitted=new AggregateExecutionHarness(method.AppContext).Emit(method);var run=emitted.GetMethod("Run")!;
        var fields=emitted.Assembly.GetTypes().SelectMany(t=>t.GetFields()).ToArray();
        fields.Single(f=>f.Name==second.Name).SetValue(null,secondValue);
        Assert.That(run.Invoke(null,new[]{(object)false,firstValue}),Is.EqualTo(firstValue));
        Assert.That(run.Invoke(null,new[]{(object)true,firstValue}),Is.EqualTo(secondValue));
    }

    internal static (MethodAnalysisContext, Instruction, FieldAnalysisContext, FieldAnalysisContext) Create(string reason, int addend, string? kind=null)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "Selected" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var fieldType=kind==null ? t.SystemInt32Type : app.AllTypes.First(x=>x.FullName==kind);
        var width=kind is "System.String" or "System.Double" or "System.Int64" ? 8 : 4;
        var nextOffset=96+width;
        var first = new MetadataLayoutTestField("First", fieldType, FieldAttributes.Public | FieldAttributes.Static, owner, 96 + addend);
        var second = new MetadataLayoutTestField("Second", reason == "mismatch" ? t.SystemSingleType : fieldType,
            FieldAttributes.Public | FieldAttributes.Static, owner, reason == "missing" ? 104 + addend : nextOffset + addend);
        owner.Fields.Add(first); owner.Fields.Add(second);
        var method = owner.InjectMethodContext("Run", kind==null ? t.SystemUInt64Type : fieldType, MethodAttributes.Public | MethodAttributes.Static, t.SystemBooleanType, fieldType);
        var args = method.Parameters.Select((p,i) => new LocalVariable(p.ParameterName, new(null,"P"+i),p.ParameterType){ParameterIndex=i}).ToArray();
        LocalVariable L(string n, TypeAnalysisContext? type) => new(n,new(null,n),type);
        var storage = L("storage", new StaticFieldStorageTypeAnalysisContext(owner, owner.DeclaringAssembly));
        var left = L("left", t.SystemInt32Type); var right = L("right", t.SystemInt32Type); var offset = L("offset", t.SystemInt32Type);
        var value = L("value", null); var wide = L("wide", t.SystemUInt64Type);
        var start = new Block(); var a = new Block(); var b = new Block(); var end = new Block();
        var phi = new Instruction(-1, OpCode.Phi, offset, left, right);
        var read = new Instruction(4, OpCode.Move, value, new MemoryOperand(storage, offset, addend, reason == "scale" ? 4 : 0))
            { MemoryAccessSize = reason == "partial" ? 8 : width, NativeMemoryAccess = new(reason == "partial" ? 8 : width, reason == "partial" ? 64 : width*8, false, kind is "System.Single" or "System.Double", reason == "ordered") };
        start.Instructions = [new(-1,OpCode.ConditionalJump,b,args[0])];
        a.Instructions = [new(-1,OpCode.Move,left,new Immediate(96)), new(-1,OpCode.Jump,end)];
        b.Instructions = [new(-1,OpCode.Move,right,reason == "unknown" ? args[1] : reason == "cycle" ? offset : new Immediate(nextOffset)),new(-1,OpCode.Jump,end)];
        if (reason == "multiple") b.Instructions.Insert(0,new(-1,OpCode.Move,left,new Immediate(100)));
        end.Instructions = [phi, new(-1,OpCode.Move,new FieldReference(first,storage,first.Offset),args[1]),read,
            new(-1,OpCode.Convert,wide,t.SystemUInt64Type,value),new(-1,OpCode.Return,wide)];
        if(kind!=null) {end.Instructions.RemoveAt(3);end.Instructions[^1].SetOperand(0,value);}
        var cfg = method.ControlFlowGraph = new ISILControlFlowGraph([]);
        cfg.EntryBlock.Successors.Clear(); cfg.ExitBlock.Predecessors.Clear();
        cfg.Blocks = [cfg.EntryBlock,start,a,b,end,cfg.ExitBlock];
        void Link(Block x,Block y){x.Successors.Add(y);y.Predecessors.Add(x);}
        Link(cfg.EntryBlock,start);Link(start,b);Link(start,a);Link(a,end);Link(b,end);Link(end,cfg.ExitBlock);
        for(var i=0;i<cfg.Blocks.Count;i++){cfg.Blocks[i].ID=i;cfg.Blocks[i].CalculateBlockType();}
        method.ParameterLocals=[..args];method.Locals=[..args,storage,left,right,offset,value,wide];method.AnalysisWarnings=[];
        return (method,read,first,second);
    }
}
