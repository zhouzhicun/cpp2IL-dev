using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class MetadataAccessorRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    private const string Accessor = "il2cpp_codegen_initialize_runtime_metadata_inline";
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static LocalVariable L(string name) => new(name, new Register(null, name));
    private (MethodAnalysisContext Method, Instruction Call, Instruction Definition, LocalVariable Slot) Build(string shape)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Metadata" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", _app.SystemTypes.SystemStringType, MethodAttributes.Public | MethodAttributes.Static);
        var slot = L("slot"); var copy = L("copy"); var result = L("result");
        var definition = new Instruction(0, OpCode.Move, slot, new Immediate(0x1000)) { IntegerMoveWidth = 64 };
        if (shape is "got" or "copy")
        {
            definition.SetOperand(1, new MemoryOperand(addend: 0x2000));
            definition.MemoryAccessSize = 8; definition.NativeMemoryAccess = new(8, 64, false, false, false);
        }
        var call = new Instruction(2, OpCode.Call, new StringLiteral(Accessor), result,
            shape == "direct" ? new Immediate(0x1000) : shape == "copy" ? copy : slot) { Address = 0x6000 };
        List<Instruction> body = [definition];
        if (shape == "copy") body.Add(new(1, OpCode.Move, copy, slot) { IntegerMoveWidth = 64 });
        body.AddRange([call, new(3, OpCode.Return, result)]);
        method.ControlFlowGraph = new ISILControlFlowGraph(body); method.AnalysisWarnings = [];
        method.Locals = [slot, copy, result]; method.ParameterLocals = [];
        return (method, call, definition, slot);
    }
    private static bool Run(MethodAnalysisContext method, IOperand? value) => MetadataAccessorRecovery.Run(method,
        address => address == 0x1000 ? value : null, address => address == 0x2000 ? 0x1000UL : null);

    [Test]
    public void AccessorReturnsResolvedStringThroughGeneratedIl([Values("direct", "local", "got", "copy")] string shape,
        [Values("", "arbitrary \0 text Ω")] string text)
    {
        var f = Build(shape);
        Assert.That(Run(f.Method, new StringLiteral(text)), Is.True);
        Assert.That(Run(f.Method, new StringLiteral("different")), Is.False);
        Assert.That(f.Call.Address, Is.EqualTo(0x6000));
        LocalVariables.PropagateTypes(f.Method); ConstantFolder.Run(f.Method); DeadCodeEliminator.Run(f.Method);
        Simplifier.Simplify(f.Method); LocalVariables.RemoveUnused(f.Method);
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Run")!;
        for (var i = 0; i < 3000; i++) Assert.That(run.Invoke(null, null), Is.EqualTo(text));
    }

    [TestCase("string")] [TestCase("type")] [TestCase("method")] [TestCase("field")]
    public void MetadataKindIsPreserved(string kind)
    {
        var f = Build("got");
        var field = ((InjectedTypeAnalysisContext)f.Method.DeclaringType!).InjectFieldContext("Cell", _app.SystemTypes.SystemInt32Type, FieldAttributes.Public);
        IOperand value = kind switch
        {
            "string" => new StringLiteral("unrelated"), "type" => _app.SystemTypes.SystemStringType,
            "method" => new RuntimeMethodInfoAnalysisContext(f.Method, _app.Assemblies.First()),
            _ => new RuntimeFieldInfoAnalysisContext(field, _app.Assemblies.First())
        };
        Assert.That(Run(f.Method, value), Is.True);
        Assert.That(f.Call.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(f.Call.Operands[1], Is.SameAs(value));
        Assert.That(f.Definition.Operands[1], Is.TypeOf<MemoryOperand>(), "do not replace the source slot address with its value");
    }

    [TestCase("unknown-callee")] [TestCase("numeric-callee")] [TestCase("void-init")] [TestCase("class-init")]
    [TestCase("unknown-slot")] [TestCase("unknown-got")] [TestCase("unknown-value")]
    [TestCase("narrow-read")] [TestCase("signed-read")] [TestCase("floating-read")] [TestCase("ordered-read")]
    [TestCase("unknown-read")] [TestCase("indexed-read")] [TestCase("duplicate-definition")]
    [TestCase("forward-definition")] [TestCase("arithmetic")] [TestCase("narrow-copy")] [TestCase("unknown-copy")]
    [TestCase("cycle")] [TestCase("wrong-argument")]
    public void UnprovedAccessorsRemainCalls(string boundary)
    {
        var f = Build(boundary is "narrow-copy" or "unknown-copy" ? "copy" : "got");
        var block = f.Method.ControlFlowGraph!.Blocks.Single(b => b.Instructions.Contains(f.Call));
        var value = (IOperand?)new StringLiteral("resolved");
        switch (boundary)
        {
            case "unknown-callee": f.Call.SetOperand(0, new StringLiteral("ordinary_call")); break;
            case "numeric-callee": f.Call.SetOperand(0, new Immediate(0xABCD)); break;
            case "void-init": f.Call.SetOperand(0, new StringLiteral("il2cpp_codegen_initialize_runtime_metadata")); break;
            case "class-init": f.Call.SetOperand(0, new StringLiteral("il2cpp_codegen_runtime_class_init")); break;
            case "unknown-slot": f.Call.SetOperand(2, new Immediate(0x7000)); break;
            case "unknown-got": f.Definition.SetOperand(1, new MemoryOperand(addend: 0x7000)); break;
            case "unknown-value": value = null; break;
            case "narrow-read": f.Definition.MemoryAccessSize = 4; f.Definition.NativeMemoryAccess = new(4, 32, false, false, false); break;
            case "signed-read": f.Definition.NativeMemoryAccess = new(8, 64, true, false, false); break;
            case "floating-read": f.Definition.NativeMemoryAccess = new(8, 64, false, true, false); break;
            case "ordered-read": f.Definition.NativeMemoryAccess = new(8, 64, false, false, true); break;
            case "unknown-read": f.Definition.NativeMemoryAccess = null; break;
            case "indexed-read": f.Definition.SetOperand(1, new MemoryOperand(null, L("index"), 0x2000, 1)); break;
            case "duplicate-definition": block.Instructions.Insert(1, new(-1, OpCode.Move, f.Slot, new Immediate(0x1000))); break;
            case "forward-definition": block.Instructions.Remove(f.Definition); block.Instructions.Insert(block.Instructions.IndexOf(f.Call) + 1, f.Definition); break;
            case "arithmetic": f.Definition.OpCode = OpCode.Add; f.Definition.SetOperands(f.Slot, new Immediate(0x1000), new Immediate(0)); break;
            case "narrow-copy": block.Instructions.Single(i => i.Index == 1).IntegerMoveWidth = 32; break;
            case "unknown-copy": block.Instructions.Single(i => i.Index == 1).IntegerMoveWidth = 0; break;
            case "cycle": f.Definition.SetOperand(1, f.Slot); break;
            case "wrong-argument": f.Call.SetOperands(new StringLiteral(Accessor), f.Call.Operands[1], new Immediate(0x7000), new Immediate(0x1000)); break;
        }
        var before = string.Join("\n", f.Method.ControlFlowGraph.Instructions);
        Assert.That(Run(f.Method, value), Is.False);
        Assert.That(string.Join("\n", f.Method.ControlFlowGraph.Instructions), Is.EqualTo(before));
    }

    [Test]
    public void SourceMustDominateTheAccessorAcrossBlocks()
    {
        var f = Build("got"); var cfg = f.Method.ControlFlowGraph!;
        var body = cfg.Blocks.Single(b => b.Instructions.Contains(f.Call)); body.Instructions.Remove(f.Definition);
        var sibling = new Block { ID = cfg.Blocks.Max(b => b.ID) + 1, Instructions = [f.Definition, new(-1, OpCode.Return, new StringLiteral("other"))] };
        cfg.Blocks.Add(sibling); cfg.EntryBlock.Successors.Add(sibling); sibling.Predecessors.Add(cfg.EntryBlock);
        sibling.Successors.Add(cfg.ExitBlock); cfg.ExitBlock.Predecessors.Add(sibling);
        Assert.That(Run(f.Method, new StringLiteral("wrong")), Is.False);
    }
    private (MethodAnalysisContext Method, Instruction Call, List<Instruction> Phis, List<Instruction> Leaves) Choice(int depth)
    {
        var t = _app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "MetadataChoice" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", t.SystemStringType, MethodAttributes.Public | MethodAttributes.Static, t.SystemInt32Type);
        var choice = L(method.Parameters[0].ParameterName); choice.Type = t.SystemInt32Type; choice.ParameterIndex = 0; method.ParameterLocals = [choice];
        var cfg = new ISILControlFlowGraph([]); var id = 2;
        Block B() { var b = new Block { ID = id++ }; cfg.Blocks.Add(b); return b; }
        void Edge(Block a, Block b) { a.Successors.Add(b); b.Predecessors.Add(a); }
        void Link(Block a, Block b) { Edge(a,b); a.Instructions.Add(new(-1, OpCode.Jump,b)); }
        var leaves = new List<Instruction>(); var phis = new List<Instruction>();
        (Block Entry, Block Exit, LocalVariable Slot) Node(int level)
        {
            if (level == 0)
            {
                var leaf = B(); var firstSlot = L("slot0"); var firstRead = new Instruction(-1, OpCode.Move, firstSlot, new Immediate(0x1000)) { IntegerMoveWidth = 64 };
                leaf.Instructions.Add(firstRead); leaves.Add(firstRead); return (leaf,leaf,firstSlot);
            }
            var select = B(); var fallback = B(); var join = B(); var child = Node(level-1);
            var slot = L("slot"+level); var merged = L("merged"+level); var condition = L("condition"+level); condition.Type=t.SystemBooleanType;
            select.Instructions=[new(-1,OpCode.CheckLess,condition,choice,new Immediate(level)){IntegerComparisonWidth=32},new(-1,OpCode.ConditionalJump,child.Entry,condition)];
            Edge(select,child.Entry); Edge(select,fallback);
            var read = new Instruction(-1,OpCode.Move,slot,new Immediate(0x1000+8*level)){IntegerMoveWidth=64}; fallback.Instructions.Add(read); leaves.Add(read);
            Link(child.Exit,join); Link(fallback,join); var phi = new Instruction(-1,OpCode.Phi,merged,child.Slot,slot); join.Instructions.Add(phi); phis.Add(phi);
            return(select,join,merged);
        }
        var root=Node(depth); Edge(cfg.EntryBlock,root.Entry); var result=L("result");
        var call = new Instruction(-1,OpCode.Call,new StringLiteral(Accessor),result,root.Slot);
        root.Exit.Instructions.AddRange([call,new(-1,OpCode.Return,result)]); Edge(root.Exit,cfg.ExitBlock);
        foreach(var block in cfg.Blocks) block.CalculateBlockType();
        method.ControlFlowGraph=cfg; method.AnalysisWarnings=[];
        method.Locals=cfg.Instructions.SelectMany(MatchContext.ReadLocals).Concat(cfg.Instructions.Select(i=>i.Destination).OfType<LocalVariable>()).Distinct().ToList();
        return(method,call,phis,leaves);
    }

    [TestCase(1)] [TestCase(2)] [TestCase(3)]
    public void SelectedSlotBecomesSelectedValueWithoutChangingAddressPhi(int depth)
    {
        var f=Choice(depth); var before=f.Phis.Select(p=>p.Operands.ToArray()).ToArray();
        Assert.That(MetadataAccessorRecovery.Run(f.Method,a=>a>=0x1000&&a<=0x1018?new StringLiteral("value"+((a-0x1000)/8)):null,_=>null),Is.True);
        for(var i=0;i<f.Phis.Count;i++)Assert.That(f.Phis[i].Operands,Is.EqualTo(before[i]));
        Assert.That(f.Method.ControlFlowGraph!.Instructions.Count(i=>i.OpCode==OpCode.Phi),Is.EqualTo(2*depth));
        LocalVariables.PropagateTypes(f.Method); DeadCodeEliminator.Run(f.Method); SsaForm.Remove(f.Method);
        CopyCoalescer.Run(f.Method); Simplifier.Simplify(f.Method); DeadCodeEliminator.Run(f.Method); LocalVariables.RemoveUnused(f.Method);
        var run=new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Run")!;
        for(var trial=0;trial<3000;trial++)
        {
            var choice=trial%9-3; var expected="value"+Math.Clamp(choice,0,depth);
            Assert.That(run.Invoke(null,[choice]),Is.EqualTo(expected));
        }
    }

    [TestCase(1, false)] [TestCase(2, false)] [TestCase(3, false)]
    [TestCase(1, true)] [TestCase(3, true)]
    public void LiteralLoadAfterNestedJoinsExecutesTheSelectedString(int depth, bool unknownLeaf)
    {
        var f = Choice(depth); var cfg = f.Method.ControlFlowGraph!;
        var join = cfg.Blocks.Single(b => b.Instructions.Contains(f.Call));
        var pointer = f.Call.Operands[2]; var result = f.Call.Operands[1];
        f.Call.OpCode = OpCode.Move; f.Call.SetOperands(result, new MemoryOperand(pointer));
        var tail = new Block { ID = cfg.Blocks.Max(b => b.ID) + 1, Instructions = [f.Call, join.Instructions[^1]] };
        join.Instructions.RemoveRange(join.Instructions.Count - 2, 2);
        join.Instructions.Add(new(-1, OpCode.Jump, tail)); join.Successors.Remove(cfg.ExitBlock); cfg.ExitBlock.Predecessors.Remove(join);
        join.Successors.Add(tail); tail.Predecessors.Add(join); tail.Successors.Add(cfg.ExitBlock); cfg.ExitBlock.Predecessors.Add(tail); cfg.Blocks.Add(tail);
        var facts = f.Leaves.ToDictionary(i => (LocalVariable)i.Destination!, i => "value" + (((Immediate)i.Operands[1]).Value - 0x1000) / 8);
        if (unknownLeaf) facts.Remove((LocalVariable)f.Leaves.Last().Destination!);
        var before = string.Join("\n", cfg.Instructions); var count = f.Method.Locals.Count;
        var phis = f.Phis.Select(p => p.Operands.ToArray()).ToArray();
        Assert.That(LiteralSlotPhiRecovery.Run(f.Method, facts), Is.EqualTo(!unknownLeaf));
        if (unknownLeaf)
        {
            Assert.That(string.Join("\n", cfg.Instructions), Is.EqualTo(before)); Assert.That(f.Method.Locals.Count, Is.EqualTo(count)); return;
        }
        for (var i = 0; i < f.Phis.Count; i++) Assert.That(f.Phis[i].Operands, Is.EqualTo(phis[i]));
        LocalVariables.PropagateTypes(f.Method); DeadCodeEliminator.Run(f.Method); SsaForm.Remove(f.Method);
        CopyCoalescer.Run(f.Method); Simplifier.Simplify(f.Method); DeadCodeEliminator.Run(f.Method); LocalVariables.RemoveUnused(f.Method);
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Run")!;
        for (var choice = -3; choice <= 6; choice++) Assert.That(run.Invoke(null, [choice]), Is.EqualTo("value" + Math.Clamp(choice, 0, depth)));
    }

    [TestCase("unknown-leaf")] [TestCase("mixed-kind")] [TestCase("bad-count")]
    [TestCase("duplicate-edge")] [TestCase("missing-edge")] [TestCase("non-dominating-input")]
    [TestCase("cycle")]
    public void UnprovedSelectedSlotsDoNotPartiallyRewrite(string boundary)
    {
        var f=Choice(2); var cfg=f.Method.ControlFlowGraph!; var phi=f.Phis.Last();
        var join=cfg.Blocks.Single(b=>b.Instructions.Contains(phi));
        switch(boundary)
        {
            case "unknown-leaf": f.Leaves.Last().SetOperand(1,new Immediate(0x9000)); break;
            case "bad-count": phi.SetOperands(phi.Operands.Take(2).ToList()); break;
            case "duplicate-edge": join.Predecessors.Add(join.Predecessors[0]); break;
            case "missing-edge": join.Predecessors[0].Successors.Remove(join); break;
            case "non-dominating-input": phi.SetOperand(2,phi.Operands[1]); break;
            case "cycle": phi.SetOperand(1,phi.Operands[0]); break;
        }
        var before=string.Join("\n",cfg.Instructions); var count=f.Method.Locals.Count;
        Assert.That(MetadataAccessorRecovery.Run(f.Method,a=>a>0x1010?null:boundary=="mixed-kind"&&a==0x1010?_app.SystemTypes.SystemStringType:new StringLiteral("value"+a),_=>null),Is.False);
        Assert.That(string.Join("\n",cfg.Instructions),Is.EqualTo(before)); Assert.That(f.Method.Locals.Count,Is.EqualTo(count));
    }

    [Test]
    public void OrdinaryCallReceivingRealLiteralSlotKeepsItsBehavior()
    {
        var f=Build("direct"); var lib=_app.LibCpp2IlContext;
        var usage=lib.Metadata.metadataUsageDic![(uint)LibCpp2IL.MetadataUsageType.StringLiteral].First();
        var address=lib.Binary.GetRawMetadataUsage(usage.Key);
        Assert.That(lib.GetLiteralByAddress(address),Is.Not.Null);
        f.Call.SetOperand(0,new StringLiteral("ordinary_call")); f.Call.SetOperand(2,new Immediate(unchecked((long)address)));
        MetadataResolver.ResolveAll(f.Method);
        Assert.That(f.Call.OpCode,Is.EqualTo(OpCode.Call));
    }

}
