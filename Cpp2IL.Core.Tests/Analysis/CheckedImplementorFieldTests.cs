using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Idioms;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class CheckedImplementorFieldTests
{
    [TestCase("same_ssa")] [TestCase("ssa_alias")] [TestCase("different_ssa_same_register")]
    public void SplitFieldReadRequiresTheTestedObjectIdentityOnEveryIncomingPath(string mode)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes; var assembly = app.Assemblies.First();
        var suffix = Guid.NewGuid().ToString("N");
        var parent = new InjectedTypeAnalysisContext(assembly, "Tests", "SplitParent" + suffix, t.SystemObjectType, TypeAttributes.Public | TypeAttributes.Abstract);
        var leftType = new InjectedTypeAnalysisContext(assembly, "Tests", "SplitLeft" + suffix, parent, TypeAttributes.Public);
        var rightType = new InjectedTypeAnalysisContext(assembly, "Tests", "SplitRight" + suffix, parent, TypeAttributes.Public);
        leftType.Fields.Add(new MetadataLayoutTestField("FirstNumber", t.SystemInt32Type, FieldAttributes.Public, leftType, 24));
        rightType.Fields.Add(new MetadataLayoutTestField("SecondNumber", t.SystemInt32Type, FieldAttributes.Public, rightType, 24));
        var owner = new InjectedTypeAnalysisContext(assembly, "Tests", "SplitReader" + suffix, t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Read", t.SystemInt32Type, MethodAttributes.Public | MethodAttributes.Static, parent);
        var subject = new LocalVariable(method.Parameters[0].ParameterName, new(null, "X19", 1), parent) { ParameterIndex = 0 };
        var other = new LocalVariable("other", new(null, "X19", 2), parent);
        var left = new LocalVariable("left", new(null, "LEFT"), leftType);
        var right = new LocalVariable("right", new(null, "RIGHT"), rightType);
        var firstCheck = new LocalVariable("first", new(null, "C1"), t.SystemBooleanType);
        var secondCheck = new LocalVariable("second", new(null, "C2"), t.SystemBooleanType);
        var value = new LocalVariable("value", new(null, "VALUE"), t.SystemInt32Type);
        var read = new Instruction(10, OpCode.Move, value, new MemoryOperand(subject, addend: 24)) { MemoryAccessSize = 4 };
        var firstPath = new Instruction(8, OpCode.Nop);
        var fallback = new Instruction(12, OpCode.Return, new Immediate(-1));
        var instructions = new System.Collections.Generic.List<Instruction>
        {
            new(0, OpCode.IsInst, left, leftType, mode == "same_ssa" ? subject : other),
            new(1, OpCode.CheckNotEqual, firstCheck, left, new Immediate(0)), new(2, OpCode.ConditionalJump, firstPath, firstCheck),
            new(3, OpCode.IsInst, right, rightType, subject), new(4, OpCode.CheckEqual, secondCheck, right, new Immediate(0)),
            new(5, OpCode.ConditionalJump, fallback, secondCheck), new(6, OpCode.Nop), new(7, OpCode.Jump, read),
            firstPath, new(9, OpCode.Jump, read), read, new(11, OpCode.Return, value), fallback
        };
        if (mode == "ssa_alias") instructions.Insert(0, new(-1, OpCode.Move, other, subject));
        for (var i = 0; i < instructions.Count; i++) instructions[i].Index = i;
        method.ControlFlowGraph = new(instructions);
        method.ParameterLocals = [subject]; method.Locals = [subject, other, left, right, firstCheck, secondCheck, value]; method.AnalysisWarnings = [];
        var succeeds = mode != "different_ssa_same_register";
        Assert.That(new PathSplitFieldRead().Rewrite(read, new MatchContext(method) { Current = read }), Is.EqualTo(succeeds));
        Assert.That(subject.Type, Is.SameAs(parent));
        if (!succeeds)
        {
            Assert.That(read.Operands[1], Is.TypeOf<MemoryOperand>());
            Assert.That(method.ControlFlowGraph.Instructions.SelectMany(i => i.Operands).OfType<FieldReference>(), Is.Empty);
            return;
        }
        var host = new AggregateExecutionHarness(app, preserveInheritance: true).Emit(method); var run = host.GetMethod("Read")!;
        foreach (var fieldName in new[] { "FirstNumber", "SecondNumber" })
        {
            var type = host.Assembly.GetTypes().Single(type => type.GetField(fieldName) != null);
            var instance = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(type);
            foreach (var number in new[] { -100, 0, 50, int.MaxValue })
            {
                type.GetField(fieldName)!.SetValue(instance, number);
                Assert.That(run.Invoke(null, [instance]), Is.EqualTo(number));
            }
        }
        Assert.That(run.Invoke(null, [null]), Is.EqualTo(-1));
    }

    [TestCase("valid")] [TestCase("different_snapshot")] [TestCase("unguarded")]
    [TestCase("failed_branch_joins")]
    public void SiblingFieldsUseTheirOwnSuccessfulTestsWithoutRetypingSharedReceiver(string mode)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes; var assembly = app.Assemblies.First();
        var suffix = Guid.NewGuid().ToString("N");
        var parent = new InjectedTypeAnalysisContext(assembly, "Tests", "AbstractSource" + suffix, t.SystemObjectType, TypeAttributes.Public | TypeAttributes.Abstract);
        var leftType = new InjectedTypeAnalysisContext(assembly, "Tests", "FirstSource" + suffix, parent, TypeAttributes.Public);
        var rightType = new InjectedTypeAnalysisContext(assembly, "Tests", "SecondSource" + suffix, parent, TypeAttributes.Public);
        var arrayType = new SzArrayTypeAnalysisContext(t.SystemInt32Type);
        leftType.Fields.Add(new MetadataLayoutTestField("WrongSiblingFloat", t.SystemSingleType, FieldAttributes.Public, leftType, 24));
        leftType.Fields.Add(new MetadataLayoutTestField("FirstItems", arrayType, FieldAttributes.Public, leftType, 32));
        rightType.Fields.Add(new MetadataLayoutTestField("SecondItems", arrayType, FieldAttributes.Public, rightType, 24));
        var owner = new InjectedTypeAnalysisContext(assembly, "Tests", "Reader" + suffix, t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Read", t.SystemInt32Type, MethodAttributes.Public | MethodAttributes.Static, parent);
        var subject = new LocalVariable(method.Parameters[0].ParameterName, new(null, "X21", 1), parent) { ParameterIndex = 0 };
        var other = new LocalVariable("other", new(null, "X21", 2), parent);
        var left = new LocalVariable("left", new(null, "LEFT"), leftType);
        var right = new LocalVariable("right", new(null, "RIGHT"), rightType);
        var firstMissing = new LocalVariable("firstMissing", new(null, "C1"), t.SystemBooleanType);
        var secondMissing = new LocalVariable("secondMissing", new(null, "C2"), t.SystemBooleanType);
        var firstItems = new LocalVariable("firstItems", new(null, "V1"), arrayType);
        var secondItems = new LocalVariable("secondItems", new(null, "V2"), arrayType);
        var firstRead = new Instruction(3, OpCode.Move, firstItems, new MemoryOperand(subject, addend: 32))
            { Address = 0x2000, MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, false) };
        var secondTest = new Instruction(5, OpCode.IsInst, right, rightType, subject);
        var secondRead = new Instruction(8, OpCode.Move, secondItems, new MemoryOperand(subject, addend: 24))
            { Address = 0x3000, MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, false) };
        var fallback = new Instruction(10, OpCode.Return, new Immediate(-1));
        method.ControlFlowGraph = new([new(0, OpCode.IsInst, left, leftType, mode == "different_snapshot" ? other : subject),
            new(1, OpCode.CheckEqual, firstMissing, left, new Immediate(0)),
            new(2, OpCode.ConditionalJump, secondTest, firstMissing), firstRead, new(4, OpCode.Return, new ArrayLength(firstItems)),
            secondTest, new(6, OpCode.CheckEqual, secondMissing, right, new Immediate(0)),
            new(7, OpCode.ConditionalJump, fallback, secondMissing), secondRead, new(9, OpCode.Return, new ArrayLength(secondItems)), fallback]);
        method.ParameterLocals = [subject]; method.Locals = [subject, other, left, right, firstMissing, secondMissing, firstItems, secondItems]; method.AnalysisWarnings = [];
        var cfg = method.ControlFlowGraph;
        var guard = cfg.FindBlockByInstruction(cfg.Instructions.Single(i => i.Index == 2))!;
        if (mode == "unguarded") guard.Instructions[^1].OpCode = OpCode.Nop;
        if (mode == "failed_branch_joins")
        {
            var failure = cfg.FindBlockByInstruction(secondTest)!; var success = cfg.FindBlockByInstruction(firstRead)!;
            failure.Successors.Add(success); success.Predecessors.Add(failure);
        }
        var idiom = new SoleImplementorField();
        Assert.That(idiom.Rewrite(firstRead, new MatchContext(method) { Current = firstRead }), Is.EqualTo(mode == "valid"));
        Assert.That(subject.Type, Is.SameAs(parent), "A field on one branch cannot retype every use of its source.");
        Assert.That(firstRead.MemoryAccessSize, Is.EqualTo(8)); Assert.That(firstRead.Address, Is.EqualTo(0x2000));
        if (mode != "valid") return;
        Assert.That(idiom.Rewrite(secondRead, new MatchContext(method) { Current = secondRead }), Is.True);
        MetadataResolver.ResolveFieldOffsets(method);
        Assert.That(((FieldReference)firstRead.Operands[1]).Field, Is.SameAs(leftType.Fields[1]));
        Assert.That(((FieldReference)secondRead.Operands[1]).Field, Is.SameAs(rightType.Fields[0]));
        var emitted = new AggregateExecutionHarness(app, preserveInheritance: true).Emit(method); var run = emitted.GetMethod("Read")!;
        foreach (var member in new[] { "FirstItems", "SecondItems" })
        {
            var type = emitted.Assembly.GetTypes().Single(type => type.GetField(member) != null);
            var instance = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(type);
            foreach (var length in new[] { 0, 1, 15, 129 })
            {
                type.GetField(member)!.SetValue(instance, new int[length]);
                Assert.That(run.Invoke(null, [instance]), Is.EqualTo(length));
            }
        }
        Assert.That(run.Invoke(null, [null]), Is.EqualTo(-1));
    }
}
