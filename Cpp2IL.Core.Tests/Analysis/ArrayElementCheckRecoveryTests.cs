using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;

namespace Cpp2IL.Core.Tests.Analysis;

public class ArrayElementCheckRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private sealed record Flow(MethodAnalysisContext Method, Instruction Allocation, Instruction Check, Instruction Store,
        LocalVariable Array, LocalVariable Input, LocalVariable Index, LocalVariable Result);

    private Flow Build(string valueKind = "parameter")
    {
        var t = _app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "Checks" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var arrayType = new SzArrayTypeAnalysisContext(t.SystemStringType);
        var method = owner.InjectMethodContext("Store", arrayType, MethodAttributes.Public | MethodAttributes.Static, t.SystemStringType, t.SystemInt32Type);
        var input = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "ARG0"), t.SystemStringType) { ParameterIndex = 0 };
        var index = new LocalVariable(method.Parameters[1].ParameterName, new Register(null, "ARG1"), t.SystemInt32Type) { ParameterIndex = 1 };
        var array = new LocalVariable("array", new Register(null, "ARRAY"), arrayType);
        var result = new LocalVariable("unused", new Register(null, "RESULT"));
        IOperand value = valueKind == "literal" ? new StringLiteral("hello") : valueKind == "null" ? new Immediate(0) : input;
        var allocation = new Instruction(0, OpCode.NewArr, array, arrayType, new Immediate(2)) { Address = 0x2000 };
        var summary = Isil.Arm64NativeHelperSummaryTests.ValidSummary();
        var check = new Instruction(2, OpCode.Call, new Immediate(0x1000), result, array, value)
        { Address = 0x2008, NativePrototype = summary.Prototype, NativeHelperSummary = summary, CallArgumentLayout = CallArgumentLayout.Signature };
        var store = new Instruction(3, OpCode.Move, new ArrayAccess(array, index), value) { Address = 0x200C };
        method.ControlFlowGraph = new([allocation, new(1, OpCode.Jump, check), check, store, new(4, OpCode.Return, array)]);
        method.ParameterLocals = [input, index]; method.Locals = [input, index, array, result]; method.AnalysisWarnings = [];
        return new(method, allocation, check, store, array, input, index, result);
    }

    [TestCase("parameter")] [TestCase("literal")] [TestCase("null")]
    public void AcrossBlocksProvedCheckDisappearsButStoreAndBoundsRemain(string kind)
    {
        var f = Build(kind);
        ArrayRecovery.Run(f.Method);
        Assert.That(f.Check.OpCode, Is.EqualTo(OpCode.Nop));
        Assert.That(f.Check.Address, Is.EqualTo(0x2008UL));
        Assert.That(f.Store.Operands[0], Is.TypeOf<ArrayAccess>());
        var once = f.Method.ControlFlowGraph!.Instructions.Select(i => i.ToString()).ToArray();
        ArrayRecovery.Run(f.Method);
        Assert.That(f.Method.ControlFlowGraph.Instructions.Select(i => i.ToString()), Is.EqualTo(once));
        DeadCodeEliminator.Run(f.Method); LocalVariables.RemoveUnused(f.Method);
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Store")!;
        foreach (var value in new string?[] { null, "", "text" })
        foreach (var index in new[] { 0, 1 })
        {
            var actual = (string?[])run.Invoke(null, [value, index])!;
            Assert.That(actual.Length, Is.EqualTo(2));
            Assert.That(actual[index], Is.EqualTo(kind == "literal" ? "hello" : kind == "null" ? null : value));
        }
        Assert.That(() => run.Invoke(null, ["x", 2]), Throws.TypeOf<TargetInvocationException>().With.InnerException.TypeOf<IndexOutOfRangeException>());
        Assert.That(() => run.Invoke(null, ["x", -1]), Throws.TypeOf<TargetInvocationException>().With.InnerException.TypeOf<IndexOutOfRangeException>());
    }

    [Test]
    public void ResolvedProducerCallStillExecutesAfterItsCheckIsProved()
    {
        var f = Build(); var t = _app.SystemTypes;
        var producer = ((InjectedTypeAnalysisContext)f.Method.DeclaringType!).InjectMethodContext("Produce", t.SystemStringType, MethodAttributes.Public | MethodAttributes.Static, t.SystemStringType);
        var value = new LocalVariable("produced", new Register(null, "PRODUCED"), t.SystemStringType); f.Method.Locals.Add(value);
        var call = new Instruction(6, OpCode.Call, producer, value, f.Input) { CallArgumentLayout = CallArgumentLayout.Signature };
        var block = f.Method.ControlFlowGraph!.Blocks.Single(b => b.Instructions.Contains(f.Check)); block.Instructions.Insert(0, call);
        f.Check.SetOperand(3, value); f.Store.SetOperand(1, value);
        ArrayRecovery.Run(f.Method);
        Assert.That(f.Check.OpCode, Is.EqualTo(OpCode.Nop));
        Assert.That(call.OpCode, Is.EqualTo(OpCode.Call));
        var harness = new AggregateExecutionHarness(_app); var definition = harness.Method(producer);
        definition.CilMethodBody = new CilMethodBody();
        definition.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        definition.CilMethodBody.Instructions.Add(CilOpCodes.Callvirt, definition.DeclaringModule!.DefaultImporter.ImportMethod(typeof(string).GetMethod("ToUpperInvariant", Type.EmptyTypes)!));
        definition.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var run = harness.Emit(f.Method).GetMethod("Store")!;
        Assert.That(((string[])run.Invoke(null, ["mixed", 0])!)[0], Is.EqualTo("MIXED"));
        Assert.That(() => run.Invoke(null, [null, 0]), Throws.TypeOf<TargetInvocationException>().With.InnerException.TypeOf<NullReferenceException>());
    }

    [TestCase("no-evidence")] [TestCase("abi-only")] [TestCase("wrong-target")] [TestCase("used-result")]
    [TestCase("read-result")] [TestCase("untyped-producer")] [TestCase("consumer-only")]
    [TestCase("parameter-array")] [TestCase("covariant-array")] [TestCase("narrow-copy")]
    [TestCase("escaped-array")] [TestCase("reassigned-array")] [TestCase("late-allocation")]
    [TestCase("native-registers")] [TestCase("escaped-value")] [TestCase("escaped-null-copy")]
    [TestCase("unknown-call-result")] [TestCase("folded-field")] [TestCase("folded-element")]
    [TestCase("escaped-array-copy")] [TestCase("phi-array")]
    public void UnprovedCallsArePreserved(string kind)
    {
        var f = Build(); var cfg = f.Method.ControlFlowGraph!;
        var block = cfg.Blocks.Single(b => b.Instructions.Contains(f.Check));
        var pre = cfg.Blocks.Single(b => b.Instructions.Contains(f.Allocation));
        switch (kind)
        {
            case "no-evidence": f.Check.NativeHelperSummary = null; break;
            case "abi-only": f.Check.NativeHelperSummary = new(f.Check.NativePrototype!, [0x1000]); break;
            case "wrong-target": f.Check.SetOperand(0, new Immediate(0x1004)); break;
            case "used-result": block.Instructions.Insert(1, new(6, OpCode.Return, f.Result)); break;
            case "read-result": block.Instructions.Insert(1, new(6, OpCode.ReadCallResult, f.Result, f.Check, new Immediate(0))); break;
            case "untyped-producer": f.Input.ParameterIndex = -1; f.Method.ParameterLocals.Remove(f.Input); break;
            case "consumer-only": f.Method.Parameters[0].ParameterType = _app.SystemTypes.SystemObjectType; break;
            case "parameter-array": f.Allocation.OpCode = OpCode.Nop; f.Allocation.SetOperands(); break;
            case "covariant-array": f.Allocation.SetOperand(1, new SzArrayTypeAnalysisContext(_app.SystemTypes.SystemTypeType)); break;
            case "narrow-copy": case "escaped-array-copy":
                var copy = new LocalVariable("copy", new Register(null, "COPY"), f.Array.Type); f.Method.Locals.Add(copy);
                block.Instructions.Insert(0, new(6, OpCode.Move, copy, f.Array) { IntegerMoveWidth = kind == "narrow-copy" ? 32 : 64 });
                if (kind == "escaped-array-copy") block.Instructions.Insert(1, new(7, OpCode.CallVoid, new Immediate(123), new AddressOf(copy)));
                f.Check.SetOperand(2, copy); break;
            case "escaped-array": block.Instructions.Insert(0, new(6, OpCode.CallVoid, new Immediate(123), new AddressOf(f.Array))); break;
            case "reassigned-array": block.Instructions.Insert(0, new(6, OpCode.Move, f.Array, new Immediate(0))); break;
            case "late-allocation": pre.Instructions.Remove(f.Allocation); block.Instructions.Insert(1, f.Allocation); break;
            case "native-registers": f.Check.CallArgumentLayout = CallArgumentLayout.NativeRegisters; break;
            case "escaped-value": block.Instructions.Insert(0, new(6, OpCode.CallVoid, new Immediate(123), new AddressOf(f.Input))); break;
            case "escaped-null-copy":
                var nil = new LocalVariable("nil", new Register(null, "NIL"), _app.SystemTypes.SystemStringType); f.Method.Locals.Add(nil);
                block.Instructions.InsertRange(0, [new(6, OpCode.Move, nil, new Immediate(0)), new(7, OpCode.CallVoid, new Immediate(123), new AddressOf(nil))]);
                f.Check.SetOperand(3, nil); break;
            case "unknown-call-result":
                var unknown = new LocalVariable("unknown", new Register(null, "UNKNOWN"), _app.SystemTypes.SystemStringType); f.Method.Locals.Add(unknown);
                block.Instructions.Insert(0, new(6, OpCode.Call, new Immediate(123), unknown)); f.Check.SetOperand(3, unknown); break;
            case "folded-field":
                var field = ((InjectedTypeAnalysisContext)f.Method.DeclaringType!).InjectFieldContext("Text", _app.SystemTypes.SystemStringType, FieldAttributes.Public);
                f.Check.SetOperand(3, new FieldReference(field, f.Input, 0)); break;
            case "folded-element": f.Check.SetOperand(3, new ArrayAccess(f.Array, f.Index)); break;
            case "phi-array":
                var joined = new LocalVariable("joined", new Register(null, "JOINED"), f.Array.Type); f.Method.Locals.Add(joined);
                block.Instructions.Insert(0, new(7, OpCode.Phi, joined, f.Array, new Immediate(0))); f.Check.SetOperand(2, joined); break;
        }
        ArrayRecovery.Run(f.Method);
        Assert.That(f.Check.OpCode, Is.EqualTo(OpCode.Call));
        Assert.That(f.Check.NativeHelperSummary, kind == "no-evidence" ? Is.Null : Is.Not.Null);
    }
}
