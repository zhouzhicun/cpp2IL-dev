using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

[NonParallelizable]
public class FixedFrameInvokerLifetimeTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static LocalVariable Local(string name, TypeAnalysisContext? type = null, int version = -1)
        => new(name, new Register(null, name, version), type);
    private static Instruction Store(IOperand destination, IOperand value, int width = 8)
        => new(-1, OpCode.Move, destination, value)
        { MemoryAccessSize = width, NativeMemoryAccess = new(width, width <= 4 ? 32 : 64, false, false, false) };

    private sealed record Fixture(InjectedMethodAnalysisContext Method, InjectedMethodAnalysisContext First,
        InjectedMethodAnalysisContext Second, List<Instruction> Code, Instruction Producer, Instruction Consumer,
        Instruction Read, Instruction Metadata, List<Instruction> Stores, LocalVariable Frame);

    private Fixture Create()
    {
        RuntimeLayoutContract.Attach(_app, new Dictionary<string, int>
            { ["MethodInfo.methodPointer"] = 0, ["MethodInfo.invoker_method"] = 16 },
            nativeAbis: new Dictionary<string, int> { ["InvokerMethod.signature"] = 2 });
        var text = _app.SystemTypes.SystemStringType;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "FrameLifetime" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var first = owner.InjectMethodContext("First", text, MethodAttributes.Public | MethodAttributes.Static, text);
        var second = owner.InjectMethodContext("Second", text, MethodAttributes.Public | MethodAttributes.Static,
            Enumerable.Repeat<TypeAnalysisContext>(text, 4).ToArray());
        var method = owner.InjectMethodContext("Run", text, MethodAttributes.Public | MethodAttributes.Static,
            Enumerable.Repeat<TypeAnalysisContext>(text, 5).ToArray());
        var inputs = Enumerable.Range(0, 5).Select(i =>
            new LocalVariable(method.Parameters[i].ParameterName, new Register(null, "input" + i), text) { ParameterIndex = i }).ToList();
        method.ParameterLocals = inputs;
        method.Locals = [.. inputs]; method.AnalysisWarnings = [];
        List<Instruction> code = [];
        var args = Local("stack_-10", version: 1);
        var output = Local("stack_-40", version: 2);
        var result = Local("firstResult", text);
        method.Locals.AddRange([args, output, result]);
        code.Add(Store(args, inputs[0]));
        Instruction Call(InjectedMethodAnalysisContext target, string prefix, LocalVariable arguments, LocalVariable frame)
        {
            var info = Local(prefix + "Info", new RuntimeMethodInfoAnalysisContext(target, owner.DeclaringAssembly));
            var fn = Local(prefix + "Fn"); var invoker = Local(prefix + "Invoker"); var resultRegister = Local(prefix + "NativeResult");
            method.Locals.AddRange([info, fn, invoker, resultRegister]);
            code.Add(new(-1, OpCode.Move, info, info.Type!));
            code.Add(Store(fn, new MemoryOperand(info)));
            code.Add(Store(invoker, new MemoryOperand(info, addend: 16)));
            var call = new Instruction(-1, OpCode.IndirectCall, invoker, resultRegister, fn, info, new Immediate(0),
                new AddressOf(arguments), new AddressOf(frame)) { CallArgumentLayout = CallArgumentLayout.NativeRegisters };
            code.Add(call); return call;
        }
        var producer = Call(first, "first", args, output);
        var read = Store(result, output); code.Add(read);
        var reused = Enumerable.Range(0, 4).Select(i => Local("stack_-" + (0x40 - i * 8).ToString("X"), version: 10 + i)).ToArray();
        var stores = reused.Select((slot, i) => Store(slot, inputs[i + 1])).ToList();
        code.AddRange(stores); method.Locals.AddRange(reused);
        var secondFrame = Local("stack_-90", version: 20); var secondResult = Local("secondResult", text);
        method.Locals.AddRange([secondFrame, secondResult]);
        var metadataIndex = code.Count;
        var consumer = Call(second, "second", reused[0], secondFrame);
        code.Add(Store(secondResult, secondFrame));
        code.Add(new(-1, OpCode.Return, result));
        method.ControlFlowGraph = new(code);
        return new(method, first, second, code, producer, consumer, read, code[metadataIndex], stores, output);
    }

    [TestCase(false)] [TestCase(true)]
    public void FourStoresReuseOneOldResultSlotWithoutChangingItsManagedSnapshot(bool crossBlock)
    {
        var f = Create();
        if (crossBlock) f.Code.Insert(f.Code.IndexOf(f.Stores[0]), new(-1, OpCode.Jump, f.Stores[0]));
        f.Method.ControlFlowGraph = new(f.Code);
        Assert.That(RuntimeInvokerRecovery.Run(f.Method), Is.True);
        Assert.That(f.Producer.OpCode, Is.EqualTo(OpCode.Nop));
        Assert.That(f.Consumer.OpCode, Is.EqualTo(OpCode.Nop));
        Assert.That(f.Read.Operands[1], Is.TypeOf<LocalVariable>());
        var calls = f.Method.ControlFlowGraph.Instructions.Where(i => i.OpCode == OpCode.Call).ToArray();
        Assert.That(calls, Has.Length.EqualTo(2));
        Assert.That(calls[0].Operands[1], Is.Not.SameAs(calls[1].Operands[1]));
        Assert.That(f.Read.Operands[1], Is.SameAs(calls[0].Operands[1]));
        SsaSimplifier.Run(f.Method); Simplifier.Simplify(f.Method);

        var harness = new AggregateExecutionHarness(_app);
        var counter = new FieldDefinition("SecondCalls", AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes.Public
            | AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes.Static, new FieldSignature(harness.Signature(_app.SystemTypes.SystemInt32Type)));
        harness.Owner.Fields.Add(counter);
        var first = harness.Method(f.First); first.CilMethodBody = new CilMethodBody();
        first.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0); first.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var second = harness.Method(f.Second); second.CilMethodBody = new CilMethodBody();
        var il = second.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldsfld, counter); il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stsfld, counter);
        il.Add(CilOpCodes.Ldarg_3); il.Add(CilOpCodes.Ret);
        var generated = harness.Emit(f.Method);
        var oldResult = new string('a', 4);
        Assert.That(generated.GetMethod("Run")!.Invoke(null, [oldResult, "b", "c", "d", "new result"]), Is.SameAs(oldResult));
        Assert.That(generated.GetField("SecondCalls")!.GetValue(null), Is.EqualTo(1));
    }

    [TestCase("missing-byte-range")] [TestCase("partial-old-output")] [TestCase("unknown-call")]
    [TestCase("ordered-write")] [TestCase("ordered-read")] [TestCase("one-branch-only")]
    [TestCase("write-before-producer")] [TestCase("unknown-store-width")]
    public void IncompleteOrInvalidatedLaterLifetimeCannotApproveTheOldResult(string variant)
    {
        var f = Create();
        switch (variant)
        {
            case "missing-byte-range": f.Code.Remove(f.Stores[3]); break;
            case "partial-old-output":
                f.Stores[0].MemoryAccessSize = 4; f.Stores[0].NativeMemoryAccess = new(4, 32, false, false, false); break;
            case "unknown-call": f.Code.Insert(f.Code.IndexOf(f.Metadata), new(-1, OpCode.CallVoid, new Immediate(0x5000))); break;
            case "ordered-write": f.Stores[2].NativeMemoryAccess = new(8, 64, false, false, true); break;
            case "ordered-read":
                f.Code.Insert(f.Code.IndexOf(f.Metadata), new(-1, OpCode.Move, Local("observed"), new Immediate(0))
                    { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, true) }); break;
            case "one-branch-only":
                f.Code.Insert(f.Code.IndexOf(f.Stores[0]), new(-1, OpCode.ConditionalJump, f.Stores[1], Local("condition", _app.SystemTypes.SystemBooleanType)));
                break;
            case "write-before-producer":
                f.Code.Remove(f.Stores[1]); f.Code.Insert(0, f.Stores[1]); break;
            case "unknown-store-width": f.Stores[2].MemoryAccessSize = 0; f.Stores[2].NativeMemoryAccess = null; break;
        }
        f.Method.ControlFlowGraph = new(f.Code);
        RuntimeInvokerRecovery.Run(f.Method);
        Assert.That(f.Producer.OpCode, Is.EqualTo(OpCode.IndirectCall));
        Assert.That(f.Read.MemoryAccessSize, Is.EqualTo(8));
        Assert.That(f.Read.Operands[1], Is.SameAs(f.Frame));
    }

    [Test]
    public void ReusingStorageWithinTheSameCallIsStillRejected()
    {
        var f = Create();
        f.Code[0].SetOperand(0, f.Frame);
        f.Producer.SetOperand(5, new AddressOf(f.Frame));
        f.Method.ControlFlowGraph = new(f.Code);
        RuntimeInvokerRecovery.Run(f.Method);
        Assert.That(f.Producer.OpCode, Is.EqualTo(OpCode.IndirectCall));
        Assert.That(f.Read.Operands[1], Is.SameAs(f.Frame));
    }
}
