using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

[NonParallelizable]
public class FixedFrameInvokerAdversarialTests
{
    private ApplicationAnalysisContext _app = null!;

    [SetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    private static LocalVariable Local(string name, TypeAnalysisContext? type = null)
        => new(name, new Register(null, name), type);

    private static Instruction Load(IOperand destination, IOperand source, int width, bool signed = false)
        => new(-1, OpCode.Move, destination, source)
        {
            MemoryAccessSize = width,
            NativeMemoryAccess = new(width, width <= 4 ? 32 : 64, signed, false, false)
        };

    private sealed record Flow(InjectedMethodAnalysisContext Method, InjectedMethodAnalysisContext Callee,
        List<Instruction> Code, Instruction Call, Instruction Read, LocalVariable Frame, LocalVariable Result);

    private Flow Make(TypeAnalysisContext resultType, TypeAnalysisContext callerReturn, int width, bool signed = false)
    {
        RuntimeLayoutContract.Attach(_app, new Dictionary<string, int>
            { ["MethodInfo.methodPointer"] = 0, ["MethodInfo.invoker_method"] = 16 },
            nativeAbis: new Dictionary<string, int> { ["InvokerMethod.signature"] = 2 });
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent",
            "InvokerAdversarial" + Guid.NewGuid().ToString("N"), _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var callee = owner.InjectMethodContext("Produce", resultType, MethodAttributes.Public | MethodAttributes.Static);
        var method = owner.InjectMethodContext("Run", callerReturn, MethodAttributes.Public | MethodAttributes.Static);
        var frame = Local("stack_-40");
        var result = Local("loadedResult", resultType);
        var info = Local("info", new RuntimeMethodInfoAnalysisContext(callee, owner.DeclaringAssembly));
        var fn = Local("fn"); var invoker = Local("invoker"); var nativeReturn = Local("nativeReturn");
        var call = new Instruction(-1, OpCode.IndirectCall, invoker, nativeReturn, fn, info,
            new Immediate(0), new Immediate(0), new AddressOf(frame))
        { CallArgumentLayout = CallArgumentLayout.NativeRegisters, NativeStackPointerOffset = -0x80 };
        var read = Load(result, frame, width, signed);
        List<Instruction> code =
        [
            new(-1, OpCode.Move, info, info.Type!),
            Load(fn, new MemoryOperand(info), 8),
            Load(invoker, new MemoryOperand(info, addend: 16), 8),
            call, read, new(-1, OpCode.Return, result)
        ];
        method.Locals = [frame, result, info, fn, invoker, nativeReturn];
        method.ParameterLocals = []; method.AnalysisWarnings = []; method.ControlFlowGraph = new(code);
        return new(method, callee, code, call, read, frame, result);
    }

    [TestCase(false)]
    [TestCase(true)]
    public void InteriorFieldObservationCannotBeLostWhenTheWholeOutputIsRecovered(bool typedProjection)
    {
        var t = _app.SystemTypes;
        var f = Make(t.SystemStringType, t.SystemStringType, 8);
        var layout = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent",
            "ContainingFrame" + Guid.NewGuid().ToString("N"), t.SystemValueTypeType,
            TypeAttributes.Public | TypeAttributes.SequentialLayout);
        layout.InjectFieldContext("Prefix", t.SystemInt64Type, FieldAttributes.Public);
        var field = layout.InjectFieldContext("Payload", t.SystemStringType, FieldAttributes.Public);
        var container = Local("stack_-48", new GenericInstanceTypeAnalysisContext(layout, []));
        var observed = Local("fieldResult", t.SystemStringType);
        var projection = new FieldReference(field, container, 8);
        var fieldRead = typedProjection ? new Instruction(-1, OpCode.Move, observed, projection) : Load(observed, projection, 8);
        f.Code.Insert(f.Code.IndexOf(f.Read) + 1, fieldRead);
        f.Code[^1].SetOperand(0, observed);
        f.Method.Locals.AddRange([container, observed]);
        f.Method.ControlFlowGraph = new(f.Code);

        Assert.That(RuntimeInvokerRecovery.Run(f.Method), Is.False);
        Assert.That(f.Call.OpCode, Is.EqualTo(OpCode.IndirectCall));
        Assert.That(f.Read.Operands[1], Is.SameAs(f.Frame));
        Assert.That(fieldRead.Operands[1], Is.SameAs(projection));
    }

    [Test]
    public void InteriorMemoryObservationOfPartOfTheOutputMustNotBeIgnored()
    {
        var t = _app.SystemTypes;
        var f = Make(t.SystemStringType, t.SystemInt32Type, 8);
        var layout = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent",
            "MemoryContainingFrame" + Guid.NewGuid().ToString("N"), t.SystemValueTypeType,
            TypeAttributes.Public | TypeAttributes.SequentialLayout);
        layout.InjectFieldContext("Prefix", t.SystemInt64Type, FieldAttributes.Public);
        layout.InjectFieldContext("Payload", t.SystemStringType, FieldAttributes.Public);
        var container = Local("stack_-48", new GenericInstanceTypeAnalysisContext(layout, []));
        var observed = Local("partialResult", t.SystemInt32Type);
        // AddressOffsetFolding represents an interior value-type address with the
        // struct local as the memory base. Its physical +8 is stack_-40.
        var projection = new MemoryOperand(container, addend: 8);
        var partialRead = Load(observed, projection, 4);
        f.Code.Insert(f.Code.IndexOf(f.Read) + 1, partialRead);
        f.Code[^1].SetOperand(0, observed);
        f.Method.Locals.AddRange([container, observed]);
        f.Method.ControlFlowGraph = new(f.Code);

        Assert.That(RuntimeInvokerRecovery.Run(f.Method), Is.False);
        Assert.That(f.Call.OpCode, Is.EqualTo(OpCode.IndirectCall));
        Assert.That(f.Read.Operands[1], Is.SameAs(f.Frame));
        Assert.That(partialRead.Operands[1], Is.EqualTo(projection));
    }

    [Test]
    public void MemoryStoreAddressStillReadsTheReferenceWrittenToTheOutputFrame()
    {
        var t = _app.SystemTypes;
        var objectType = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent",
            "ReturnedObject" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        objectType.InjectFieldContext("Value", t.SystemInt32Type, FieldAttributes.Public);
        var f = Make(objectType, objectType, 8);
        f.Frame.Type = objectType;
        var address = new MemoryOperand(f.Frame, addend: 16);
        var fieldWrite = Load(address, new Immediate(7), 4);
        // The native store writes the returned object's field, but reads the
        // reference stored in stack_-40 to obtain its destination address.
        f.Code.Insert(f.Code.IndexOf(f.Read) + 1, fieldWrite);
        f.Method.ControlFlowGraph = new(f.Code);

        Assert.That(RuntimeInvokerRecovery.Run(f.Method), Is.False);
        Assert.That(f.Call.OpCode, Is.EqualTo(OpCode.IndirectCall));
        Assert.That(f.Read.Operands[1], Is.SameAs(f.Frame));
        Assert.That(fieldWrite.Operands[0], Is.EqualTo(address));
    }

    [TestCase("int32", false)]
    [TestCase("int32", true)]
    [TestCase("sbyte", false)]
    [TestCase("int16", false)]
    public void SignedManagedResultKeepsTheZeroExtendedNativeWRegisterForWideConsumers(string kind, bool explicitConvert)
    {
        var t = _app.SystemTypes;
        var resultType = kind switch
        {
            "sbyte" => t.SystemSByteType,
            "int16" => t.SystemInt16Type,
            _ => t.SystemInt32Type
        };
        var width = kind == "sbyte" ? 1 : kind == "int16" ? 2 : 4;
        var f = Make(resultType, t.SystemInt64Type, width, width < 4);
        f.Result.Type = t.SystemUInt32Type;
        f.Read.IntegerMoveWidth = 32;
        if (explicitConvert)
        {
            var wide = Local("wideResult", t.SystemInt64Type);
            f.Code.Insert(f.Code.Count - 1, new(-1, OpCode.Convert, wide, t.SystemInt64Type, f.Result));
            f.Code[^1].SetOperand(0, wide);
            f.Method.Locals.Add(wide);
            f.Method.ControlFlowGraph = new(f.Code);
        }

        Assert.That(RuntimeInvokerRecovery.Run(f.Method), Is.True);
        SsaSimplifier.Run(f.Method);
        Simplifier.Simplify(f.Method);
        var harness = new AggregateExecutionHarness(_app);
        var target = harness.Method(f.Callee);
        target.CilMethodBody = new CilMethodBody();
        target.CilMethodBody.Instructions.Add(CilOpCodes.Ldc_I4_M1);
        target.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var run = harness.Emit(f.Method).GetMethod("Run")!;
        Assert.That(run.Invoke(null, []), Is.EqualTo(4294967295L),
            "LDR/LDRSB/LDRSH into W defines all 32 bits, and reading X subsequently zero-extends that word.");
    }
}
