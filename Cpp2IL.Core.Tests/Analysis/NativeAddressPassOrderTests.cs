using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

[NonParallelizable]
public class NativeAddressPassOrderTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    private static LocalVariable Local(string name, TypeAnalysisContext? type = null)
        => new(name, new Register(null, name), type);

    private InjectedMethodAnalysisContext Method(TypeAnalysisContext result, params TypeAnalysisContext[] parameters)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "AddressOrder" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", result, MethodAttributes.Public | MethodAttributes.Static, parameters);
        method.ParameterLocals = method.Parameters.Select((p, i) => new LocalVariable(p.ParameterName,
            new Register(null, "ARG" + i), p.ParameterType) { ParameterIndex = i }).ToList();
        method.AnalysisWarnings = [];
        return method;
    }

    private static Instruction Move(IOperand destination, IOperand source)
        => new(-1, OpCode.Move, destination, source) { IntegerMoveWidth = 64, Address = 0x1000 };

    private static void Body(MethodAnalysisContext method, params Instruction[] code)
    {
        for (var i = 0; i < code.Length; i++) code[i].Index = i;
        method.ControlFlowGraph = new(code.ToList());
        method.DominatorInfo = new(method.ControlFlowGraph);
        method.Locals = code.SelectMany(i => i.Operands.SelectMany(OperandLocals.Read))
            .Concat(method.ParameterLocals).Distinct().ToList();
    }

    [TestCase(false)]
    [TestCase(true)]
    public void ProductionTailResolvesLateReferenceStoreBeforeTypingCapturedFrameAddress(bool readThroughRefParameter)
    {
        var queue = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Queue" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = Method(_app.SystemTypes.SystemObjectType,
            readThroughRefParameter ? new ByRefTypeAnalysisContext(queue) : queue);
        var frame = Local("stack_-80_v1");
        var address = Local("capturedAddress");
        var pointerSlot = Local("stack_-88_v1");
        var reader = Local("reader");
        var result = Local("result", _app.SystemTypes.SystemObjectType);
        IOperand laterValue = readThroughRefParameter ? new MemoryOperand(method.ParameterLocals[0]) : method.ParameterLocals[0];
        Body(method,
            Move(address, new AddressOf(frame)),
            Move(pointerSlot, address),
            Move(frame, laterValue),
            Move(reader, pointerSlot),
            Move(result, new MemoryOperand(reader)),
            new(-1, OpCode.Return, result));

        // This is the real early fallback boundary: the address is visible before
        // the following managed propagation has learned what the frame cell holds.
        LocalVariables.TypeAddressedLocals(method);
        UntypedLocalFallback.Run(method);
        Assert.That(frame.Type, Is.Null);
        Assert.That(address.Type, Is.Null);
        Assert.That(pointerSlot.Type, Is.Null);

        // Run the same post-SSA fixed point and final passes that Analyze uses,
        // including the final native fallback, rather than imitating their order.
        method.RunPostSsaAnalysis();
        Assert.That(frame.Type, Is.SameAs(queue));
        foreach (var pointer in new[] { address, pointerSlot, reader })
        {
            Assert.That(pointer.Type, Is.TypeOf<ByRefTypeAnalysisContext>(), pointer.Name);
            Assert.That(((ByRefTypeAnalysisContext)pointer.Type!).ElementType, Is.SameAs(queue), pointer.Name);
        }
        Assert.That(method.Locals.Any(l => l.Type?.FullName is "System.IntPtr" or "System.UIntPtr" or "System.Int64"), Is.False);

        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        var parameterType = run.GetParameters()[0].ParameterType;
        var value = Activator.CreateInstance(parameterType.IsByRef ? parameterType.GetElementType()! : parameterType)!;
        var arguments = new object?[] { value };
        Assert.That(run.Invoke(null, arguments), Is.SameAs(value));
        Assert.That(arguments[0], Is.SameAs(value));
        Assert.That(run.Invoke(null, new object?[] { null }), Is.Null);
    }

    [TestCase(false)]
    [TestCase(true)]
    public void IntegerFallbackDoesNotUseNativePointerCopiesPhisOrArithmeticAsIntegerRoots(bool unsigned)
    {
        var pointerType = unsigned ? _app.SystemTypes.SystemUIntPtrType : _app.SystemTypes.SystemIntPtrType;
        var method = Method(_app.SystemTypes.SystemVoidType, pointerType);
        var source = method.ParameterLocals[0];
        var copy = Local("copy");
        var slot = Local("stack_-88_v1");
        var offset = Local("offset");
        var masked = Local("masked");
        var merge = Local("merge");
        var comparison = Local("comparison");
        Body(method, Move(copy, source), Move(slot, copy),
            new(-1, OpCode.Add, offset, copy, new Immediate(8)) { IntegerArithmeticWidth = 64 },
            new(-1, OpCode.And, masked, source, new Immediate(-8)) { IntegerArithmeticWidth = 64 },
            new(-1, OpCode.Phi, merge, source, copy),
            new(-1, OpCode.CheckNotEqual, comparison, source, new Immediate(0)),
            new(-1, OpCode.Return));

        UntypedLocalFallback.Run(method);
        foreach (var candidate in new[] { copy, slot, offset, masked, merge })
            Assert.That(candidate.Type, Is.Null, candidate.Name);
        Assert.That(source.Type, Is.SameAs(pointerType));
        Assert.That(comparison.Type, Is.SameAs(_app.SystemTypes.SystemBooleanType));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void ProductionTailPreservesNativePointerIdentityAcrossFrameCopy(bool unsigned)
    {
        var pointerType = unsigned ? _app.SystemTypes.SystemUIntPtrType : _app.SystemTypes.SystemIntPtrType;
        var method = Method(pointerType, pointerType);
        var slot = Local("stack_-88_v1");
        var copy = Local("copy");
        Body(method, Move(slot, method.ParameterLocals[0]), Move(copy, slot), new(-1, OpCode.Return, copy));

        method.RunPostSsaAnalysis();
        Assert.That(slot.Type, Is.SameAs(pointerType));
        Assert.That(copy.Type, Is.SameAs(pointerType));
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        object input = unsigned ? (object)new UIntPtr(0xFEDCBA9876543210UL) : new IntPtr(unchecked((long)0xFEDCBA9876543210UL));
        Assert.That(run.Invoke(null, [input]), Is.EqualTo(input));
    }

    [Test]
    public void ProductionTailStillTypesSurvivingProvenNativeArithmetic()
    {
        var t = _app.SystemTypes;
        var method = Method(t.SystemVoidType, t.SystemIntPtrType, t.SystemInt64Type);
        var advanced = Local("advanced");
        Body(method,
            new(-1, OpCode.Add, advanced, method.ParameterLocals[0], method.ParameterLocals[1])
                { IntegerArithmeticWidth = 64, Address = 0x1000 },
            new(-1, OpCode.WriteMemory, t.SystemInt64Type, new MemoryOperand(advanced), new Immediate(0))
                { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, false) },
            new(-1, OpCode.Return));
        UntypedLocalFallback.Run(method);
        Assert.That(advanced.Type, Is.Null);

        method.RunPostSsaAnalysis();
        Assert.That(advanced.Type, Is.SameAs(t.SystemIntPtrType));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void IntegerFallbackStillAcceptsActualWideIntegerRoots(bool unsigned)
    {
        var integerType = unsigned ? _app.SystemTypes.SystemUInt64Type : _app.SystemTypes.SystemInt64Type;
        var method = Method(_app.SystemTypes.SystemVoidType, integerType);
        var copy = Local("copy");
        Body(method, Move(copy, method.ParameterLocals[0]), new(-1, OpCode.Return));
        UntypedLocalFallback.Run(method);
        Assert.That(copy.Type, Is.SameAs(_app.SystemTypes.SystemInt64Type));
    }
}
