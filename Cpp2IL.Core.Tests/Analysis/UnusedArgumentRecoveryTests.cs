using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Tests.Analysis;

public class UnusedArgumentRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private InjectedTypeAnalysisContext Owner() => new(_app.Assemblies.First(), "Independent", "ArgumentOwner", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
    private MethodAnalysisContext Method(InjectedTypeAnalysisContext owner, string name, TypeAnalysisContext result, params TypeAnalysisContext[] parameters)
        => owner.InjectMethodContext(name, result, MethodAttributes.Public | MethodAttributes.Static, parameters);
    private static LocalVariable Local(string name, TypeAnalysisContext type) => new(name, new Register(null, name), type);

    [TestCase("field", true, true, true)] [TestCase("field", false, true, false)]
    [TestCase("field", true, false, false)] [TestCase("reference-field", true, true, false)]
    [TestCase("word", false, true, true)] [TestCase("wide", false, true, false)]
    public void StaleScalarArgumentsRequireNativeNoReadAndPreservedEvaluation(string source, bool retained, bool unused, bool expected)
    {
        var owner = Owner(); var t = _app.SystemTypes;
        var method = Method(owner, "Flow", t.SystemVoidType, owner, t.SystemInt32Type);
        var target = Method(owner, "Unused", t.SystemVoidType, t.SystemObjectType);
        var consume = Method(owner, "Observed", t.SystemVoidType, source == "reference-field" ? t.SystemObjectType : t.SystemInt32Type);
        var input = Local("input", owner); var number = Local("number", t.SystemInt32Type);
        // Deliberately misleading inferred type: proof must use the producer, not this tag.
        var value = Local("stale", t.SystemObjectType);
        Instruction producer;
        if (source.EndsWith("field"))
        {
            var field = owner.InjectFieldContext("Value", source == "reference-field" ? t.SystemObjectType : t.SystemInt32Type, FieldAttributes.Public);
            producer = new(0, OpCode.Move, value, new FieldReference(field, input, 0));
        }
        else producer = new(0, OpCode.Subtract, value, number, new Immediate(1)) { IntegerArithmeticWidth = source == "word" ? 32 : 64 };
        var call = new Instruction(2, OpCode.CallVoid, target, value);
        List<Instruction> body = [producer];
        if (retained) body.Add(new(1, OpCode.CallVoid, consume, value));
        body.AddRange([call, new(3, OpCode.Return)]);
        method.ControlFlowGraph = new(body); method.ParameterLocals = [input, number]; method.Locals = [input, number, value];
        Assert.That(UnusedArgumentRecovery.Run(method, new(), (_, _) => unused), Is.EqualTo(expected));
        Assert.That(call.Operands[1], Is.EqualTo(expected ? (IOperand)new Immediate(0) : value));
        Assert.That(method.ControlFlowGraph.Instructions.Contains(producer), Is.True);
    }

    [TestCase("integer")] [TestCase("reference")] [TestCase("pair")]
    public void EveryIntegerLaneMustBeUnreadAndParameterTypeSuppliesTheDefault(string kind)
    {
        var owner = Owner();
        TypeAnalysisContext parameter = kind == "reference" ? _app.SystemTypes.SystemObjectType : _app.SystemTypes.SystemInt32Type;
        if (kind == "pair")
        {
            var record = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "TwoLanes", _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
            record.InjectFieldContext("A", _app.SystemTypes.SystemInt64Type, FieldAttributes.Public);
            record.InjectFieldContext("B", _app.SystemTypes.SystemInt64Type, FieldAttributes.Public);
            parameter = new GenericInstanceTypeAnalysisContext(record, []);
        }
        var target = Method(owner, "Consume", _app.SystemTypes.SystemVoidType, parameter);
        var method = Method(owner, "Flow", _app.SystemTypes.SystemVoidType, _app.SystemTypes.SystemInt64Type);
        var value = Local("input", _app.SystemTypes.SystemInt64Type);
        var call = new Instruction(1, OpCode.CallVoid, target, value);
        method.ParameterLocals = [value]; method.Locals = [value]; method.ControlFlowGraph = new ISILControlFlowGraph([call, new(2, OpCode.Return)]);
        var checkedRegisters = new List<int>();
        if (kind == "pair") Assert.That(UnusedArgumentRecovery.Run(method, new(), (_, register) => register == 0), Is.False);
        Assert.That(UnusedArgumentRecovery.Run(method, new(), (_, register) => { checkedRegisters.Add(register); return true; }), Is.True);
        Assert.That(checkedRegisters, Is.EqualTo(kind == "pair" ? new[] { 0, 1 } : new[] { 0 }));
        Assert.That(call.Operands[1], Is.EqualTo(new Immediate(0)));
        Assert.That(UnusedArgumentRecovery.Run(method, new(), (_, _) => throw new Exception("idempotence")), Is.False);
    }

    [TestCase("read")] [TestCase("virtual")] [TestCase("interface")] [TestCase("byref")] [TestCase("pointer")]
    [TestCase("missing")] [TestCase("indirect")] [TestCase("unknown_target")] [TestCase("stack")]
    [TestCase("memory")] [TestCase("field")] [TestCase("array")] [TestCase("ordered")]
    [TestCase("unknown_value")] [TestCase("multiple_definitions")]
    public void UnknownUsesAndObservableEvaluationArePreserved(string kind)
    {
        var owner = Owner();
        if (kind == "interface") owner.Attributes |= TypeAttributes.Interface | TypeAttributes.Abstract;
        TypeAnalysisContext type = kind switch
        {
            "byref" => new ByRefTypeAnalysisContext(_app.SystemTypes.SystemInt32Type),
            "pointer" => new PointerTypeAnalysisContext(_app.SystemTypes.SystemInt32Type),
            _ => _app.SystemTypes.SystemInt32Type,
        };
        var target = owner.InjectMethodContext("Consume", _app.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.Static | (kind == "virtual" ? MethodAttributes.Virtual : 0),
            Enumerable.Repeat(type, kind == "stack" ? 9 : 1).ToArray());
        var method = Method(owner, "Flow", _app.SystemTypes.SystemVoidType, _app.SystemTypes.SystemObjectType);
        var input = Local("input", _app.SystemTypes.SystemObjectType); var value = Local("value", type);
        method.ParameterLocals = [input]; method.Locals = [input, value];
        var args = Enumerable.Repeat<IOperand>(new Immediate(0), target.Parameters.Count).ToArray(); args[^1] = value;
        var call = new Instruction(3, OpCode.CallVoid, target);
        call.SetOperands(new IOperand[] { target }.Concat(args).ToList());
        List<Instruction> body = [];
        if (kind != "unknown_value")
        {
            IOperand source = kind switch
            {
                "memory" => new MemoryOperand(input),
                "field" => new FieldReference(owner.InjectFieldContext("Field", type, FieldAttributes.Public), input, 0),
                "array" => new ArrayAccess(input, new Immediate(0)),
                _ => input,
            };
            var load = new Instruction(1, OpCode.Move, value, source);
            if (kind == "ordered") load.NativeMemoryAccess = new(8, 64, false, false, true);
            body.Add(load);
            if (kind == "multiple_definitions") body.Add(new(2, OpCode.Move, value, new Immediate(1)));
        }
        if (kind == "missing") call.SetOperands(target);
        if (kind == "indirect") call.OpCode = OpCode.IndirectCall;
        if (kind == "unknown_target") call.SetOperand(0, new Immediate(0x1000));
        body.Add(call); body.Add(new(4, OpCode.Return)); method.ControlFlowGraph = new ISILControlFlowGraph(body);
        var before = string.Join("\n", body);
        Assert.That(UnusedArgumentRecovery.Run(method, new(), (_, _) => kind != "read"), Is.False);
        Assert.That(string.Join("\n", body), Is.EqualTo(before));
    }

    [TestCase(false)] [TestCase(true)]
    public void ExecutedIlRetainsBothCallsAndProducerExceptions(bool isVoid)
    {
        var owner = Owner(); var i32 = _app.SystemTypes.SystemInt32Type; var i64 = _app.SystemTypes.SystemInt64Type;
        var producer = Method(owner, "Producer", i64, i64);
        var target = Method(owner, "Consume", isVoid ? _app.SystemTypes.SystemVoidType : i32, i32, i32);
        var method = Method(owner, "Flow", i32, i64, i32);
        var input = Local(method.Parameters[0].ParameterName, i64); var kept = Local(method.Parameters[1].ParameterName, i32);
        var poison = Local("poison", i64); var result = Local("result", i32);
        var producerCall = new Instruction(0, OpCode.Call, producer, poison, input);
        var call = isVoid ? new Instruction(1, OpCode.CallVoid, target, poison, kept) : new Instruction(1, OpCode.Call, target, result, poison, kept);
        method.ParameterLocals = [input, kept]; method.Locals = [input, kept, poison, result]; method.AnalysisWarnings = [];
        method.ControlFlowGraph = new ISILControlFlowGraph([producerCall, call, new(2, OpCode.Return, isVoid ? kept : result)]);
        Assert.That(UnusedArgumentRecovery.Run(method, new(), (callee, register) => ReferenceEquals(callee, target) && register == 0), Is.True);
        DeadCodeEliminator.Run(method);
        Assert.That(method.ControlFlowGraph.Instructions.Contains(producerCall), Is.True);
        var harness = new AggregateExecutionHarness(_app);
        var producerDefinition = harness.Method(producer); var targetDefinition = harness.Method(target);
        var module = harness.Owner.DeclaringModule!;
        var counter = new FieldDefinition("Counter", AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes.Public | AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes.Static,
            new FieldSignature(module.CorLibTypeFactory.Int32)); harness.Owner.Fields.Add(counter);
        void Mark(CilInstructionCollection il, int digit)
        {
            il.Add(CilOpCodes.Ldsfld, counter); il.Add(CilOpCodes.Ldc_I4, 10); il.Add(CilOpCodes.Mul);
            il.Add(CilOpCodes.Ldc_I4, digit); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stsfld, counter);
        }
        producerDefinition.CilMethodBody = new(); var pi = producerDefinition.CilMethodBody.Instructions;
        Mark(pi, 1); pi.Add(CilOpCodes.Ldarg_0); pi.Add(CilOpCodes.Ldc_I8, long.MinValue);
        var normal = new CilInstruction(CilOpCodes.Ldarg_0); pi.Add(CilOpCodes.Bne_Un, normal.CreateLabel());
        pi.Add(CilOpCodes.Newobj, module.DefaultImporter.ImportMethod(typeof(InvalidOperationException).GetConstructor(Type.EmptyTypes)!));
        pi.Add(CilOpCodes.Throw); pi.Add(normal); pi.Add(CilOpCodes.Ret);
        targetDefinition.CilMethodBody = new(); var ti = targetDefinition.CilMethodBody.Instructions;
        Mark(ti, 2); if (!isVoid) ti.Add(CilOpCodes.Ldarg_1); ti.Add(CilOpCodes.Ret);
        var emitted = harness.Emit(method); var run = emitted.GetMethod("Flow")!; var count = emitted.GetField("Counter")!;
        var random = new Random(279);
        for (var trial = 0; trial < 3000; trial++)
        {
            var number = trial % 13 == 0 ? long.MinValue : random.NextInt64(long.MinValue + 1, long.MaxValue);
            var expected = unchecked((int)random.NextInt64(int.MinValue, (long)int.MaxValue + 1)); count.SetValue(null, 0);
            if (number == long.MinValue)
            {
                var failure = Assert.Throws<TargetInvocationException>(() => run.Invoke(null, [number, expected]));
                Assert.That(failure!.InnerException, Is.TypeOf<InvalidOperationException>()); Assert.That(count.GetValue(null), Is.EqualTo(1));
            }
            else { Assert.That(run.Invoke(null, [number, expected]), Is.EqualTo(expected)); Assert.That(count.GetValue(null), Is.EqualTo(12)); }
        }
    }

    [TestCase("reference")] [TestCase("array")] [TestCase("integer")]
    public void ValidArgumentsRemainEvenWhenNativeCodeDoesNotReadThem(string kind)
    {
        var owner = Owner();
        TypeAnalysisContext actual = kind == "array" ? new SzArrayTypeAnalysisContext(_app.SystemTypes.SystemByteType)
            : kind == "integer" ? _app.SystemTypes.SystemInt32Type : _app.SystemTypes.SystemObjectType;
        var expected = kind == "integer" ? actual : _app.SystemTypes.SystemObjectType;
        var target = Method(owner, "LifetimeOrContract", _app.SystemTypes.SystemVoidType, expected);
        var method = Method(owner, "Flow", _app.SystemTypes.SystemVoidType, actual); var value = Local("value", actual);
        method.ParameterLocals = [value]; method.Locals = [value];
        var call = new Instruction(1, OpCode.CallVoid, target, value);
        method.ControlFlowGraph = new ISILControlFlowGraph([call, new(2, OpCode.Return)]);
        Assert.That(UnusedArgumentRecovery.Run(method, new(), (_, _) => true), Is.False);
        Assert.That(call.Operands[1], Is.SameAs(value));
    }

    [Test]
    public void ParameterMetadataWinsOverAMisleadingPropagatedLocalType()
    {
        var owner = Owner(); var integer = _app.SystemTypes.SystemInt32Type;
        var target = Method(owner, "Consume", _app.SystemTypes.SystemVoidType, integer);
        var method = Method(owner, "Flow", _app.SystemTypes.SystemVoidType, _app.SystemTypes.SystemObjectType);
        var input = Local("retagged", integer); // genuine parameter is still System.Object
        var call = new Instruction(1, OpCode.CallVoid, target, input);
        method.ParameterLocals = [input]; method.Locals = [input]; method.ControlFlowGraph = new ISILControlFlowGraph([call, new(2, OpCode.Return)]);
        Assert.That(UnusedArgumentRecovery.Run(method, new(), (_, _) => true), Is.True);
        Assert.That(call.Operands[1], Is.EqualTo(new Immediate(0)));
    }

    [Test]
    public void InstanceReceiverAndFloatingParametersKeepTheirIndependentAbiPositions()
    {
        var owner = Owner(); var target = owner.InjectMethodContext("Consume", _app.SystemTypes.SystemVoidType, MethodAttributes.Public,
            _app.SystemTypes.SystemSingleType, _app.SystemTypes.SystemInt32Type);
        var method = Method(owner, "Flow", _app.SystemTypes.SystemVoidType, _app.SystemTypes.SystemObjectType, _app.SystemTypes.SystemInt64Type);
        var receiver = Local("receiver", _app.SystemTypes.SystemObjectType); var poison = Local("poison", _app.SystemTypes.SystemInt64Type);
        var call = new Instruction(1, OpCode.CallVoid, target, receiver, new FloatLiteral(3), poison);
        method.ParameterLocals = [receiver, poison]; method.Locals = [receiver, poison]; method.ControlFlowGraph = new ISILControlFlowGraph([call, new(2, OpCode.Return)]);
        var registers = new List<int>();
        Assert.That(UnusedArgumentRecovery.Run(method, new(), (_, register) => { registers.Add(register); return true; }), Is.True);
        Assert.That(registers, Is.EqualTo(new[] { 1 }));
        Assert.That(call.Operands[1], Is.SameAs(receiver)); Assert.That(call.Operands[2], Is.EqualTo(new FloatLiteral(3)));
        Assert.That(call.Operands[3], Is.EqualTo(new Immediate(0)));
    }

    [TestCase("reference", false)] [TestCase("null", false)] [TestCase("unknown", false)]
    [TestCase("cycle", false)] [TestCase("integer", true)] [TestCase("duplicate", true)]
    public void EveryPhiPathMustHaveAnIncompatibleShapeBeforeDroppingAnArgument(string kind, bool expected)
    {
        var owner = Owner(); var obj = _app.SystemTypes.SystemObjectType; var i64 = _app.SystemTypes.SystemInt64Type;
        var target = Method(owner, "LifetimeOrContract", _app.SystemTypes.SystemVoidType, obj);
        var method = Method(owner, "Flow", _app.SystemTypes.SystemVoidType, i64, obj);
        var integer = Local("integer", i64); var reference = Local("reference", obj); var phi = Local("phi", obj);
        IOperand other = kind switch { "reference" => reference, "null" => new Immediate(0), "cycle" => phi,
            "unknown" => Local("unknown", obj), "duplicate" => integer, _ => new Immediate(1) };
        var call = new Instruction(2, OpCode.CallVoid, target, phi);
        method.ParameterLocals = [integer, reference]; method.Locals = [integer, reference, phi];
        method.ControlFlowGraph = new ISILControlFlowGraph([new(1, OpCode.Phi, phi, integer, other), call, new(3, OpCode.Return)]);
        Assert.That(UnusedArgumentRecovery.Run(method, new(), (_, _) => true), Is.EqualTo(expected));
        if (expected) Assert.That(call.Operands[1], Is.EqualTo(new Immediate(0)));
        else Assert.That(call.Operands[1], Is.SameAs(phi));
    }
}
