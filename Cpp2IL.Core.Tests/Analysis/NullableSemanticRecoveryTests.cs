using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class NullableSemanticRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static bool Run(MethodAnalysisContext method) => (bool?)typeof(IntegerAggregateParameterRecovery).Assembly
        .GetType("Cpp2IL.Core.Analysis.NullableSemanticRecovery")?.GetMethod("Run", BindingFlags.NonPublic | BindingFlags.Static)?.Invoke(null, [method]) ?? false;

    [Test, Combinatorial]
    public void PublicNullableReadersUseRealClrContracts([Values("Int32", "Int64", "Single", "Double")] string name,
        [Values] bool hasValue, [Values] bool byref)
    {
        var element = _app.AllTypes.Single(t => t.FullName == "System." + name);
        var nullable = new GenericInstanceTypeAnalysisContext(_app.AllTypes.Single(t => t.FullName == "System.Nullable`1"), [element]);
        var part = GenericInstanceFieldLayout.Layout(nullable, 8).Single(f => hasValue ? f.Field.Name != "value" : f.Field.Name == "value");
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "NullableReader", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Read", part.Type, MethodAttributes.Static | MethodAttributes.Public,
            byref ? new ByRefTypeAnalysisContext(nullable) : nullable);
        var input = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "ARG"), method.Parameters[0].ParameterType);
        var output = new LocalVariable("result", new Register(null, "RESULT"), part.Type);
        method.ControlFlowGraph = new ISILControlFlowGraph([new(0, OpCode.Move, output, new FieldReference(part.Field, input, (int)part.Offset)), new(1, OpCode.Return, output)]);
        method.ParameterLocals = [input];method.Locals = [input, output];method.AnalysisWarnings = [];
        Assert.That(Run(method), Is.True, string.Join("; ", GenericInstanceFieldLayout.Layout(nullable, 8).Select(f => $"{f.Field.Name}:{f.Type.FullName}@{f.Offset}")));Assert.That(Run(method), Is.False);
        var call = method.ControlFlowGraph.Instructions.Single(i => i.OpCode == OpCode.Call);
        Assert.That(((MethodAnalysisContext)call.Operands[0]).Name, Is.EqualTo(hasValue ? "get_HasValue" : "GetValueOrDefault"));
        Assert.That(call.CallArgumentLayout, Is.EqualTo(CallArgumentLayout.Signature));
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Read")!;
        var random = new Random(389);var bytes = new byte[8];
        for (var i = 0; i < 1000; i++)
        {
            random.NextBytes(bytes);var bits = i < 8 ? new ulong[] { 0, 0x8000000000000000, 0x7ff0000000000001, ulong.MaxValue, 0x80000000, 0x7f800001, 0x7fc12345, 1 }[i] : BitConverter.ToUInt64(bytes);
            object value = name switch { "Int32" => (object)(int)bits, "Int64" => (object)(long)bits, "Single" => (object)BitConverter.Int32BitsToSingle((int)bits), _ => BitConverter.Int64BitsToDouble((long)bits) };
            object?[] args = [i % 3 == 0 ? null : value];var before = args[0];var actual = run.Invoke(null, args)!;
            if (hasValue) Assert.That(actual, Is.EqualTo(before != null));
            else
            {
                var observed = name switch { "Int32" => (long)(int)actual, "Int64" => (long)actual, "Single" => BitConverter.SingleToInt32Bits((float)actual), _ => BitConverter.DoubleToInt64Bits((double)actual) };
                var expected = before == null ? 0L : name is "Int32" or "Single" ? (int)bits : (long)bits;
                Assert.That(observed, Is.EqualTo(expected));
            }
            Assert.That(args[0], Is.EqualTo(before));
        }
    }

    [TestCase("pointer")] [TestCase("wrong-owner")] [TestCase("offset")] [TestCase("wide-read")]
    [TestCase("native-width")] [TestCase("unrelated-field")] [TestCase("ordered")] [TestCase("store")] [TestCase("address")] [TestCase("phi")]
    public void NullableContractsDoNotConsumeOtherOperations(string kind)
    {
        var nullable = new GenericInstanceTypeAnalysisContext(_app.AllTypes.Single(t => t.FullName == "System.Nullable`1"), [_app.SystemTypes.SystemSingleType]);
        var part = GenericInstanceFieldLayout.Layout(nullable, 8).Single(f => f.Field.Name == "value");
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "NullableReader", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Read", _app.SystemTypes.SystemSingleType, MethodAttributes.Static | MethodAttributes.Public, nullable);
        var input = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "ARG"), kind == "pointer" ? new PointerTypeAnalysisContext(nullable) : kind == "wrong-owner" ? _app.SystemTypes.SystemObjectType : nullable);
        var output = new LocalVariable("result", new Register(null, "RESULT"), _app.SystemTypes.SystemSingleType);
        var matchedField = kind == "unrelated-field" ? new ConcreteGenericFieldAnalysisContext(owner.InjectFieldContext("value", _app.SystemTypes.SystemSingleType, FieldAttributes.Private), nullable) : part.Field;
        var field = new FieldReference(matchedField, input, (int)part.Offset + (kind == "offset" ? 1 : 0));
        var instruction = kind == "store" ? new Instruction(0, OpCode.Move, field, new Immediate(0))
            : kind == "address" ? new Instruction(0, OpCode.Move, output, new AddressOf(field))
            : new Instruction(0, kind == "phi" ? OpCode.Phi : OpCode.Move, output, field);
        if (kind == "native-width") instruction.NativeMemoryAccess = new NativeMemoryAccess(8, 64, false, true, false);
        if (kind == "wide-read") instruction.MemoryAccessSize = 8;
        if (kind == "ordered") instruction.NativeMemoryAccess = new NativeMemoryAccess(4, 32, false, true, true);
        method.ControlFlowGraph = new ISILControlFlowGraph([instruction, new(1, OpCode.Return, output)]);
        method.ParameterLocals = [input];method.Locals = [input, output];var before = string.Join("\n", method.ControlFlowGraph.Instructions);
        Assert.That(Run(method), Is.False);Assert.That(string.Join("\n", method.ControlFlowGraph.Instructions), Is.EqualTo(before));
    }
}
