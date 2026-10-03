using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public partial class IntegerPairArgumentRecoveryTests
{
    private TypeAnalysisContext ExplicitPair(string shape = "valid")
    {
        var original = _app.AllTypes.First(t => t.FullName == "System.Decimal");
        var type = new TypeAnalysisContext(original.Definition!, original.DeclaringAssembly)
        {
            OverrideName = "IntegralOverlay" + Guid.NewGuid().ToString("N"), OverrideNamespace = "Independent",
            OverrideAttributes = TypeAttributes.Public | TypeAttributes.ExplicitLayout,
            OverrideBaseType = _app.SystemTypes.SystemValueTypeType
        };
        type.Fields.Clear(); type.Methods.Clear();
        void Field(string name, int offset, TypeAnalysisContext fieldType) =>
            type.Fields.Add(new MetadataLayoutTestField(name, fieldType, FieldAttributes.Public, type, offset));
        Field("First", 0, _app.SystemTypes.SystemInt32Type);
        Field("Second", 4, _app.SystemTypes.SystemUInt32Type);
        Field("Third", 8, _app.SystemTypes.SystemUInt32Type);
        Field("Fourth", 12, _app.SystemTypes.SystemInt32Type);
        Field("Overlay", shape == "cross-lane" ? 4 : shape == "outside" ? 12 : 8,
            shape == "floating" ? _app.SystemTypes.SystemDoubleType
            : shape == "reference" ? _app.SystemTypes.SystemObjectType : _app.SystemTypes.SystemUInt64Type);
        return type;
    }

    [Test]
    public void ExplicitIntegerAliasesReconstructBothLanesWithConsistentBits()
    {
        var type = ExplicitPair(); var t = _app.SystemTypes;
        var layout = IntegerPairArgumentRecovery.Layout(type);
        Assert.That(layout, Has.Count.EqualTo(5));
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "PairCaller", t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", type, MethodAttributes.Static | MethodAttributes.Public, t.SystemUInt64Type, t.SystemUInt64Type);
        var low = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "ARG0"), t.SystemUInt64Type) { ParameterIndex = 0 };
        var high = new LocalVariable(method.Parameters[1].ParameterName, new Register(null, "ARG1"), t.SystemUInt64Type) { ParameterIndex = 1 };
        var result = new LocalVariable("result", new Register(null, "PAIR"), type);
        var pack = new Instruction(0, OpCode.PackIntegerPair, result, type, low, high);
        method.ControlFlowGraph = new([pack, new(1, OpCode.Return, result)]);
        method.ParameterLocals = [low, high]; method.Locals = [low, high, result]; method.AnalysisWarnings = [];
        Assert.That(IntegerPairArgumentRecovery.LowerPacks(method), Is.True);
        Assert.That(IntegerPairArgumentRecovery.LowerPacks(method), Is.False);
        SsaSimplifier.Run(method); DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        var random = new Random(1001002);
        for (var i = 0; i < 1000; i++)
        {
            ulong lo = i == 0 ? ulong.MaxValue : (ulong)random.NextInt64() | (ulong)(i % 2) << 63;
            ulong hi = i == 0 ? 0x80000000FFFFFFFF : (ulong)random.NextInt64() | (ulong)((i + 1) % 2) << 63;
            var resultValue = run.Invoke(null, [lo, hi])!;
            var resultType = resultValue.GetType();
            Assert.That(resultType.GetField("First")!.GetValue(resultValue), Is.EqualTo(unchecked((int)lo)));
            Assert.That(resultType.GetField("Second")!.GetValue(resultValue), Is.EqualTo((uint)(lo >> 32)));
            Assert.That(resultType.GetField("Third")!.GetValue(resultValue), Is.EqualTo((uint)hi));
            Assert.That(resultType.GetField("Fourth")!.GetValue(resultValue), Is.EqualTo(unchecked((int)(hi >> 32))));
            Assert.That(resultType.GetField("Overlay")!.GetValue(resultValue), Is.EqualTo(hi));
        }
    }

    [TestCase("cross-lane")] [TestCase("outside")] [TestCase("floating")] [TestCase("reference")]
    public void UnprovedOrNonIntegerOverlaysRemainUnchanged(string shape)
    {
        var type = ExplicitPair(shape);
        Assert.That(IntegerPairArgumentRecovery.Layout(type), Is.Null);
    }

    [Test]
    public void NativeDecimalLayoutWithAliasesUsesBothAbiLanes()
    {
        var type = _app.AllTypes.First(t => t.FullName == "System.Decimal");
        var layout = IntegerPairArgumentRecovery.Layout(type);
        Assert.That(layout, Is.Not.Null);
        Assert.That(layout!.Select(l => l.Path.Last().Field), Is.EquivalentTo(type.Fields.Where(f => !f.IsStatic)));
        Assert.That(layout.Any(l => l.Offset >= 8), Is.True);
    }
}
