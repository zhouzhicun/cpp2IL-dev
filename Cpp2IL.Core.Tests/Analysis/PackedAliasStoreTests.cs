using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class PackedAliasStoreTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    private TypeAnalysisContext Alias(string shape = "valid")
    {
        var t = _app.SystemTypes;
        var type = new TypeAnalysisContext(t.SystemInt64Type.Definition!, t.SystemInt64Type.DeclaringAssembly)
        {
            OverrideName = "Cells" + Guid.NewGuid().ToString("N"), OverrideNamespace = "Independent",
            OverrideAttributes = TypeAttributes.Public | TypeAttributes.ExplicitLayout,
            OverrideBaseType = t.SystemValueTypeType
        };
        type.Fields.Clear(); type.Methods.Clear();
        void Field(string name, int at, TypeAnalysisContext ft) => type.Fields.Add(new MetadataLayoutTestField(name, ft, FieldAttributes.Public, type, at));
        Field("First", 0, t.SystemInt32Type); Field("FirstAlias", 0, shape == "different-type" ? t.SystemSingleType : t.SystemInt32Type);
        Field("Second", shape == "partial-overlap" ? 2 : 4, t.SystemInt32Type);
        Field("SecondAlias", 4, t.SystemInt32Type);
        return type;
    }

    [TestCase(false, false)] [TestCase(false, true)] [TestCase(true, false)] [TestCase(true, true)]
    public void NativeWideCopyPreservesBothCellsAndTheirAliases(bool wideParameter, bool alreadyNamed)
    {
        var t = _app.SystemTypes; var target = Alias(); TypeAnalysisContext source = Alias();
        if (wideParameter)
        {
            var definition = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "FourCells" + Guid.NewGuid().ToString("N"),
                t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
            foreach (var name in new[] { "First", "Second", "Third", "Fourth" }) definition.InjectFieldContext(name, t.SystemInt32Type, FieldAttributes.Public);
            source = new GenericInstanceTypeAnalysisContext(definition, []);
        }
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Uses" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", t.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static, new ByRefTypeAnalysisContext(target), source);
        var p = method.Parameters.Select((a, i) => new LocalVariable(a.ParameterName, new(null, "X" + i), a.ParameterType) { ParameterIndex = i }).ToArray();
        var store = new Instruction(0, OpCode.Move, alreadyNamed ? new FieldReference(target.Fields[0], p[0], 0) : new MemoryOperand(p[0]), p[1])
            { Address = 0xC000, MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, false) };
        method.ParameterLocals = [.. p]; method.Locals = [.. p]; method.AnalysisWarnings = [];
        method.ControlFlowGraph = new([store, new(1, OpCode.Return)]);
        Assert.That(PackedFieldStoreRecovery.Run(method), Is.True);
        Assert.That(PackedFieldStoreRecovery.Run(method), Is.False);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        var destinationType = run.GetParameters()[0].ParameterType.GetElementType()!;
        var sourceType = run.GetParameters()[1].ParameterType;
        var random = new Random(8841);
        for (var i = 0; i < 256; i++)
        {
            var first = i == 0 ? int.MinValue : (int)random.NextInt64(int.MinValue, (long)int.MaxValue + 1);
            var second = i == 0 ? -1 : (int)random.NextInt64(int.MinValue, (long)int.MaxValue + 1);
            var input = Activator.CreateInstance(sourceType)!;
            sourceType.GetField("First")!.SetValue(input, first); sourceType.GetField("Second")!.SetValue(input, second);
            if (wideParameter) { sourceType.GetField("Third")!.SetValue(input, 811); sourceType.GetField("Fourth")!.SetValue(input, -733); }
            object?[] args = [Activator.CreateInstance(destinationType), input];
            run.Invoke(null, args);
            foreach (var name in new[] { "First", "FirstAlias", "Second", "SecondAlias" })
                Assert.That(destinationType.GetField(name)!.GetValue(args[0]), Is.EqualTo(name.StartsWith("First") ? first : second));
        }
    }

    [TestCase("different-type")] [TestCase("partial-overlap")]
    [TestCase("receiver-pointer")] [TestCase("byref-source")]
    public void AmbiguousLayoutAndAddressSourcesStayUnchanged(string shape)
    {
        var t = _app.SystemTypes; var target = Alias(shape); var source = Alias();
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Uses" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", t.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static,
            new ByRefTypeAnalysisContext(target), shape == "byref-source" ? new ByRefTypeAnalysisContext(source) : source);
        var p = method.Parameters.Select((a, i) => new LocalVariable(a.ParameterName, new(null, "X" + i), a.ParameterType) { ParameterIndex = i }).ToArray();
        if (shape == "receiver-pointer") p[1].IsThis = true;
        var store = new Instruction(0, OpCode.Move, new MemoryOperand(p[0]), p[1])
            { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, false) };
        method.ParameterLocals = [.. p]; method.Locals = [.. p]; method.ControlFlowGraph = new([store, new(1, OpCode.Return)]);
        Assert.That(PackedFieldStoreRecovery.Run(method), Is.False);
        Assert.That(store.Operands[1], Is.SameAs(p[1]));
    }
}
