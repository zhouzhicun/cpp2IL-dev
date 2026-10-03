using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class ArrayUnionTransferTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private TypeAnalysisContext Union(bool ambiguous = false, bool shorts = false)
    {
        var type = new TypeAnalysisContext(_app.SystemTypes.SystemUInt32Type.Definition!, _app.SystemTypes.SystemUInt32Type.DeclaringAssembly)
        { OverrideName = "WordViews" + Guid.NewGuid().ToString("N"), OverrideNamespace = "Independent",
          OverrideAttributes = TypeAttributes.Public | TypeAttributes.ExplicitLayout, OverrideBaseType = _app.SystemTypes.SystemValueTypeType };
        type.Fields.Clear(); type.Methods.Clear();
        type.Fields.Add(new MetadataLayoutTestField("Word", _app.SystemTypes.SystemUInt32Type, FieldAttributes.Public, type, 0));
        var width = shorts ? 2 : 1;
        for (var n = 0; n < 4 / width; n++) type.Fields.Add(new MetadataLayoutTestField("Lane" + n,
            shorts ? _app.SystemTypes.SystemUInt16Type : _app.SystemTypes.SystemByteType, FieldAttributes.Public, type, n * width));
        if (ambiguous) type.Fields.Add(new MetadataLayoutTestField("OtherWord", _app.SystemTypes.SystemSingleType, FieldAttributes.Public, type, 0));
        return type;
    }

    [Test] public void ExactWidthSelectsAUnionViewButNotBetweenIncompatibleSameSpanViews()
    {
        var union = Union();
        Assert.That(Cpp2IL.Core.Utils.TypeSizes.SizeAndAlignment(union, 8), Is.EqualTo((4L, 4L)));
        Assert.That(Cpp2IL.Core.Utils.TypeSizes.SizeAndAlignment(Union(true), 8), Is.EqualTo((4L, 4L)), "Known layout does not make the field view unambiguous");
        Assert.That(RecursiveFieldAccess.Path(union, 0, 4, 8, 0)!.Single().Field.Name, Is.EqualTo("Word"));
        for (var n = 0; n < 4; n++)
            Assert.That(RecursiveFieldAccess.Path(union, n, 1, 8, 0)!.Single().Field.Name, Is.EqualTo("Lane" + n));
        Assert.That(RecursiveFieldAccess.Path(Union(true), 0, 4, 8, 0), Is.Null);
        Assert.That(RecursiveFieldAccess.Path(union, 1, 2, 8, 0), Is.Null, "A partial packed word is not a declared managed field");
    }

    [TestCase(0, false)] [TestCase(1, false)] [TestCase(2, false)] [TestCase(3, false)]
    [TestCase(0, true)] [TestCase(1, true)] [TestCase(2, true)] [TestCase(3, true)]
    [TestCase(0, false, true)] [TestCase(1, false, true)] [TestCase(0, true, true)] [TestCase(1, true, true)]
    public void NestedArrayUnionReadsAndNarrowStoresPreserveEveryOtherByte(int lane, bool write, bool shorts = false)
    {
        var t = _app.SystemTypes; var union = Union(shorts: shorts); var width = shorts ? 2 : 1;
        var scalar = shorts ? t.SystemUInt16Type : t.SystemByteType;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Entry" + Guid.NewGuid().ToString("N"), t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        owner.InjectFieldContext("Prefix", t.SystemInt32Type, FieldAttributes.Public);
        owner.InjectFieldContext("Payload", union, FieldAttributes.Public);
        owner.InjectFieldContext("Suffix", t.SystemInt32Type, FieldAttributes.Public);
        var record = new GenericInstanceTypeAnalysisContext(owner, []);
        var method = owner.InjectMethodContext("Flow", write ? t.SystemVoidType : scalar,
            MethodAttributes.Public | MethodAttributes.Static, new SzArrayTypeAnalysisContext(record), t.SystemInt64Type, t.SystemInt32Type);
        var p = method.Parameters.Select((a, i) => new LocalVariable(a.ParameterName, new Register(null, "P" + i), a.ParameterType) { ParameterIndex = i }).ToArray();
        var result = new LocalVariable("result", new Register(null, "R"), scalar);
        var memory = new MemoryOperand(p[0], p[1], 32 + 4 + lane * width, 12);
        var transfer = new Instruction(0, OpCode.Move, write ? memory : result, write ? p[2] : memory)
            { MemoryAccessSize = width, NativeMemoryAccess = new(width, 32, false, false, false) };
        method.ControlFlowGraph = new([transfer, write ? new(1, OpCode.Return) : new(1, OpCode.Return, result)]);
        method.ParameterLocals = [..p]; method.Locals = [..p, result]; method.AnalysisWarnings = [];
        Assert.That(Cpp2IL.Core.Utils.TypeSizes.UnboxedSize(record, 8), Is.EqualTo(12), "outer layout");
        Assert.That(RecursiveFieldAccess.Path(record, 4 + lane * width, width, 8, 0), Is.Not.Null, "nested union path");
        Assert.That(new ArrayAddressDetector(method.ControlFlowGraph, 8).Probe(memory, transfer), Is.Not.Null, "array region");
        ArrayRecovery.Run(method);
        Assert.That(transfer.Operands[write ? 0 : 1], Is.TypeOf<FieldReference>());
        Assert.That(((FieldReference)transfer.Operands[write ? 0 : 1]).Field.Name, Is.EqualTo("Lane" + lane));
        LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Flow")!;
        var element = run.GetParameters()[0].ParameterType.GetElementType()!;
        var payloadType = element.GetField("Payload")!.FieldType;
        foreach (var supplied in new[] { 0, 1, 255, 256, -1, int.MinValue, 0x12345678 })
        {
            var value = Activator.CreateInstance(element)!; var payload = Activator.CreateInstance(payloadType)!;
            const uint original = 0x91827364;
            payloadType.GetField("Word")!.SetValue(payload, original);
            element.GetField("Prefix")!.SetValue(value, 123); element.GetField("Suffix")!.SetValue(value, -456);
            element.GetField("Payload")!.SetValue(value, payload);
            var values = Array.CreateInstance(element, 2); values.SetValue(value, 1);
            var returned = run.Invoke(null, [values, 1L, supplied]);
            var mask = shorts ? 65535u : 255u; var shift = 8 * width * lane;
            var expected = write ? original & ~(mask << shift) | ((uint)supplied & mask) << shift : original;
            var after = values.GetValue(1)!;
            Assert.That(payloadType.GetField("Word")!.GetValue(element.GetField("Payload")!.GetValue(after)), Is.EqualTo(expected));
            Assert.That(element.GetField("Prefix")!.GetValue(after), Is.EqualTo(123));
            Assert.That(element.GetField("Suffix")!.GetValue(after), Is.EqualTo(-456));
            if (!write) Assert.That(Convert.ToUInt32(returned), Is.EqualTo((original >> shift) & mask));
        }
    }
}
