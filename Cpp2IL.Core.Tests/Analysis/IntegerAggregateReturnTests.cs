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
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Disarm;
using AField = AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes;

namespace Cpp2IL.Core.Tests.Analysis;

public class IntegerAggregateReturnTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private GenericInstanceTypeAnalysisContext Record(params TypeAnalysisContext[] fields)
    {
        var type = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Returned" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        for (var i = 0; i < fields.Length; i++) type.InjectFieldContext("Member" + i, fields[i], FieldAttributes.Public);
        return new(type, []);
    }
    private static Register R(string name) => new(null, name);
    private static object Make(Type type, Queue<object> values)
    {
        if (type.IsPrimitive || type == typeof(string)) return values.Dequeue();
        var value = Activator.CreateInstance(type)!;
        foreach (var field in type.GetFields()) field.SetValue(value, Make(field.FieldType, values));
        return value;
    }
    private static IEnumerable<object> Flatten(object value) => value.GetType().IsPrimitive || value is string ? [value]
        : value.GetType().GetFields().SelectMany(f => Flatten(f.GetValue(value)!));

    [TestCase("longs", 0, false)] [TestCase("longs", 1, false)] [TestCase("longs", 2, false)]
    [TestCase("longs", 0, true)] [TestCase("longs", 1, true)] [TestCase("longs", 2, true)]
    [TestCase("reference", 0, false)] [TestCase("reference", 1, false)] [TestCase("reference", 2, false)]
    [TestCase("reference", 0, true)] [TestCase("reference", 1, true)] [TestCase("reference", 2, true)]
    [TestCase("tail", 0, false)] [TestCase("tail", 1, false)] [TestCase("tail", 2, false)]
    [TestCase("tail", 0, true)] [TestCase("tail", 1, true)] [TestCase("tail", 2, true)]
    [TestCase("nested", 0, false)] [TestCase("nested", 1, false)] [TestCase("nested", 2, false)]
    [TestCase("nested", 0, true)] [TestCase("nested", 1, true)] [TestCase("nested", 2, true)]
    [TestCase("twelve", 0, false)] [TestCase("twelve", 1, false)] [TestCase("twelve", 2, false)]
    [TestCase("twelve", 0, true)] [TestCase("twelve", 1, true)] [TestCase("twelve", 2, true)]
    [TestCase("frame", 0, false)]
    [TestCase("reference-low", 0, false)] [TestCase("reference-low", 1, false)] [TestCase("reference-low", 2, false)]
    [TestCase("reference-first-whole", 0, false)] [TestCase("reference-first-whole", 1, false)] [TestCase("reference-first-whole", 2, false)]
    public void DecodedCallsPreserveEachReturnAfterBothAbiRegistersAreReused(string shape, int selected, bool upper)
    {
        var t = _app.SystemTypes;
        var high = shape switch { "reference" => t.SystemStringType, "tail" or "twelve" => t.SystemInt32Type,
            "nested" => Record(t.SystemInt32Type, t.SystemInt32Type), _ => t.SystemInt64Type };
        var type = Record(shape is "reference-low" or "reference-first-whole" ? t.SystemStringType : shape == "twelve" ? Record(t.SystemInt32Type, t.SystemInt32Type) : t.SystemInt64Type, high);
        Assert.That(TypeSizes.UnboxedSize(type, 8), Is.EqualTo(shape == "twelve" ? 12 : 16));
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Calls" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var caller = owner.InjectMethodContext("Run", shape == "reference-low" ? t.SystemStringType : shape == "frame" ? t.SystemInt64Type : upper ? high : type, MethodAttributes.Static | MethodAttributes.Public);
        caller.ParameterOperands = []; caller.AnalysisWarnings = [];
        var producers = Enumerable.Range(0, 3).Select(i => owner.InjectMethodContext("Produce" + i, type, MethodAttributes.Static | MethodAttributes.Public)).ToArray();
        var targets = new ulong[] { 0x12000000, 0x12000100, 0x12000200 };
        var words = new List<uint>();
        for (var i = 0; i < 3; i++)
        {
            var pc = 0x10000000UL + (ulong)words.Count * 4;
            words.Add(0x94000000U | (uint)((targets[i] - pc) / 4));
            words.Add(0xaa0003e0U | (uint)(19 + i * 2)); // MOV X19/X21/X23,X0
            words.Add(0xaa0103e0U | (uint)(20 + i * 2)); // MOV X20/X22/X24,X1
        }
        var native = Disassembler.Disassemble(words.SelectMany(BitConverter.GetBytes).ToArray(), 0x10000000).ToList();
        var body = new List<Instruction>(); var lifter = new NewArmV8InstructionSet();
        if (shape == "frame") body.Add(new(0, OpCode.Move, new StackOffset(0x10000), new Immediate(0x12345678)) { MemoryAccessSize = 8 });
        try
        {
            for (var i = 0; i < targets.Length; i++) _app.MethodsByAddress.Add(targets[i], [producers[i]]);
            for (var i = 0; i < native.Count; i++)
                // Repeated site addresses also occur when different calls belong to the same inlined body.
                lifter.ConvertInstructionStatement(native[i], native, i, body, [], caller, selected == 1 ? 0x1234UL : null);
            body.Add(new(body.Count, OpCode.Return, shape == "frame" ? new StackOffset(0x10000) : R("X" + (19 + selected * 2 + (upper ? 1 : 0)))));
            caller.ControlFlowGraph = new ISILControlFlowGraph(body);
            StackAnalyzer.Analyze(caller); FramePointerDereference.Run(caller);
            caller.DominatorInfo = new(caller.ControlFlowGraph); SsaForm.Build(caller); LocalVariables.CreateAll(caller);
            MetadataResolver.ResolveAll(caller);
            for (var pass = 0; pass < 3; pass++)
            {
                PointerStoreFolding.Run(caller); LocalVariables.ResolveTypesAndFields(caller);
                SsaSimplifier.Run(caller); DeadCodeEliminator.Run(caller);
            }
            SsaForm.Remove(caller); CopyCoalescer.Run(caller); Simplifier.Simplify(caller); LocalVariables.RemoveUnused(caller);
        }
        finally { foreach (var target in targets) _app.MethodsByAddress.Remove(target); }
        var harness = new AggregateExecutionHarness(_app);
        var counter = new FieldDefinition("Order", AField.Public | AField.Static, new FieldSignature(harness.Signature(t.SystemInt32Type)));
        harness.Owner.Fields.Add(counter);
        for (var i = 0; i < producers.Length; i++)
        {
            var field = new FieldDefinition("Input" + i, AField.Public | AField.Static, new FieldSignature(harness.Signature(type)));
            harness.Owner.Fields.Add(field);
            var producer = harness.Method(producers[i]); producer.CilMethodBody = new CilMethodBody();
            var il = producer.CilMethodBody.Instructions;
            il.Add(CilOpCodes.Ldsfld, counter); il.Add(CilOpCodes.Ldc_I4, 10); il.Add(CilOpCodes.Mul);
            il.Add(CilOpCodes.Ldc_I4, i + 1); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stsfld, counter);
            il.Add(CilOpCodes.Ldsfld, field); il.Add(CilOpCodes.Ret);
        }
        var generated = harness.Emit(caller); var run = generated.GetMethod("Run")!;
        var inputFields = Enumerable.Range(0, 3).Select(i => generated.GetField("Input" + i)!).ToArray();
        var order = generated.GetField("Order")!; var random = new Random(340); var bytes = new byte[8];
        for (var trial = 0; trial < 3000; trial++)
        {
            long Word() { random.NextBytes(bytes); return BitConverter.ToInt64(bytes); }
            var values = Enumerable.Range(0, 3).Select(i => shape switch
            {
                "reference" => new object[] { Word(), new string((char)(trial + 1), i + 1) },
                "tail" => new object[] { Word(), (int)Word() },
                "nested" => new object[] { Word(), (int)Word(), (int)Word() },
                "twelve" => new object[] { (int)Word(), (int)Word(), (int)Word() },
                "reference-low" or "reference-first-whole" => new object[] { new string((char)(trial + 1), i + 1), Word() },
                _ => new object[] { Word(), Word() },
            }).ToArray();
            for (var i = 0; i < 3; i++) inputFields[i].SetValue(null, Make(inputFields[i].FieldType, new(values[i])));
            order.SetValue(null, 0);
            var actual = run.Invoke(null, null)!;
            var expected = shape == "reference-low" ? values[selected].Take(1).ToArray() : shape == "frame" ? new object[] { 0x12345678L } : upper ? values[selected].Skip(shape == "twelve" ? 2 : 1).ToArray() : values[selected];
            Assert.That(Flatten(actual), Is.EqualTo(expected), $"{shape}/{selected}/{upper}/{trial}");
            if (shape == "reference") Assert.That(Flatten(actual).Last(), Is.SameAs(values[selected].Last()));
            if (shape is "reference-low" or "reference-first-whole") Assert.That(Flatten(actual).First(), Is.SameAs(values[selected].First()));
            Assert.That(order.GetValue(null), Is.EqualTo(123), "preserve all three calls and their order even when results are unused");
        }
    }
}
