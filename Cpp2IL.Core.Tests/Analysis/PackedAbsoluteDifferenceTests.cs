using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Text.Json;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

public class PackedAbsoluteDifferenceTests
{
    [Test]
    public void BothPackedLanesMatchNativeFabdIncludingSignallingNanAndSignedZero()
    {
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes; var assembly = app.Assemblies.First();
        var shape = new InjectedTypeAnalysisContext(assembly, "Independent", "FabdPair" + Guid.NewGuid().ToString("N"),
            t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        shape.InjectFieldContext("x", t.SystemSingleType, FieldAttributes.Public);
        shape.InjectFieldContext("y", t.SystemSingleType, FieldAttributes.Public);
        var pair = new GenericInstanceTypeAnalysisContext(shape, []); var array = new SzArrayTypeAnalysisContext(pair);
        var caller = shape.InjectMethodContext("Run", t.SystemUInt64Type, MethodAttributes.Public | MethodAttributes.Static, array);
        var input = new LocalVariable(caller.Parameters[0].ParameterName, new(null, "INPUT"), array);
        var a = new LocalVariable("a", new(null, "V0")); var b = new LocalVariable("b", new(null, "V1"));
        var result = new LocalVariable("result", new(null, "PAIR")); var bits = new LocalVariable("bits", new(null, "BITS"), t.SystemUInt64Type);
        var helpers = new InjectedTypeAnalysisContext(assembly, "Cpp2ILInjected", "Cpp2ILHelpers", t.SystemObjectType, TypeAttributes.Public);
        var fabd = helpers.InjectMethodContext("SimdFABD2", t.SystemObjectType, MethodAttributes.Static, t.SystemObjectType, t.SystemObjectType);
        caller.ControlFlowGraph = new([
            new(0, OpCode.Move, a, new ArrayAccess(input, new Immediate(0))) { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, true, false) },
            new(1, OpCode.Move, b, new ArrayAccess(input, new Immediate(1))) { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, true, false) },
            new(2, OpCode.Call, fabd, result, a, b) { NativeSimdOperation = new(2, 32, null, null) },
            new(3, OpCode.Move, bits, result), new(4, OpCode.Return, bits)]);
        caller.Locals = [input, a, b, result, bits]; caller.ParameterLocals = [input]; caller.AnalysisWarnings = [];
        Assert.That(PackedFloatSnapshotRecovery.Run(caller), Is.True);
        Assert.That(caller.ControlFlowGraph.Instructions.Any(i => i.OpCode == OpCode.Call), Is.False);
        DeadCodeEliminator.Run(caller); LocalVariables.RemoveUnused(caller);
        var run = new AggregateExecutionHarness(app).Emit(caller).GetMethod("Run")!;
        var element = run.GetParameters()[0].ParameterType.GetElementType()!;
        using var evidence = JsonDocument.Parse(File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "Fixtures", "arm64-fabd-oracle.json")));
        foreach (var row in evidence.RootElement.GetProperty("cases").EnumerateArray())
        {
            var values = Array.CreateInstance(element, 2);
            foreach (var (name, index) in new[] { ("a", 0), ("b", 1) })
            {
                var raw = row.GetProperty(name).GetUInt64(); var cursor = 0;
                var record = AggregateExecutionHarness.Make(element,
                    [BitConverter.Int32BitsToSingle(unchecked((int)raw)), BitConverter.Int32BitsToSingle(unchecked((int)(raw >> 32)))], ref cursor);
                values.SetValue(record, index);
            }
            Assert.That(run.Invoke(null, [values]), Is.EqualTo(row.GetProperty("result").GetUInt64()),
                $"a={row.GetProperty("a").GetUInt64():X16} b={row.GetProperty("b").GetUInt64():X16}");
        }
    }

    [TestCase(0x2EA1D400U, true)] [TestCase(0x6EE1D400U, false)]
    public void LifterDeclaresOnlyTheImplementedFloatPairShape(uint word, bool pair)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes; var assembly = app.Assemblies.First();
        var helpers = assembly.GetTypeByFullName(IlGenerator.HelpersFullName)
            ?? assembly.InjectType("Cpp2ILInjected", "Cpp2ILHelpers", t.SystemObjectType, TypeAttributes.Public);
        if (helpers.Methods.All(m => m.Name != "SimdFABD2"))
            helpers.Methods.Add(new InjectedMethodAnalysisContext(helpers, "SimdFABD2", t.SystemObjectType,
                MethodAttributes.Static, [t.SystemObjectType, t.SystemObjectType]));
        var caller = new InjectedMethodAnalysisContext(helpers, "Caller", t.SystemVoidType, MethodAttributes.Static, []);
        var bytes = BitConverter.GetBytes(word); caller.RawBytes = new BinarySlice(bytes);
        var native = Disassembler.Disassemble(bytes, 0, new Disassembler.Options(true, true, false)).ToList();
        List<Instruction> body = [];
        new NewArmV8InstructionSet().ConvertInstructionStatement(native[0], native, 0, body, [], caller);
        var call = body.Single(i => i.OpCode == OpCode.Call);
        Assert.That(call.NativeSimdOperation is { LaneCount: 2, ElementBitWidth: 32 }, Is.EqualTo(pair));
    }
}
