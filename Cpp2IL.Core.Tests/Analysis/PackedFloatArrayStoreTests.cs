using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Idioms;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Tests.Analysis;

public class PackedFloatArrayStoreTests
{
    [TestCase(2, false, false, 0)] [TestCase(3, false, false, 0)] [TestCase(4, false, false, 0)]
    [TestCase(2, true, false, 0)] [TestCase(3, true, false, 0)] [TestCase(4, true, false, 0)]
    [TestCase(4, false, true, 0)] [TestCase(4, false, true, 8)]
    public void BoxedPairSnapshotWritesOnlyItsArrayRegion(int fieldCount, bool multiply, bool quad, int laneOffset)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes; var assembly = app.Assemblies.First();
        var helpers = assembly.GetTypeByFullName(IlGenerator.HelpersFullName)
            ?? assembly.InjectType("Cpp2ILInjected", "Cpp2ILHelpers", t.SystemObjectType, TypeAttributes.Public);
        foreach (var (name, arity) in SimdHelperCatalog.Helpers)
            if (helpers.Methods.All(m => m.Name != name))
                helpers.Methods.Add(new InjectedMethodAnalysisContext(helpers, name, t.SystemObjectType, MethodAttributes.Static,
                    Enumerable.Repeat(t.SystemObjectType, arity).ToArray()));
        var definition = new InjectedTypeAnalysisContext(assembly, "Independent", "ArrayPair" + Guid.NewGuid().ToString("N"),
            t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        for (var i = 0; i < fieldCount; i++) definition.InjectFieldContext("Part" + i, t.SystemSingleType, FieldAttributes.Public);
        var record = new GenericInstanceTypeAnalysisContext(definition, []);
        var method = definition.InjectMethodContext("Run", t.SystemVoidType, MethodAttributes.Static | MethodAttributes.Public,
            t.SystemObjectType, new SzArrayTypeAnalysisContext(record), t.SystemSingleType);
        var p = method.Parameters.Select((a, i) => new LocalVariable(a.ParameterName, new(null, "P" + i), a.ParameterType) { ParameterIndex = i }).ToArray();
        LocalVariable V(string name, TypeAnalysisContext? type = null) => new(name, new(null, name), type);
        var pointer = V("pointer", new ByRefTypeAnalysisContext(record)); var pair = V("pair", record); var result = V("result");
        var load = new Instruction(1, OpCode.Move, pair, new MemoryOperand(pointer, null, laneOffset, 0))
            { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, true, false) };
        var arithmetic = new Instruction(3, OpCode.Call, helpers.Methods.Single(m => m.Name == "SimdFMUL2"), result, pair, p[2])
            { NativeSimdOperation = new(2, 32, null, 0) };
        var store = new Instruction(4, OpCode.Move, new ArrayAccess(p[1], new Immediate(1)), multiply ? result : pair)
            { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, true, false) };
        if (quad) store.SetOperand(0, new MemoryOperand(p[1], null, app.Binary.PointerSizeBytes * 4 + fieldCount * 4 + laneOffset, 0));
        method.ParameterLocals = [.. p]; method.Locals = [.. p, pointer, pair, result]; method.AnalysisWarnings = [];
        method.ControlFlowGraph = new([
            new(0, OpCode.UnboxAddress, pointer, record, p[0]), load,
            new(2, OpCode.Move, new FieldReference(definition.Fields[0], pointer, 0), new FloatLiteral(999)),
            multiply ? arithmetic : new(3, OpCode.Nop, []), store, new(5, OpCode.Return, []),
        ]);
        // Missing width evidence must leave the complete native region available for a later pass.
        store.NativeMemoryAccess = null;
        Assert.That(PackedFloatSnapshotRecovery.Run(method), Is.False);
        Assert.That(store.Operands[1], Is.SameAs(multiply ? result : pair));
        store.NativeMemoryAccess = new(8, 64, false, true, false);
        if (quad)
        {
            load.NativeMemoryAccess = store.NativeMemoryAccess = null;
            load.NativeMemoryLane = store.NativeMemoryLane = new(16, 0, 8, false);
        }
        Assert.That(PackedFloatSnapshotRecovery.Run(method), Is.True);
        DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(app).Emit(method).GetMethod("Run")!;
        var element = run.GetParameters()[1].ParameterType.GetElementType()!;
        object Make(float start)
        {
            var value = Activator.CreateInstance(element)!;
            for (var i = 0; i < fieldCount; i++) element.GetField("Part" + i)!.SetValue(value, start + i);
            return value;
        }
        var boxed = Make(2); var array = Array.CreateInstance(element, 3);
        for (var i = 0; i < 3; i++) array.SetValue(Make(20 + i * 10), i);
        run.Invoke(null, [boxed, array, 3f]);
        Assert.That(element.GetField("Part0")!.GetValue(boxed), Is.EqualTo(999f));
        for (var i = 0; i < 3; i++)
            for (var field = 0; field < fieldCount; field++)
                Assert.That(element.GetField("Part" + field)!.GetValue(array.GetValue(i)),
                    Is.EqualTo(i == 1 && field >= laneOffset / 4 && field < laneOffset / 4 + 2 ? (2f + field) * (multiply ? 3 : 1) : 20f + i * 10 + field));
    }
}
