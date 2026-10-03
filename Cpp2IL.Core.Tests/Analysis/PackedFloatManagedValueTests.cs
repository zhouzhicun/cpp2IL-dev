using System;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class PackedFloatManagedValueTests
{
    [TestCase(false, false)] [TestCase(true, false)] [TestCase(false, true)] [TestCase(true, true)]
    public void InsertCapturesBothFieldsAtTheirReadSitesAndPassesACompleteManagedValue(bool capturedLow, bool viaCall)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes; var assembly = app.Assemblies.First();
        var owner = new InjectedTypeAnalysisContext(assembly, "Independent", "Source" + Guid.NewGuid().ToString("N"),
            t.SystemObjectType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        owner.InjectFieldContext("x", t.SystemSingleType, FieldAttributes.Public);
        owner.InjectFieldContext("y", t.SystemSingleType, FieldAttributes.Public);
        var ownerType = new GenericInstanceTypeAnalysisContext(owner, []);
        var shape = new InjectedTypeAnalysisContext(assembly, "Independent", "Pair" + Guid.NewGuid().ToString("N"),
            t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        shape.InjectFieldContext("x", t.SystemSingleType, FieldAttributes.Public);
        shape.InjectFieldContext("y", t.SystemSingleType, FieldAttributes.Public);
        var pair = new GenericInstanceTypeAnalysisContext(shape, []);
        var method = owner.InjectMethodContext("Run", pair, MethodAttributes.Public | MethodAttributes.Static, ownerType);
        var input = new LocalVariable(method.Parameters[0].ParameterName, new(null, "INPUT"), ownerType) { ParameterIndex = 0 };
        var low = new LocalVariable("low", new(null, "LOW"), t.SystemSingleType);
        var result = new LocalVariable("result", new(null, "RESULT"), pair);
        var returned = new LocalVariable("returned", new(null, "RETURNED"), pair);
        var layout = Cpp2IL.Core.Analysis.GenericInstanceFieldLayout.Layout(ownerType, 8).ToArray();
        var x = new FieldReference(layout[0].Field, input, (int)layout[0].Offset);
        var y = new FieldReference(layout[1].Field, input, (int)layout[1].Offset);
        var helpers = new InjectedTypeAnalysisContext(assembly, "Cpp2ILInjected", "Cpp2ILHelpers", t.SystemObjectType, TypeAttributes.Public);
        var insertMethod = helpers.InjectMethodContext("SimdINSERTS4", t.SystemObjectType, MethodAttributes.Static,
            t.SystemObjectType, t.SystemObjectType, t.SystemObjectType, t.SystemObjectType);
        var insert = new Instruction(3, OpCode.Call, insertMethod, result, capturedLow ? low : x, y, new Immediate(1), new Immediate(0))
            { NativeSimdOperation = new(2, 32, null, null) };
        var echo = owner.InjectMethodContext("Echo", pair, MethodAttributes.Public | MethodAttributes.Static, pair);
        var call = new Instruction(5, OpCode.Call, echo, returned, result) { CallArgumentLayout = CallArgumentLayout.Signature };
        method.ControlFlowGraph = new([
            new(0, OpCode.Move, low, x) { FloatingMoveWidth = 32 },
            new(1, OpCode.Move, x, new FloatLiteral(12345)), insert,
            new(4, OpCode.Move, y, new FloatLiteral(-9876)), viaCall ? call : new(5, OpCode.Nop),
            new(6, OpCode.Return, viaCall ? returned : result) ]);
        method.Locals = [input, low, result, returned]; method.ParameterLocals = [input]; method.AnalysisWarnings = [];
        Assert.That(PackedFloatSnapshotRecovery.Run(method), Is.True);
        Assert.That(method.ControlFlowGraph.Instructions.Any(i => i.IsCall && ReferenceEquals(i.Operands[0], insertMethod)), Is.False);
        DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        var harness = new AggregateExecutionHarness(app);
        if (viaCall)
        {
            var definition = harness.Method(echo); echo.PutExtraData("AsmResolverMethod", definition);
            definition.CilMethodBody = new CilMethodBody();
            definition.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
            definition.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        }
        var run = harness.Emit(method).GetMethod("Run")!;
        var sourceType = run.GetParameters()[0].ParameterType; var resultType = run.ReturnType;
        var random = new Random(4203);
        int[] edges = [0, int.MinValue, 0x3f800000, 0x7f800000, unchecked((int)0xff800000), 0x7fc12345, 1, -1];
        for (var n = 0; n < 256; n++)
        {
            var a = n < edges.Length ? edges[n] : (int)random.NextInt64(int.MinValue, (long)int.MaxValue + 1);
            var b = n < edges.Length ? edges[edges.Length - 1 - n] : (int)random.NextInt64(int.MinValue, (long)int.MaxValue + 1);
            var source = Activator.CreateInstance(sourceType)!;
            sourceType.GetField("x")!.SetValue(source, BitConverter.Int32BitsToSingle(a));
            sourceType.GetField("y")!.SetValue(source, BitConverter.Int32BitsToSingle(b));
            var value = run.Invoke(null, [source])!;
            Assert.That(BitConverter.SingleToInt32Bits((float)resultType.GetField("x")!.GetValue(value)!),
                Is.EqualTo(capturedLow ? a : BitConverter.SingleToInt32Bits(12345f)));
            Assert.That(BitConverter.SingleToInt32Bits((float)resultType.GetField("y")!.GetValue(value)!), Is.EqualTo(b));
            Assert.That(sourceType.GetField("x")!.GetValue(source), Is.EqualTo(12345f));
            Assert.That(sourceType.GetField("y")!.GetValue(source), Is.EqualTo(-9876f));
        }
    }
}
