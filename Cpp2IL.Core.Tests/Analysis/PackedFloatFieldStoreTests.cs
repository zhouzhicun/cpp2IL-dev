using System;
using System.Linq;
using System.Reflection;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Idioms;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using OpCode = Cpp2IL.Core.ISIL.OpCode;

namespace Cpp2IL.Core.Tests.Analysis;

public class PackedFloatFieldStoreTests
{
    [TestCase(false, null)] [TestCase(true, null)]
    [TestCase(true, "ordered")] [TestCase(true, "width")] [TestCase(true, "unproved")]
    public void FieldPairSnapshotsSurviveOwnerMutationAndWriteOnlyTwoLanes(bool storePair, string? boundary)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes; var assembly = app.Assemblies.First();
        var helpers = assembly.GetTypeByFullName(IlGenerator.HelpersFullName)
            ?? assembly.InjectType("Cpp2ILInjected", "Cpp2ILHelpers", t.SystemObjectType, TypeAttributes.Public);
        foreach (var (name, arity) in SimdHelperCatalog.Helpers)
            if (helpers.Methods.All(m => m.Name != name))
                helpers.Methods.Add(new InjectedMethodAnalysisContext(helpers, name, t.SystemObjectType, MethodAttributes.Static,
                    Enumerable.Repeat(t.SystemObjectType, arity).ToArray()));
        GenericInstanceTypeAnalysisContext Record(params (string Name, TypeAnalysisContext Type)[] fields)
        {
            var definition = new InjectedTypeAnalysisContext(assembly, "Independent", "Fields" + Guid.NewGuid().ToString("N"),
                t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
            foreach (var (name, type) in fields) definition.InjectFieldContext(name, type, FieldAttributes.Public);
            return new(definition, []);
        }
        var vector = Record(("x", t.SystemSingleType), ("y", t.SystemSingleType), ("z", t.SystemSingleType), ("w", t.SystemSingleType));
        var record = Record(("uv", vector), ("tail", t.SystemInt32Type));
        var method = ((InjectedTypeAnalysisContext)record.GenericType).InjectMethodContext("Run", t.SystemSingleType, MethodAttributes.Public | MethodAttributes.Static,
            record, record, new ByRefTypeAnalysisContext(record), t.SystemSingleType);
        var mutate = ((InjectedTypeAnalysisContext)record.GenericType).InjectMethodContext("Mutate", t.SystemVoidType, MethodAttributes.Static, new ByRefTypeAnalysisContext(record));
        var p = method.Parameters.Select((parameter, i) => new LocalVariable(parameter.ParameterName, new(null, "P" + i), parameter.ParameterType) { ParameterIndex = i }).ToArray();
        LocalVariable V(string name, TypeAnalysisContext? type = null) => new(name, new(null, name), type);
        var a = V("V11", vector); var b = V("V13", vector); var sub = V("SUB"); var mul = V("MUL"); var sum = V("SUM"); var extracted = V("EXTRACT");
        var uv = record.GenericType.Fields.Single(f => f.Name == "uv");
        Instruction Call(int index, string name, LocalVariable destination, params IOperand[] inputs)
            => new(index, OpCode.Call, [helpers.Methods.Single(m => m.Name == name), destination, .. inputs]);
        var subtract = Call(3, "SimdFSUB2", sub, a, b); subtract.NativeSimdOperation = new(2, 32, null, null);
        var multiply = Call(4, "SimdFMUL2", mul, sub, p[3]); multiply.NativeSimdOperation = new(2, 32, null, 0);
        var add = Call(5, "SimdFADD2", sum, b, mul); add.NativeSimdOperation = new(2, 32, null, null);
        var store = new Instruction(6, OpCode.Move, new FieldReference(uv, p[2], 0), sum)
            { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, true, false), Address = 0x1E391E4 };
        var extract = Call(6, "SimdEXTRACTS2", extracted, sum, new Immediate(1));
        method.Locals = [.. p, a, b, sub, mul, sum, extracted]; method.ParameterLocals = [.. p]; method.AnalysisWarnings = [];
        method.ControlFlowGraph = new([
            new(0, OpCode.Move, a, new FieldReference(uv, p[0], 0))
                { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, true, false), Address = 0x1E38F08 },
            new(1, OpCode.Move, b, new FieldReference(uv, p[1], 0))
                { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, true, false), Address = 0x1E38F0C },
            new(2, OpCode.CallVoid, mutate, new AddressOf(p[0])), subtract, multiply, add,
            storePair ? store : extract, new(7, OpCode.Return, storePair ? new FloatLiteral(0) : extracted),
        ]);
        if (boundary != null)
        {
            var native = store.NativeMemoryAccess;
            if (boundary == "ordered") store.NativeMemoryAccess = new(8, 64, false, true, true);
            if (boundary == "width") store.MemoryAccessSize = 4;
            if (boundary == "unproved") store.NativeMemoryAccess = null;
            Assert.That(PackedFloatSnapshotRecovery.Run(method), Is.False, "an incomplete or ordered store must keep the packed region pending");
            Assert.That(store.Operands[1], Is.SameAs(sum));
            // New evidence may enable the next pass; a pending region must remain intact.
            store.MemoryAccessSize = 8; store.NativeMemoryAccess = native;
        }
        Assert.That(PackedFloatSnapshotRecovery.Run(method), Is.True, "the original load site remains valid even when its owner is address-taken and later mutated");
        DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        Assert.That(method.ControlFlowGraph.Instructions.Any(i => i.IsCall && i.Operands[0] is MethodAnalysisContext { DeclaringType.FullName: IlGenerator.HelpersFullName }), Is.False);
        var harness = new AggregateExecutionHarness(app);
        var nativeMutate = harness.Method(mutate); nativeMutate.CilMethodBody = new();
        nativeMutate.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        nativeMutate.CilMethodBody.Instructions.Add(CilOpCodes.Initobj, harness.Signature(record).ToTypeDefOrRef());
        nativeMutate.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var run = harness.Emit(method).GetMethod("Run")!; var recordType = run.GetParameters()[0].ParameterType;
        object Make(params object[] values) { var index = 0; return AggregateExecutionHarness.Make(recordType, values, ref index); }
        object[] args = [Make(2f, 5f, 30f, 40f, 11), Make(10f, 17f, 60f, 70f, 22), Make(80f, 81f, 91f, 92f, 99), .25f];
        Assert.That(run.Invoke(null, args), Is.EqualTo(storePair ? 0f : 14f));
        Assert.That(AggregateExecutionHarness.Flatten(args[2]), Is.EqualTo(storePair ? new object[] { 8f, 14f, 91f, 92f, 99 } : [80f, 81f, 91f, 92f, 99]));
    }
}
