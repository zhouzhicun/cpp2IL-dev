using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Tests.Analysis;

public class ArrayExplicitAliasTests
{
    [TestCase("valid", 0)] [TestCase("valid", 4)]
    [TestCase("valid", 0, true)] [TestCase("valid", 4, true)]
    [TestCase("different-type", 0)] [TestCase("partial-overlap", 4)] [TestCase("gap", 0)]
    public void ExactAliasesReferToOneStorageCell(string shape, int offset, bool wideSource = false)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes;
        // Reuse an eight-byte metadata extent in a separate context, without modifying
        // the fixture's original type or metadata. Fields and names are independent.
        var record = new TypeAnalysisContext(t.SystemInt64Type.Definition!, t.SystemInt64Type.DeclaringAssembly)
        {
            OverrideName = "AliasRecord" + Guid.NewGuid().ToString("N"), OverrideNamespace = "Independent",
            OverrideAttributes = TypeAttributes.Public | TypeAttributes.ExplicitLayout,
            OverrideBaseType = t.SystemValueTypeType,
        };
        record.Fields.Clear(); record.Methods.Clear();
        void Field(string name, int at, TypeAnalysisContext type) => record.Fields.Add(new MetadataLayoutTestField(name, type, FieldAttributes.Public, record, at));
        Field("First", 0, t.SystemInt32Type); Field("FirstAlias", 0, shape == "different-type" ? t.SystemSingleType : t.SystemInt32Type);
        if (shape != "gap") Field("Second", 4, t.SystemInt32Type);
        Field("SecondAlias", shape == "partial-overlap" ? 2 : shape == "gap" ? 6 : 4,
            shape == "gap" ? t.SystemInt16Type : t.SystemInt32Type);
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "Uses" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", t.SystemInt32Type, MethodAttributes.Public | MethodAttributes.Static,
            new SzArrayTypeAnalysisContext(record), t.SystemInt32Type, wideSource ? t.SystemInt64Type : t.SystemInt32Type);
        var p = method.Parameters.Select((a, i) => new LocalVariable(a.ParameterName, new(null, "P" + i), a.ParameterType) { ParameterIndex = i }).ToArray();
        var result = new LocalVariable("result", new(null, "R"), t.SystemInt32Type);
        var read = new Instruction(0, OpCode.Move, result, new MemoryOperand(p[0], p[1], 32 + offset, 8))
            { MemoryAccessSize = 4, NativeMemoryAccess = new(4, 32, false, false, false) };
        var store = new Instruction(1, OpCode.Move, new MemoryOperand(p[0], p[1], 32 + offset, 8), p[2])
            { MemoryAccessSize = 4, NativeMemoryAccess = new(4, 32, false, false, false) };
        method.ParameterLocals = [.. p]; method.Locals = [.. p, result]; method.AnalysisWarnings = [];
        method.ControlFlowGraph = new([read, store, new(2, OpCode.Return, result)]);
        Assert.That(TypeSizes.UnboxedSize(record, 8), Is.EqualTo(8));
        var before = method.ControlFlowGraph.Instructions.Select(i => i.ToString()).ToArray();
        var changed = ArrayFieldStoreRecovery.RecoverScalarElements(method);
        if (wideSource)
        {
            ArrayRecovery.Run(method);
            changed = store.Operands[0] is FieldReference;
        }
        Assert.That(changed, Is.EqualTo(shape == "valid"));
        if (!changed) { Assert.That(method.ControlFlowGraph.Instructions.Select(i => i.ToString()), Is.EqualTo(before)); return; }
        DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(app).Emit(method).GetMethod("Run")!;
        var element = run.GetParameters()[0].ParameterType.GetElementType()!;
        var array = Array.CreateInstance(element, 3);
        for (var i = 0; i < 3; i++)
        {
            var value = Activator.CreateInstance(element)!;
            element.GetField("First")!.SetValue(value, 10 + i); element.GetField("Second")!.SetValue(value, 20 + i);
            array.SetValue(value, i);
        }
        object replacement = wideSource ? (object)unchecked((long)0x12345678FFFFFC19UL) : -999;
        Assert.That(run.Invoke(null, [array, 1, replacement]), Is.EqualTo(offset == 0 ? 11 : 21));
        for (var i = 0; i < 3; i++)
        foreach (var name in new[] { "First", "FirstAlias", "Second", "SecondAlias" })
            Assert.That(element.GetField(name)!.GetValue(array.GetValue(i)),
                Is.EqualTo(i == 1 && name.StartsWith(offset == 0 ? "First" : "Second") ? -999 : (name.StartsWith("First") ? 10 : 20) + i));
    }
}
