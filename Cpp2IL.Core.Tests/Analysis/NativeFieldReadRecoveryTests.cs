using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeFieldReadRecoveryTests
{
    [TestCase("value")] [TestCase("byref")] [TestCase("branch")]
    [TestCase("same-owner")] [TestCase("public")] [TestCase("unproved")]
    [TestCase("ordered")] [TestCase("address")] [TestCase("store")]
    public void ForeignPrivateReadUsesOnlyProvedGetterAtTheOriginalReadPoint(string shape)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes;
        var record = new TypeAnalysisContext(t.SystemInt64Type.Definition!, t.SystemInt64Type.DeclaringAssembly)
        {
            OverrideName = "Hidden" + Guid.NewGuid().ToString("N"), OverrideNamespace = "Independent",
            OverrideAttributes = TypeAttributes.Public | TypeAttributes.SequentialLayout,
            OverrideBaseType = t.SystemValueTypeType,
        };
        record.Fields.Clear(); record.Methods.Clear();
        var field = new MetadataLayoutTestField("First", t.SystemInt32Type,
            shape == "public" ? FieldAttributes.Public : FieldAttributes.Private, record, 0);
        record.Fields.Add(field);
        record.Fields.Add(new MetadataLayoutTestField("Second", t.SystemInt32Type, FieldAttributes.Private, record, 4));
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "Reader" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = new InjectedMethodAnalysisContext(shape == "same-owner" ? record : owner, "Run", t.SystemInt32Type,
            MethodAttributes.Public | MethodAttributes.Static, [shape == "byref" ? new ByRefTypeAnalysisContext(record) : record]);
        var parameter = new LocalVariable(method.Parameters[0].ParameterName, new(null, "X0"), method.Parameters[0].ParameterType) { ParameterIndex = 0 };
        var result = new LocalVariable("read", new(null, "RESULT"), t.SystemInt32Type);
        var getter = new InjectedMethodAnalysisContext(record, "ReadFirst", t.SystemInt32Type, MethodAttributes.Public, []);
        var read = new Instruction(1, OpCode.Move, result, new FieldReference(field, parameter, 0)) { Address = 0x1234 };
        if (shape == "ordered") { read.MemoryAccessSize = 4; read.NativeMemoryAccess = new(4, 32, false, false, true); }
        if (shape == "address") read.SetOperand(1, new AddressOf(read.Operands[1]));
        if (shape == "store") read.SetOperands(new FieldReference(field, parameter, 0), new Immediate(17));
        method.ControlFlowGraph = new([shape == "branch" ? new(0, OpCode.Jump, read) : new(0, OpCode.Nop), read, new(2, OpCode.Return, result)]);
        method.Locals = [parameter, result]; method.ParameterLocals = [parameter]; method.AnalysisWarnings = [];
        var valid = shape is "value" or "byref" or "branch";
        Assert.That(NativeFieldReadRecovery.Run(method, f => shape == "unproved" ? null : getter), Is.EqualTo(valid));
        if (!valid) return;
        var call = method.ControlFlowGraph.Instructions.Single(i => i.OpCode == OpCode.Call);
        Assert.That(call.Address, Is.EqualTo(0x1234));
        Assert.That(NativeFieldReadRecovery.Run(method, _ => getter), Is.False);
        var harness = new AggregateExecutionHarness(app);
        var definition = harness.Method(getter);
        var runtimeField = definition.DeclaringType!.Fields.Single(f => f.Name == "First");
        runtimeField.Attributes = AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes.Private;
        definition.CilMethodBody = new CilMethodBody();
        definition.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        definition.CilMethodBody.Instructions.Add(CilOpCodes.Ldfld, runtimeField);
        definition.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var run = harness.Emit(method).GetMethod("Run")!;
        var type = run.GetParameters()[0].ParameterType;
        if (type.IsByRef) type = type.GetElementType()!;
        var random = new Random(171);
        for (var n = 0; n < 512; n++)
        {
            var value = n == 0 ? int.MinValue : (int)random.NextInt64(int.MinValue, (long)int.MaxValue + 1);
            var input = Activator.CreateInstance(type)!;
            type.GetField("First", BindingFlags.Instance | BindingFlags.NonPublic)!.SetValue(input, value);
            Assert.That(run.Invoke(null, [input]), Is.EqualTo(value));
        }
    }
}
