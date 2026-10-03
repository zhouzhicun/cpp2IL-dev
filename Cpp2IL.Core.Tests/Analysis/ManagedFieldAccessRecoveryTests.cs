using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class ManagedFieldAccessRecoveryTests
{
    [TestCase("local", true)] [TestCase("store-last", true)]
    [TestCase("call", false)] [TestCase("escape", false)] [TestCase("write-through", false)]
    public void AddressSnapshotRequiresReadOnlyUsesAndNoInterveningEffects(string shape, bool expected)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes;
        var record = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "Cell", t.SystemValueTypeType, TypeAttributes.Public);
        var field = record.InjectFieldContext("X", t.SystemInt32Type, FieldAttributes.Public);
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "AddressReader", t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", t.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static, record);
        var value = new LocalVariable("value", new Register(null, "VALUE"), record);
        var pointer = new LocalVariable("ptr", new Register(null, "PTR"), new ByRefTypeAnalysisContext(record));
        var scalar = new LocalVariable("scalar", new Register(null, "SCALAR"), t.SystemInt32Type);
        var definition = new Instruction(0, OpCode.Move, pointer, new AddressOf(value));
        var gap = shape == "call" ? new Instruction(1, OpCode.CallVoid, new StringLiteral("unknown")) : new Instruction(1, OpCode.Nop);
        var read = shape switch
        {
            "escape" => new Instruction(2, OpCode.CallVoid, new StringLiteral("unknown"), pointer),
            "write-through" => new Instruction(2, OpCode.Move, new FieldReference(field, pointer, 0), new Immediate(7)),
            "store-last" => new Instruction(2, OpCode.Move, new FieldReference(field, value, 0), new FieldReference(field, pointer, 0)),
            _ => new Instruction(2, OpCode.Move, scalar, new FieldReference(field, pointer, 0)),
        };
        method.ControlFlowGraph = new([definition, gap, read, new(3, OpCode.Return)]);
        method.Locals = [value, pointer, scalar]; method.ParameterLocals = [value];
        Assert.That(ManagedFieldAccessRecovery.ReadOnlyAddress(pointer, definition, new MatchContext(method)), Is.EqualTo(expected));
    }

    [TestCase(false)] [TestCase(true)]
    public void UnnamedByteOverlayUsesPublicFieldsAndPreservesAllBits(bool write)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes;
        var record = new TypeAnalysisContext(t.SystemInt32Type.Definition!, t.SystemInt32Type.DeclaringAssembly)
        { OverrideName = "Union" + Guid.NewGuid().ToString("N"), OverrideNamespace = "Independent",
            OverrideAttributes = TypeAttributes.Public | TypeAttributes.ExplicitLayout, OverrideBaseType = t.SystemValueTypeType };
        record.Fields.Clear(); record.Methods.Clear();
        var hidden = new MetadataLayoutTestField("Packed", t.SystemUInt32Type, FieldAttributes.Private, record, 0); record.Fields.Add(hidden);
        for (var n = 0; n < 4; n++) record.Fields.Add(new MetadataLayoutTestField("Byte" + n, t.SystemByteType, FieldAttributes.Public, record, n));
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(a => a != record.DeclaringAssembly), "Independent", "Caller", t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", write ? record : t.SystemUInt32Type, MethodAttributes.Public | MethodAttributes.Static, record, t.SystemUInt32Type);
        var value = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "VALUE"), record) { ParameterIndex = 0 };
        var bits = new LocalVariable(method.Parameters[1].ParameterName, new Register(null, "BITS"), t.SystemUInt32Type) { ParameterIndex = 1 };
        var result = new LocalVariable("result", new Register(null, "RESULT"), t.SystemUInt32Type);
        var field = new FieldReference(hidden, value, 0);
        method.ParameterLocals = [value, bits]; method.Locals = [value, bits, result]; method.AnalysisWarnings = [];
        method.ControlFlowGraph = write ? new([new(0, OpCode.Move, field, bits), new(1, OpCode.Return, value)])
            : new([new(0, OpCode.Move, result, field), new(1, OpCode.Return, result)]);
        ManagedFieldAccessRecovery.Run(method);
        Assert.That(method.ControlFlowGraph.Instructions.SelectMany(i => i.Operands).OfType<FieldReference>().Any(f => f.Field == hidden), Is.False);
        LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(app, preserveFieldVisibility: true).Emit(method).GetMethod("Run")!;
        var type = run.GetParameters()[0].ParameterType;
        foreach (var word in new[] { 0U, 1U, 0x80402010U, 0xFFFFFFFFU, 0x00FF00FFU })
        {
            var instance = Activator.CreateInstance(type)!;
            for (var n = 0; n < 4; n++) type.GetField("Byte" + n)!.SetValue(instance, (byte)(word >> (n * 8)));
            var returned = run.Invoke(null, [instance, write ? ~word : 0U])!;
            if (!write) Assert.That(returned, Is.EqualTo(word));
            else for (var n = 0; n < 4; n++) Assert.That(type.GetField("Byte" + n)!.GetValue(returned), Is.EqualTo((byte)(~word >> (n * 8))));
        }
    }
}
