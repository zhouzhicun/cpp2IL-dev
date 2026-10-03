using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class PackedEnumStoreTests
{
    [TestCase(false, false)] [TestCase(false, true)]
    [TestCase(true, false)] [TestCase(true, true)]
    public void NativePairStoresBothEnumsByUnderlyingRepresentation(bool narrow, bool constant)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes; var assembly = app.Assemblies.First();
        var underlying = narrow ? t.SystemInt16Type : t.SystemInt32Type;
        var enumBase = app.AllTypes.First(x => x.FullName == "System.Enum");
        var enumeration = new InjectedTypeAnalysisContext(assembly, "Independent", "Enum" + Guid.NewGuid().ToString("N"), enumBase, TypeAttributes.Public | TypeAttributes.Sealed);
        enumeration.EnumUnderlyingType = underlying;
        enumeration.Fields.Add(new InjectedFieldAnalysisContext("value__", underlying, FieldAttributes.Public | FieldAttributes.SpecialName | FieldAttributes.RTSpecialName, enumeration, 0));
        var owner = new InjectedTypeAnalysisContext(assembly, "Independent", "Owner" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var width = narrow ? 4 : 8;
        for (var i = 0; i < 2; i++) owner.Fields.Add(new InjectedFieldAnalysisContext("Part" + i, enumeration, FieldAttributes.Public, owner, 16 + i * width / 2));
        owner.Fields.Add(new InjectedFieldAnalysisContext("After", t.SystemInt32Type, FieldAttributes.Public, owner, 16 + width));
        var scalar = narrow ? t.SystemSingleType : t.SystemDoubleType;
        var method = owner.InjectMethodContext("Run", t.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static, owner, scalar);
        var p = method.Parameters.Select((a, i) => new LocalVariable(a.ParameterName, new(null, "P" + i), a.ParameterType) { ParameterIndex = i }).ToArray();
        var raw = narrow ? 0xfffe1234UL : 0xfffffffe12345678UL;
        IOperand bits = constant ? narrow ? new FloatLiteral(BitConverter.Int32BitsToSingle(unchecked((int)raw))) : new DoubleLiteral(BitConverter.Int64BitsToDouble(unchecked((long)raw))) : p[1];
        var store = new Instruction(0, OpCode.Move, new MemoryOperand(p[0], null, 16, 0), bits)
            { MemoryAccessSize = width, NativeMemoryAccess = new(width, width * 8, false, true, false) };
        method.ControlFlowGraph = new([store, new(1, OpCode.Return)]); method.ParameterLocals = [.. p]; method.Locals = [.. p]; method.AnalysisWarnings = [];
        Assert.That(PackedFieldStoreRecovery.Run(method), Is.True);
        var run = new AggregateExecutionHarness(app).Emit(method).GetMethod("Run")!;
        var runtimeOwner = run.GetParameters()[0].ParameterType; var target = Activator.CreateInstance(runtimeOwner)!;
        runtimeOwner.GetField("After")!.SetValue(target, 998);
        object input = narrow ? (object)BitConverter.Int32BitsToSingle(unchecked((int)raw)) : BitConverter.Int64BitsToDouble(unchecked((long)raw));
        run.Invoke(null, [target, input]);
        Assert.That(Convert.ToInt64(runtimeOwner.GetField("Part0")!.GetValue(target)), Is.EqualTo(narrow ? 0x1234 : 0x12345678));
        Assert.That(Convert.ToInt64(runtimeOwner.GetField("Part1")!.GetValue(target)), Is.EqualTo(-2));
        Assert.That(runtimeOwner.GetField("After")!.GetValue(target), Is.EqualTo(998));
    }
}
