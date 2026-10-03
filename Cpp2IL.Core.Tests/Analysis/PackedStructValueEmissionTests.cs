using System;
using System.IO;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Graphs;

namespace Cpp2IL.Core.Tests.Analysis;

public class PackedStructValueEmissionTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp]
    public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    [TestCase("UnityEngine.Color32", "System.Int32", false, true)]
    [TestCase("UnityEngine.Color32", "System.Int64", false, true)]
    [TestCase("UnityEngine.Color32", "System.Int16", false, false)]
    [TestCase("UnityEngine.Color32", "System.Object", false, false)]
    [TestCase("UnityEngine.Color32", "System.Object", true, true)]
    [TestCase("UnityEngine.Vector2", "System.Int64", false, false)]
    [TestCase("UnityEngine.Vector3", "System.Int64", false, false)]
    [TestCase("System.Int32", "System.Int32", false, false)]
    public void RequiresCompleteIntegralLayoutAndEnoughSourceBits(string target, string source, bool immediate, bool expected)
    {
        var layout = PackedStructValueEmission.Layout(_app.AllTypes.First(t => t.FullName == target),
            _app.AllTypes.First(t => t.FullName == source), immediate);
        Assert.That(layout != null, Is.EqualTo(expected));
    }

    [TestCase("System.Int32", true)]
    [TestCase("System.Object", false)]
    [TestCase("System.Single", false)]
    public void PackedResultKeepsArithmeticScalarAndPreservesTypedConsumer(string sourceName, bool expected)
    {
        var color = _app.AllTypes.First(t => t.FullName == "UnityEngine.Color32");
        var source = _app.AllTypes.First(t => t.FullName == sourceName);
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "PackedOwner", _app.SystemTypes.SystemObjectType, System.Reflection.TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", color, System.Reflection.MethodAttributes.Static);
        var a = new LocalVariable("a", new Register(null, "X1"), source);
        var b = new LocalVariable("b", new Register(null, "X2"), source);
        var result = new LocalVariable("result", new Register(null, "X0"), color);
        var operation = new Instruction(0, OpCode.Or, result, a, b);
        var ret = new Instruction(1, OpCode.Return, result);
        method.ControlFlowGraph = new ISILControlFlowGraph([operation, ret]);
        Assert.That(PackedStructResultRecovery.Run(method), Is.EqualTo(expected));
        if (!expected) { Assert.That(operation.Destination, Is.SameAs(result)); return; }
        var bits = (LocalVariable)operation.Destination!;
        Assert.That(bits.Type!.FullName, Is.EqualTo("System.Int32"));
        var copy = method.ControlFlowGraph.Instructions.Single(i => i.OpCode == OpCode.Move);
        Assert.That(copy.Operands[0], Is.SameAs(result));
        Assert.That(copy.Operands[1], Is.SameAs(bits));
        Assert.That(ret.Operands[0], Is.SameAs(result));
        Assert.That(PackedStructResultRecovery.Run(method), Is.False);
    }

    [TestCase(64, 4294967295L, "word", true)]
    [TestCase(0, 4294967295L, "word", false)]
    [TestCase(64, 65535L, "word", false)]
    [TestCase(64, 4294967295L, "wide", false)]
    [TestCase(64, 4294967295L, "different-type", false)]
    [TestCase(64, 4294967295L, "float", false)]
    public void WholeWordMaskPreservesACompleteFourByteAggregate(int width, long mask, string shape, bool expected)
    {
        var t = _app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "Word" + Guid.NewGuid().ToString("N"),
            t.SystemValueTypeType, System.Reflection.TypeAttributes.Public | System.Reflection.TypeAttributes.SequentialLayout);
        owner.InjectFieldContext("Value", shape == "wide" ? t.SystemInt64Type : shape == "float" ? t.SystemSingleType : t.SystemInt32Type, System.Reflection.FieldAttributes.Public);
        var type = new GenericInstanceTypeAnalysisContext(owner, []);
        var sourceType = type;
        if (shape == "different-type")
        {
            var other = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "Other" + Guid.NewGuid().ToString("N"),
                t.SystemValueTypeType, System.Reflection.TypeAttributes.Public | System.Reflection.TypeAttributes.SequentialLayout);
            other.InjectFieldContext("Value", t.SystemInt32Type, System.Reflection.FieldAttributes.Public);
            sourceType = new GenericInstanceTypeAnalysisContext(other, []);
        }
        var method = owner.InjectMethodContext("Copy", type, System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static, sourceType);
        var input = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "X0"), sourceType) { ParameterIndex = 0 };
        var result = new LocalVariable("result", new Register(null, "X1"), type);
        var maskInstruction = new Instruction(0, OpCode.And, result, input, new Immediate(mask)) { Address = 0x1000, IntegerArithmeticWidth = width };
        method.ParameterLocals = [input]; method.Locals = [input, result]; method.AnalysisWarnings = [];
        method.ControlFlowGraph = new([maskInstruction, new(1, OpCode.Return, result)]);
        Assert.That(PackedStructResultRecovery.Run(method), Is.EqualTo(expected));
        if (!expected) { Assert.That(maskInstruction.OpCode, Is.EqualTo(OpCode.And)); return; }
        Assert.That(PackedStructResultRecovery.Run(method), Is.False);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Copy")!;
        var actualType = run.GetParameters()[0].ParameterType;
        foreach (var n in new[] { 0, 1, -1, int.MinValue, int.MaxValue })
        {
            var value = Activator.CreateInstance(actualType)!;
            actualType.GetField("Value")!.SetValue(value, n);
            Assert.That(actualType.GetField("Value")!.GetValue(run.Invoke(null, [value])), Is.EqualTo(n));
        }
    }

    [TestCase(1, 4)]
    [TestCase(4, 1)]
    [TestCase(4, 2)]
    public void ActualClrAggregatePreservesAllRegisterBits(int fieldBytes, int fieldCount)
    {
        var assembly = new AssemblyDefinition("Packed" + Guid.NewGuid().ToString("N"), new Version(1, 0));
        var module = new ModuleDefinition("Packed.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var type = new TypeDefinition("Tests", "Packed", TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.SequentialLayout)
        { BaseType = module.DefaultImporter.ImportType(typeof(ValueType)) };
        module.TopLevelTypes.Add(type);
        var scalar = fieldBytes == 1 ? module.CorLibTypeFactory.Byte : module.CorLibTypeFactory.UInt32;
        var fields = Enumerable.Range(0, fieldCount).Select(i => new FieldDefinition("Part" + i,
            FieldAttributes.Public, new FieldSignature(scalar))).ToList();
        foreach (var field in fields) type.Fields.Add(field);
        var method = new MethodDefinition("Run", MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(type.ToTypeSignature(), [module.CorLibTypeFactory.UInt64]));
        type.Methods.Add(method); method.CilMethodBody = new CilMethodBody();
        var il = method.CilMethodBody.Instructions;
        PackedStructValueEmission.Emit(method.CilMethodBody, type.ToTypeSignature(), module.CorLibTypeFactory.UInt64,
            fields.Select((f, i) => ((long)i * fieldBytes, (IFieldDescriptor)f, scalar.FullName)).ToList(),
            () => il.Add(CilOpCodes.Ldarg_0));
        il.Add(CilOpCodes.Ret);
        using var stream = new MemoryStream(); module.Write(stream);
        var actualType = System.Reflection.Assembly.Load(stream.ToArray()).GetType("Tests.Packed")!;
        var run = actualType.GetMethod("Run")!;
        var random = new Random(75193);
        var cases = new[] { 0UL, ulong.MaxValue, 0x8000000080000000UL, 0x0123456789ABCDEFUL }
            .Concat(Enumerable.Range(0, 128).Select(_ => unchecked((ulong)random.NextInt64(long.MinValue, long.MaxValue))));
        foreach (var bits in cases)
        {
            var value = run.Invoke(null, [bits]);
            for (var i = 0; i < fieldCount; i++)
            {
                var actual = Convert.ToUInt64(actualType.GetField("Part" + i)!.GetValue(value));
                var expected = (bits >> (i * fieldBytes * 8)) & (fieldBytes == 1 ? 255UL : uint.MaxValue);
                Assert.That(actual, Is.EqualTo(expected), $"bits={bits:X16} field={i}");
            }
        }
    }
}
