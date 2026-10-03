using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model;
using Cpp2IL.Core.Model.Contexts;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

public class VectorImmediateStoreTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    [TestCase(0x70, 1f)] [TestCase(0x34, 20f)] [TestCase(0xE0, -0.5f)] [TestCase(0x80, -2f)]
    public void NativeFourFloatImmediateStoresEveryNestedField(int imm8, float expected)
    {
        var t = _app.SystemTypes;
        var vector = MetadataQueryIndex.GetOrCreate(_app).FindType("UnityEngine.Vector4")!;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "VectorImmediate" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        owner.Fields.Add(new InjectedFieldAnalysisContext("before", t.SystemInt32Type, FieldAttributes.Public, owner, 16));
        owner.Fields.Add(new InjectedFieldAnalysisContext("vector", vector, FieldAttributes.Public, owner, 24));
        owner.Fields.Add(new InjectedFieldAnalysisContext("after", t.SystemInt32Type, FieldAttributes.Public, owner, 40));
        var method = owner.InjectMethodContext("Run", t.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static, owner);
        // FMOV V0.4S,#imm followed by STUR Q0,[X0,#24].
        uint[] words = [0x4F00F400U | ((uint)imm8 >> 5 & 7U) << 16 | ((uint)imm8 & 31U) << 5, 0x3C818000U];
        var bytes = words.SelectMany(BitConverter.GetBytes).ToArray(); method.RawBytes = new BinarySlice(bytes);
        var native = Disassembler.Disassemble(bytes, 0, new Disassembler.Options(true, true, false)).ToList();
        List<Instruction> body = [];
        var lifter = new NewArmV8InstructionSet();
        for (var index = 0; index < native.Count; index++) lifter.ConvertInstructionStatement(native[index], native, index, body, [], method);
        var lane = unchecked((uint)BitConverter.SingleToInt32Bits(expected));
        var expectedPair = unchecked((long)((ulong)lane << 32 | lane));
        foreach (var name in new[] { "V0_L", "V0_H" })
            Assert.That(body.Single(i => i.Destination is Register r && r.Name == name).Operands[1],
                Is.TypeOf<Immediate>().With.Property(nameof(Immediate.Value)).EqualTo(expectedPair));
        Assert.That(body.Count(i => i.Destination is MemoryOperand), Is.EqualTo(2));
        body.Add(new(body.Count, OpCode.Return));
        method.ParameterOperands = [new Register(null, "X0")]; method.AnalysisWarnings = [];
        method.ControlFlowGraph = new(body); method.DominatorInfo = new(method.ControlFlowGraph);
        SsaForm.Build(method); LocalVariables.CreateAll(method);
        // CreateAll assigns parameter identities, while the normal inference pass supplies
        // their signature types. Seed that entry fact before testing the isolated store pass.
        var receiver = method.ParameterLocals.Single();
        receiver.Type = method.Parameters[receiver.ParameterIndex].ParameterType;
        Assert.That(PackedFieldStoreRecovery.Run(method), Is.True);
        SsaForm.Remove(method); DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        var generated = run.GetParameters()[0].ParameterType;
        var instance = Activator.CreateInstance(generated)!;
        generated.GetField("before")!.SetValue(instance, 123); generated.GetField("after")!.SetValue(instance, 456);
        run.Invoke(null, [instance]);
        var nested = generated.GetField("vector")!; var actual = nested.GetValue(instance)!;
        foreach (var field in nested.FieldType.GetFields(BindingFlags.Public | BindingFlags.Instance))
            Assert.That(BitConverter.SingleToInt32Bits((float)field.GetValue(actual)!), Is.EqualTo(unchecked((int)lane)));
        Assert.That(generated.GetField("before")!.GetValue(instance), Is.EqualTo(123));
        Assert.That(generated.GetField("after")!.GetValue(instance), Is.EqualTo(456));
    }
}
