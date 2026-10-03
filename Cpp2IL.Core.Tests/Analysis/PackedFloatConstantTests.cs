using System;
using System.Linq;
using System.Collections.Generic;
using Cpp2IL.Core.InstructionSets;
using Disarm;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class PackedFloatConstantTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    [TestCase(0, false, false, false)] [TestCase(1, false, false, false)]
    [TestCase(0, true, false, false)] [TestCase(1, true, false, false)]
    [TestCase(0, true, true, false)] [TestCase(1, true, true, false)]
    [TestCase(0, false, false, true)] [TestCase(1, false, false, true)]
    public void NativePackedImmediateKeepsBothIndependentFloatBitPatterns(int lane, bool distinct, bool loop, bool nativeBroadcast)
    {
        var t = _app.SystemTypes; var assembly = _app.Assemblies.First();
        var vector = new InjectedTypeAnalysisContext(assembly, "Independent", "ConstantPair" + Guid.NewGuid().ToString("N"),
            t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        vector.InjectFieldContext("x", t.SystemSingleType, FieldAttributes.Public).Offset = 0;
        vector.InjectFieldContext("y", t.SystemSingleType, FieldAttributes.Public).Offset = 4;
        var array = new SzArrayTypeAnalysisContext(new GenericInstanceTypeAnalysisContext(vector, []));
        Assert.That(Cpp2IL.Core.Utils.Arm64HfaLayout.Get(array.ElementType), Has.Count.EqualTo(2));
        var method = vector.InjectMethodContext("Run", t.SystemSingleType, MethodAttributes.Public | MethodAttributes.Static, array);
        var input = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "INPUT"), array);
        var packed = new LocalVariable("packed", new Register(null, "V1"));
        var sum = new LocalVariable("sum", new Register(null, "V2"));
        var extracted = new LocalVariable("extracted", new Register(null, "V0"), t.SystemSingleType);
        var helperOwner = new InjectedTypeAnalysisContext(assembly, "Cpp2ILInjected", "Cpp2ILHelpers", t.SystemObjectType, TypeAttributes.Public);
        var add = helperOwner.InjectMethodContext("SimdFADD2", t.SystemObjectType, MethodAttributes.Static, t.SystemObjectType, t.SystemObjectType);
        var extract = helperOwner.InjectMethodContext("SimdEXTRACTS2", t.SystemObjectType, MethodAttributes.Static, t.SystemObjectType, t.SystemInt32Type);
        var first = nativeBroadcast ? 20f : distinct ? 3.25f : 0f; var second = nativeBroadcast ? 20f : distinct ? -2.5f : 0f;
        var bits = unchecked((long)((ulong)(uint)BitConverter.SingleToInt32Bits(second) << 32 | (uint)BitConverter.SingleToInt32Bits(first)));
        IOperand constant = new Immediate(bits);
        if (nativeBroadcast)
        {
            // FMOV V2.2S,#20.0 must supply two IEEE-754 lanes, not one double literal.
            var bytes = BitConverter.GetBytes(0x0F01F682U); method.RawBytes = new BinarySlice(bytes);
            var native = Disassembler.Disassemble(bytes, 0, new Disassembler.Options(true, true, false)).ToList();
            List<Instruction> lifted = [];
            new NewArmV8InstructionSet().ConvertInstructionStatement(native[0], native, 0, lifted, [], method);
            constant = lifted.Single(i => i.Destination is Register { Name: "V2" }).Operands[1];
            Assert.That(constant, Is.TypeOf<Immediate>());
            Assert.That(((Immediate)constant).Value, Is.EqualTo(bits));
        }
        var read = new Instruction(0, OpCode.Move, packed, new ArrayAccess(input, new Immediate(0)))
            { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, true, false) };
        var operation = new Instruction(1, OpCode.Call, add, sum, packed, constant) { NativeSimdOperation = new(2, 32, null, null) };
        var take = new Instruction(2, OpCode.Call, extract, extracted, sum, new Immediate(lane));
        method.Locals = [input, packed, sum, extracted]; method.ParameterLocals = [input]; method.AnalysisWarnings = [];
        if (!loop) method.ControlFlowGraph = new([read, operation, take, new(3, OpCode.Return, extracted)]);
        else
        {
            var carried = new LocalVariable("carried", new Register(null, "CARRIED"));
            var zero = new LocalVariable("zero", new Register(null, "ZERO"), t.SystemInt32Type);
            var count = new LocalVariable("count", new Register(null, "COUNT"), t.SystemInt32Type);
            var next = new LocalVariable("next", new Register(null, "NEXT"), t.SystemInt32Type);
            var again = new LocalVariable("again", new Register(null, "AGAIN"), t.SystemBooleanType);
            method.Locals.AddRange([carried, zero, count, next, again]);
            var phi = new Instruction(-1, OpCode.Phi, carried, packed, sum);
            var counter = new Instruction(-1, OpCode.Phi, count, zero, next);
            operation.SetOperand(2, carried);
            method.ControlFlowGraph = new([read, new(-1, OpCode.Move, zero, new Immediate(0)), new(-1, OpCode.Jump, phi), phi, counter,
                operation, new(-1, OpCode.Add, next, count, new Immediate(1)), new(-1, OpCode.CheckLess, again, next, new Immediate(3)),
                new(-1, OpCode.ConditionalJump, phi, again), take, new(-1, OpCode.Return, extracted)]);
            var join = method.ControlFlowGraph.Blocks.Single(b => b.Instructions.Contains(phi));
            phi.SetOperands(new IOperand[] { carried }.Concat(join.Predecessors.Select(b => b.Instructions.Contains(read) ? (IOperand)packed : sum)).ToList());
            counter.SetOperands(new IOperand[] { count }.Concat(join.Predecessors.Select(b => b.Instructions.Contains(read) ? (IOperand)zero : next)).ToList());
        }
        Assert.That(PackedFloatSnapshotRecovery.Run(method), Is.True);
        if (loop) SsaForm.Remove(method);
        DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        Assert.That(method.ControlFlowGraph.Instructions.Any(i => i.NativeSimdOperation != null), Is.False);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        var element = run.GetParameters()[0].ParameterType.GetElementType()!;
        var values = Array.CreateInstance(element, 1); var value = Activator.CreateInstance(element)!;
        element.GetField("x")!.SetValue(value, 10f); element.GetField("y")!.SetValue(value, 20f); values.SetValue(value, 0);
        Assert.That(run.Invoke(null, [values]), Is.EqualTo(lane == 0 ? 10f + first * (loop ? 3 : 1) : 20f + second * (loop ? 3 : 1)));
    }
}
