using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

public class Arm64WideningMultiplyTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    [Test, Combinatorial]
    public void DecodedCellArrayAddressReadsTheActualField([Values(false,true)] bool unsigned,
        [Values(0,4,8,16)] int fieldOffset, [Values(false,true)] bool nested)
    {
        var t = _app.SystemTypes;
        var definition = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "Cell" + Guid.NewGuid().ToString("N"),
            t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        var vector = nested ? new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "Vector" + Guid.NewGuid().ToString("N"),
            t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout) : definition;
        vector.InjectFieldContext("Head", t.SystemSingleType, FieldAttributes.Public);
        vector.InjectFieldContext("Other", t.SystemSingleType, FieldAttributes.Public);
        vector.InjectFieldContext("Third", t.SystemSingleType, FieldAttributes.Public);
        if (nested) definition.InjectFieldContext("pos", new GenericInstanceTypeAnalysisContext(vector,[]), FieldAttributes.Public);
        definition.InjectFieldContext("Object", t.SystemObjectType, FieldAttributes.Public);
        var element = new GenericInstanceTypeAnalysisContext(definition, []);
        Assert.That(Cpp2IL.Core.Utils.TypeSizes.UnboxedSize(element, 8), Is.EqualTo(24));
        var resultType = fieldOffset == 16 ? t.SystemObjectType : t.SystemSingleType;
        var method = definition.InjectMethodContext("Read", resultType, MethodAttributes.Public | MethodAttributes.Static,
            new SzArrayTypeAnalysisContext(element), t.SystemUInt64Type);
        var p = method.Parameters.Select((a,i) => new LocalVariable(a.ParameterName, new Register(null,"P"+i), a.ParameterType) {ParameterIndex=i}).ToArray();
        var stride = new LocalVariable("stride", new Register(null,"X11"), t.SystemInt32Type);
        var registers = new Dictionary<string, LocalVariable> { ["X8"] = p[0], ["X9"] = p[1], ["X11"] = stride };
        List<Instruction> lifted = [];
        var native = Disassembler.Disassemble(BitConverter.GetBytes(unsigned ? 0x9BAB2128U : 0x9B2B2128U), 0xCD72E8).ToList();
        new NewArmV8InstructionSet().ConvertInstructionStatement(native[0], native, 0, lifted, [], method);
        method.Locals = [..p, stride]; method.ParameterLocals = [..p]; method.AnalysisWarnings = [];
        foreach (var instruction in lifted)
        {
            var dest = (Register)instruction.Operands[0];
            for (var i=1; i<instruction.Operands.Count; i++)
                if (instruction.Operands[i] is Register source) instruction.SetOperand(i, registers[source.Name]);
            var kind = instruction.OpCode == OpCode.Convert ? (TypeAnalysisContext)instruction.Operands[1] : t.SystemInt64Type;
            var result = new LocalVariable("v"+method.Locals.Count,dest,kind);
            instruction.SetOperand(0,result); registers[dest.Name]=result; method.Locals.Add(result);
        }
        var returned = new LocalVariable("returned",new Register(null,"RESULT"),resultType);
        var width = fieldOffset == 16 ? 8 : 4;
        var read = new Instruction(100,OpCode.Move,returned,new MemoryOperand(registers["X8"],addend:32+fieldOffset))
            {MemoryAccessSize=width,NativeMemoryAccess=new(width,width*8,false,fieldOffset!=16,false)};
        method.Locals.Add(returned);
        method.ControlFlowGraph = new([new(-1,OpCode.Move,stride,new Immediate(24)),..lifted,read,new(101,OpCode.Return,returned)]);
        SsaSimplifier.Run(method);
        for (var round=0; round<8 && ConstantFolder.Run(method); round++) SsaSimplifier.Run(method);
        ArrayRecovery.Run(method);
        Assert.That(read.Operands[1],Is.TypeOf<FieldReference>());
        DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Read")!;
        var type = run.GetParameters()[0].ParameterType.GetElementType()!;
        var array = Array.CreateInstance(type,3); var reference = new object();
        for(var i=0;i<3;i++)
        {
            var cell = Activator.CreateInstance(type)!;
            var valueType = nested ? type.GetField("pos")!.FieldType : type;
            var value = nested ? Activator.CreateInstance(valueType)! : cell;
            valueType.GetField("Head")!.SetValue(value,10.25f+i); valueType.GetField("Other")!.SetValue(value,20.5f+i);
            valueType.GetField("Third")!.SetValue(value,30.75f+i);
            if(nested) type.GetField("pos")!.SetValue(cell,value);
            type.GetField("Object")!.SetValue(cell,reference);
            array.SetValue(cell,i);
        }
        for(var i=0;i<3;i++)
        {
            var actual = run.Invoke(null,[array,0x1234567800000000UL+(ulong)i]);
            if(fieldOffset==16) Assert.That(actual,Is.SameAs(reference));
            else Assert.That(actual,Is.EqualTo((fieldOffset==0?10.25f:fieldOffset==4?20.5f:30.75f)+i));
        }
        Assert.That(()=>run.Invoke(null,[array,0xFFFFFFFFUL]),Throws.TypeOf<TargetInvocationException>().With.InnerException.TypeOf<IndexOutOfRangeException>());
    }

    [TestCase(false, -1L, -1L), TestCase(true, -1L, 4294967295L)]
    [TestCase(false, 0x80000000L, -2147483648L), TestCase(true, 0x80000000L, 2147483648L)]
    public void ConstantWordExtensionRetainsTheExplicitSourceSignedness(bool unsigned, long value, long expected)
    {
        var source = unsigned ? _app.SystemTypes.SystemUInt32Type : _app.SystemTypes.SystemInt32Type;
        var wide = unsigned ? _app.SystemTypes.SystemUInt64Type : _app.SystemTypes.SystemInt64Type;
        var result = new LocalVariable("r",new Register(null,"R"),wide);
        var convert = new Instruction(0,OpCode.Convert,result,wide,new Immediate(value),source);
        ConstantFolder.Run(new Cpp2IL.Core.Graphs.ISILControlFlowGraph([convert]));
        Assert.That(convert.OpCode,Is.EqualTo(OpCode.Move));
        Assert.That(((Immediate)convert.Operands[1]).Value,Is.EqualTo(expected));
    }

    // Rd aliases Rn: widening must consume the old low word before writing the result.
    [TestCase(0x9B210800U, Arm64Mnemonic.SMADDL, false, false, true)]
    [TestCase(0x9BA10800U, Arm64Mnemonic.UMADDL, true, false, true)]
    [TestCase(0x9B218800U, Arm64Mnemonic.SMSUBL, false, true, true)]
    [TestCase(0x9BA18800U, Arm64Mnemonic.UMSUBL, true, true, true)]
    [TestCase(0x9B217C00U, Arm64Mnemonic.SMULL, false, false, false)]
    [TestCase(0x9BA17C00U, Arm64Mnemonic.UMULL, true, false, false)]
    [TestCase(0x9B21FC00U, Arm64Mnemonic.SMNEGL, false, true, false)]
    [TestCase(0x9BA1FC00U, Arm64Mnemonic.UMNEGL, true, true, false)]
    public void DecodedLongMultiplyExecutesLowWordExtensionsAndWideArithmetic(uint encoding,
        Arm64Mnemonic mnemonic, bool unsigned, bool subtract, bool accumulate)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "LongMultiply",
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var type = unsigned ? _app.SystemTypes.SystemUInt64Type : _app.SystemTypes.SystemInt64Type;
        var method = owner.InjectMethodContext("Run", type, MethodAttributes.Public | MethodAttributes.Static,
            _app.SystemTypes.SystemUInt64Type, _app.SystemTypes.SystemUInt64Type, type);
        var parameters = method.Parameters.Select((p, i) => new LocalVariable(p.ParameterName,
            new Register(null, "X" + i), p.ParameterType) { ParameterIndex = i }).ToArray();
        var values = parameters.ToDictionary(p => p.Register.Name);
        var arm = Disassembler.Disassemble(BitConverter.GetBytes(encoding), 0xCD72E8).ToList();
        Assert.That(arm[0].Mnemonic, Is.EqualTo(mnemonic));
        List<Instruction> body = [];
        new NewArmV8InstructionSet().ConvertInstructionStatement(arm[0], arm, 0, body, [], method);
        method.Locals = [.. parameters]; method.ParameterLocals = [.. parameters]; method.AnalysisWarnings = [];
        foreach (var instruction in body)
        {
            var destination = (Register)instruction.Operands[0];
            for (var i = 1; i < instruction.Operands.Count; i++)
                if (instruction.Operands[i] is Register source) instruction.SetOperand(i, values[source.Name]);
            var resultType = instruction.OpCode == OpCode.Convert ? (TypeAnalysisContext)instruction.Operands[1]
                : instruction.Operands[1] is LocalVariable input ? input.Type! : type;
            var result = new LocalVariable("v" + method.Locals.Count, destination, resultType);
            instruction.SetOperand(0, result); values[destination.Name] = result; method.Locals.Add(result);
        }
        body.Add(new(body.Count, OpCode.Return, values["X0"]));
        method.ControlFlowGraph = new(body);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        // Products independently calculated from the low 32 bits, including signed boundaries and high-word garbage.
        (ulong A, ulong B, long Signed, ulong Unsigned)[] products =
        [
            (0, ulong.MaxValue, 0, 0),
            (0x1234567800000003, 0xABCDEF0000000007, 21, 21),
            (0xFFFFFFFF, 24, -24, 103079215080),
            (0x80000000, 2, -4294967296, 4294967296),
            (0xFFFFFFFF, 0xFFFFFFFF, 1, 0xFFFFFFFE00000001),
            (0x80000000, 0x80000000, 4611686018427387904, 4611686018427387904),
            (0x7FFFFFFF, 0x7FFFFFFF, 4611686014132420609, 4611686014132420609)
        ];
        foreach (var p in products)
        foreach (var accumulator in new ulong[] { 0, 17, 0x100000000, 0x7FFFFFFFFFFFFFFF, ulong.MaxValue })
        {
            var product = unsigned ? p.Unsigned : unchecked((ulong)p.Signed);
            var acc = accumulate ? accumulator : 0;
            var expected = subtract ? unchecked(acc - product) : unchecked(acc + product);
            object argument = unsigned ? (object)accumulator : unchecked((long)accumulator);
            var actual = run.Invoke(null, [p.A, p.B, argument]);
            var bits = unsigned ? (ulong)actual! : unchecked((ulong)(long)actual!);
            Assert.That(bits, Is.EqualTo(expected), $"{mnemonic}: {p.A:X}, {p.B:X}, {accumulator:X}");
        }
        Assert.That(body.Where(i => i.OpCode is OpCode.Multiply or OpCode.Add or OpCode.Subtract or OpCode.Negate)
            .All(i => i.IntegerArithmeticWidth == 64), Is.True, "Address proofs need the native arithmetic width");
    }
}
