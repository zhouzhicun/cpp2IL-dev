using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class UnboxAddressRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static LocalVariable L(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);

    [TestCase(false, false)] [TestCase(false, true)] [TestCase(true, false)] [TestCase(true, true)]
    public void AliasedScalarReadsAndWritesUseTheOriginalBox(bool doubleWidth, bool copyAlias)
    {
        var type = doubleWidth ? _app.SystemTypes.SystemDoubleType : _app.SystemTypes.SystemSingleType;
        var width = doubleWidth ? 8 : 4;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "BoxStorage" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Update", type, MethodAttributes.Public | MethodAttributes.Static, _app.SystemTypes.SystemObjectType, type);
        var input = L(method.Parameters[0].ParameterName, _app.SystemTypes.SystemObjectType);
        var replacement = L(method.Parameters[1].ParameterName, type);
        var pointer = L("pointer"); var alias = L("alias"); var result = L("result", type);
        var unbox = new Instruction(0, OpCode.Call, new StringLiteral("il2cpp_vm_object_unbox"), pointer, input) { Address = 0x1200 };
        var through = copyAlias ? alias : pointer;
        var write = new Instruction(2, OpCode.Move, new MemoryOperand(through), replacement)
            { MemoryAccessSize = width, NativeMemoryAccess = new(width, width * 8, false, true, false) };
        var read = new Instruction(3, OpCode.Move, result, new MemoryOperand(pointer))
            { MemoryAccessSize = width, NativeMemoryAccess = new(width, width * 8, false, true, false) };
        method.ControlFlowGraph = new ISILControlFlowGraph([unbox, new(1, OpCode.Move, alias, pointer), write, read, new(4, OpCode.Return, result)]);
        method.ParameterLocals = [input, replacement]; method.Locals = [input, replacement, pointer, alias, result]; method.AnalysisWarnings = [];
        KeyFunctionRecovery.RewriteUnboxAs(unbox, method, type);
        Assert.That(unbox.OpCode, Is.EqualTo(OpCode.UnboxAddress));
        Assert.That(unbox.Destination, Is.SameAs(pointer));
        Assert.That(unbox.Address, Is.EqualTo(0x1200UL));
        LocalVariables.ResolveTypesAndFields(method);
        Assert.That(alias.Type, Is.TypeOf<ByRefTypeAnalysisContext>());
        Assert.That(write.OpCode, Is.EqualTo(OpCode.WriteMemory));
        Assert.That(read.OpCode, Is.EqualTo(OpCode.ReadMemory));
        SsaForm.Remove(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Update")!;
        object boxed = doubleWidth ? (object)1.25d : 1.25f;
        object changed = doubleWidth ? (object)(-2.5d) : -2.5f;
        Assert.That(run.Invoke(null, [boxed, changed]), Is.EqualTo(changed));
        Assert.That(boxed, Is.EqualTo(changed), "unbox returns the original object's storage, not a copy");
        var wrong = Assert.Throws<TargetInvocationException>(() => run.Invoke(null, [new object(), changed]));
        Assert.That(wrong!.InnerException, Is.TypeOf<InvalidCastException>());
        var nil = Assert.Throws<TargetInvocationException>(() => run.Invoke(null, [null, changed]));
        Assert.That(nil!.InnerException, Is.TypeOf<NullReferenceException>());
    }

    [TestCase(2)] [TestCase(3)] [TestCase(5)]
    public void NonzeroOffsetsMapToConcreteFieldsAndMutateOnlyThatField(int count)
    {
        var definition = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "BoxRecord" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        for (var i = 0; i < count; i++) definition.InjectFieldContext("Part" + i, _app.SystemTypes.SystemInt32Type, FieldAttributes.Public);
        var type = new GenericInstanceTypeAnalysisContext(definition, []);
        var method = definition.InjectMethodContext("Update", _app.SystemTypes.SystemObjectType, MethodAttributes.Public | MethodAttributes.Static,
            _app.SystemTypes.SystemObjectType, _app.SystemTypes.SystemInt32Type);
        var input = L(method.Parameters[0].ParameterName, _app.SystemTypes.SystemObjectType);
        var replacement = L(method.Parameters[1].ParameterName, _app.SystemTypes.SystemInt32Type);
        var pointer = L("pointer"); var alias = L("alias");
        var unbox = new Instruction(0, OpCode.Call, new StringLiteral("il2cpp_object_unbox"), pointer, input);
        var write = new Instruction(2, OpCode.Move, new MemoryOperand(alias, addend: (count - 1) * 4), replacement)
            { MemoryAccessSize = 4, NativeMemoryAccess = new(4, 32, false, false, false) };
        method.ControlFlowGraph = new ISILControlFlowGraph([unbox, new(1, OpCode.Move, alias, pointer), write, new(3, OpCode.Return, input)]);
        method.ParameterLocals = [input, replacement]; method.Locals = [input, replacement, pointer, alias]; method.AnalysisWarnings = [];
        KeyFunctionRecovery.RewriteUnboxAs(unbox, method, type);
        LocalVariables.ResolveTypesAndFields(method);
        Assert.That(write.Operands[0], Is.TypeOf<FieldReference>());
        Assert.That(((FieldReference)write.Operands[0]).Field.Name, Is.EqualTo("Part" + (count - 1)));
        SsaForm.Remove(method); LocalVariables.RemoveUnused(method);
        var emitted = new AggregateExecutionHarness(_app).Emit(method);
        var run = emitted.GetMethod("Update")!;
        var emittedType = emitted.Assembly.GetTypes().Single(t => t.GetFields().Length == count);
        var boxed = Activator.CreateInstance(emittedType)!;
        for (var i = 0; i < count; i++) emittedType.GetField("Part" + i)!.SetValue(boxed, i + 11);
        Assert.That(run.Invoke(null, [boxed, 987]), Is.SameAs(boxed));
        for (var i = 0; i < count; i++)
            Assert.That(emittedType.GetField("Part" + i)!.GetValue(boxed), Is.EqualTo(i == count - 1 ? 987 : i + 11));
    }
}
