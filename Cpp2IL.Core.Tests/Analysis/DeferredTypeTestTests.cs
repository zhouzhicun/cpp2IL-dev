using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class DeferredTypeTestTests
{
    [TestCase(0)] [TestCase(1)] [TestCase(2)]
    public void RuntimeArrayElementNeedsAllocationProofNotCovariantParameterType(int allocationKind)
    {
        var allocated = allocationKind != 0;
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes;
        var arrayType = new SzArrayTypeAnalysisContext(t.SystemObjectType);
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "ArrayTest" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", t.SystemObjectType, MethodAttributes.Public | MethodAttributes.Static, arrayType, t.SystemObjectType);
        var array = new LocalVariable("array", new Register(null, "ARRAY"), arrayType);
        var obj = new LocalVariable("value", new Register(null, "VALUE"), t.SystemObjectType);
        var klass = new LocalVariable("klass", new Register(null, "CLASS"), new RuntimeClassTypeAnalysisContext(arrayType, owner.DeclaringAssembly));
        var result = new LocalVariable("result", new Register(null, "RESULT"));
        var allocation = allocated ? new Instruction(0, OpCode.NewArr, array, arrayType, new Immediate(1)) : new Instruction(0, OpCode.Nop);
        if (allocationKind == 2) allocation = new Instruction(0, OpCode.Call, new StringLiteral("SzArrayNew"), array, arrayType, new Immediate(1));
        var header = new Instruction(1, OpCode.Move, klass, new MemoryOperand(array)) { MemoryAccessSize = 8 };
        var call = new Instruction(2, OpCode.Call, new StringLiteral("il2cpp_codegen_object_is_inst"), result, obj, new MemoryOperand(klass, addend: 0x40));
        method.ParameterLocals = allocated ? [obj] : [array, obj]; method.Locals = [array, obj, klass, result];
        method.ControlFlowGraph = new([allocation, header, call, new(3, OpCode.Return, result)]);
        KeyFunctionRecovery.Run(method);
        Assert.That(call.OpCode, Is.EqualTo(allocated ? OpCode.IsInst : OpCode.ArrayElementIsInst));
        if (allocated) Assert.That(call.Operands[1], Is.SameAs(t.SystemObjectType));
        else
        {
            // A declared object[] may contain a string[] at runtime. Preserve the
            // dynamic test rather than lowering it to an unconditional object cast.
            Assert.That(call.Operands[1], Is.SameAs(obj));
            Assert.That(call.Operands[2], Is.SameAs(array));
        }
    }

    [TestCase(false)] [TestCase(true)]
    public void UnknownTypeDoesNotProveSuccessAndLaterMetadataRestoresTheCheck(bool runtimeElementClass)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var obj = app.SystemTypes.SystemObjectType;
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "TypeTest" + Guid.NewGuid().ToString("N"), obj, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", obj, MethodAttributes.Public | MethodAttributes.Static, obj);
        var source = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "X1"), obj) { ParameterIndex = 0 };
        var klass = new LocalVariable("klass", new Register(null, "X2"));
        var result = new LocalVariable("result", new Register(null, "X0"));
        var call = new Instruction(0, OpCode.Call, new StringLiteral("il2cpp_codegen_object_is_inst"), result, source,
            runtimeElementClass ? new MemoryOperand(klass, addend: 0x40) : klass);
        method.ParameterLocals = [source]; method.Locals = [source, klass, result]; method.AnalysisWarnings = [];
        method.ControlFlowGraph = new([call, new(1, OpCode.Return, result)]);
        KeyFunctionRecovery.Run(method);
        Assert.That(call.OpCode, Is.EqualTo(OpCode.Call));
        call.SetOperand(3, app.SystemTypes.SystemStringType);
        KeyFunctionRecovery.Run(method);
        Assert.That(call.OpCode, Is.EqualTo(OpCode.IsInst));
        LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(app).Emit(method).GetMethod("Run")!;
        Assert.That(run.Invoke(null, [new object()]), Is.Null);
        Assert.That(run.Invoke(null, ["value"]), Is.EqualTo("value"));
        Assert.That(run.Invoke(null, [null]), Is.Null);
    }
}
