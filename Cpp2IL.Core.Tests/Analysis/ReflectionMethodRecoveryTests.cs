using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Tests.Analysis;

public class ReflectionMethodRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    private InjectedMethodAnalysisContext? _reflectionApi;
    [OneTimeSetUp] public void Load()
    {
        _app = TestGameLoader.LoadSimple2019Game();
        // The small Unity fixture strips this unused API; supply its actual BCL signature.
        var type = MetadataQueryIndex.GetOrCreate(_app).FindType("System.Reflection.MethodBase")!;
        Assert.That(type, Is.Not.Null);
        if (!type.Methods.Any(m => m.Name == "GetCurrentMethod"))
        {
            _reflectionApi = new(type, "GetCurrentMethod", type, MethodAttributes.Public | MethodAttributes.Static, []);
            type.Methods.Add(_reflectionApi);
        }
    }
    [OneTimeTearDown] public void RestoreFixture()
    {
        if (_reflectionApi != null) _reflectionApi.DeclaringType!.Methods.Remove(_reflectionApi);
    }
    private MethodAnalysisContext Caller()
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "ReflectionOwner", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Observe", _app.SystemTypes.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static);
        method.ParameterLocals = []; method.Locals = []; method.AnalysisWarnings = [];
        return method;
    }
    private static LocalVariable L(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
    private static Instruction Call(IOperand argument, LocalVariable result) => new(4, OpCode.Call, new Immediate(0x1234), result, argument)
    {
        NativeHelperSummary = new(new NativeCallPrototype("il2cpp_codegen_get_method_object", NativeAbiType.Pointer, NativeAbiType.Pointer),
            [0x1234, 0x2000], NativeHelperKind.ReflectionMethodObject)
    };

    [Test] public void EmittedReflectionReturnsTheActualExecutingMethod()
    {
        var method = Caller();
        method.ReturnType = MetadataQueryIndex.GetOrCreate(_app).FindType("System.Reflection.MethodBase")!;
        var result = L("result"); var call = Call(new RuntimeMethodInfoAnalysisContext(method, _app.Assemblies.First()), result);
        method.ControlFlowGraph = new([call, new(5, OpCode.Return, result)]); method.Locals.Add(result);
        Assert.That(ReflectionMethodRecovery.Run(method), Is.True);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Observe")!;
        Assert.That(run.Invoke(null, null), Is.EqualTo(run));
    }

    [Test] public void RecoveredReflectionNamePreservesNativeVirtualDispatch()
    {
        var method = Caller(); method.ReturnType = _app.SystemTypes.SystemStringType;
        var reflectionType = MetadataQueryIndex.GetOrCreate(_app).FindType("System.Reflection.MethodBase")!;
        var name = MetadataQueryIndex.GetOrCreate(_app).FindType("System.Reflection.MemberInfo")!.Methods.Single(m => m.Name == "get_Name");
        var result = L("reflection", reflectionType); var text = L("name", _app.SystemTypes.SystemStringType);
        var klass = L("klass", new RuntimeClassTypeAnalysisContext(reflectionType, reflectionType.DeclaringAssembly));
        var pointer = L("function");
        var reflection = Call(new RuntimeMethodInfoAnalysisContext(method, _app.Assemblies.First()), result);
        var size = _app.Binary.PointerSizeBytes;
        var offset = RuntimeLayoutContract.Offset(_app, "Il2CppClass.vtable", size == 8 ? 0x138 : 0xBC) + name.Definition!.slot * 2L * size;
        var load = new Instruction(5, OpCode.Move, pointer, new MemoryOperand(klass, addend: offset));
        var invoke = new Instruction(6, OpCode.IndirectCall, pointer, text, result) { CallArgumentLayout = CallArgumentLayout.Signature };
        method.ControlFlowGraph = new([reflection, load, invoke, new(7, OpCode.Return, text)]); method.Locals = [result, text, klass, pointer];
        Assert.That(ReflectionMethodRecovery.Run(method), Is.True);
        Assert.That(MetadataResolver.ResolveVirtualCalls(method), Is.True);
        Assert.That(invoke.Operands[0], Is.SameAs(name));
        Assert.That(invoke.RequiresVirtualDispatch, Is.True);
        DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Observe")!;
        Assert.That(run.Invoke(null, null), Is.EqualTo("Observe"));
    }

    [TestCase("direct")] [TestCase("copy")] [TestCase("hidden-parameter")]
    public void ProvenCurrentMethodBecomesManagedReflection(string source)
    {
        var method = Caller(); var handle = new RuntimeMethodInfoAnalysisContext(method, _app.Assemblies.First());
        var local = L("method", handle); var result = L("result");
        var call = Call(source == "direct" ? handle : local, result);
        var instructions = new List<Instruction>();
        if (source == "copy") instructions.Add(new(1, OpCode.Move, local, handle));
        if (source == "hidden-parameter") { local.IsMethodInfo = true; method.ParameterLocals.Add(local); }
        instructions.Add(call); instructions.Add(new(5, OpCode.Return)); method.ControlFlowGraph = new(instructions);
        Assert.That(ReflectionMethodRecovery.Run(method), Is.True);
        Assert.That(call.Operands[0], Is.InstanceOf<MethodAnalysisContext>());
        Assert.That(((MethodAnalysisContext)call.Operands[0]).FullName, Does.Contain("MethodBase::GetCurrentMethod"));
        Assert.That(result.Type!.FullName, Is.EqualTo("System.Reflection.MethodBase"));
        Assert.That(call.Operands.Count, Is.EqualTo(2));
    }

    [TestCase("type-only")] [TestCase("other-method")] [TestCase("generic-method")] [TestCase("generic-owner")]
    [TestCase("narrow-copy")] [TestCase("unproved-wrapper")]
    public void WeakOrConflictingIdentityCannotBecomeCurrentMethod(string change)
    {
        var method = Caller(); var represented = change == "other-method" ? Caller() : method;
        if (change == "generic-method") method.GenericParameters.Add(new("T", 0, LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_MVAR, 0, method));
        if (change == "generic-owner") method.DeclaringType!.GenericParameters.Add(new("T", 0, LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_VAR, 0, method.DeclaringType));
        var handle = new RuntimeMethodInfoAnalysisContext(represented, _app.Assemblies.First());
        var local = L("method", handle); var call = Call(change is "type-only" or "narrow-copy" ? local : handle, L("result"));
        if (change == "unproved-wrapper") call.NativeHelperSummary = null;
        var instructions = new List<Instruction>();
        if (change == "narrow-copy")
        {
            var origin = L("origin", handle);
            instructions.Add(new(1, OpCode.Move, origin, handle));
            instructions.Add(new(2, OpCode.Move, local, origin) { IntegerMoveWidth = 32 });
        }
        instructions.Add(call); instructions.Add(new(5, OpCode.Return)); method.ControlFlowGraph = new(instructions);
        Assert.That(ReflectionMethodRecovery.Run(method), Is.False);
        Assert.That(call.Operands[0], Is.TypeOf<Immediate>());
    }

    [TestCase(75, 3, "valid")] [TestCase(83, 1, "valid")]
    [TestCase(83, 1, "wrong-mask")] [TestCase(83, 1, "wrong-offset")]
    [TestCase(83, 1, "ordered")] [TestCase(83, 1, "type-only")]
    public void NonGenericFlagRequiresExactLayoutAndReadEvidence(int offset, int bit, string change)
    {
        var previous = RuntimeLayoutContract.Get(_app);
        try
        {
            RuntimeLayoutContract.Attach(_app, new Dictionary<string, int> { ["MethodInfo.size"] = 88 },
                $"         0 | struct MethodInfo\n    {offset}:{bit}-{bit} |   uint8_t is_inflated\n           | [sizeof=88, align=8]\n");
            var method = Caller(); var handle = new RuntimeMethodInfoAnalysisContext(method, _app.Assemblies.First());
            var pointer = L("method", handle); var flags = L("flags"); var result = L("masked");
            var load = new Instruction(1, OpCode.Move, flags, new MemoryOperand(pointer, null, offset + (change == "wrong-offset" ? 1 : 0), 0))
                { MemoryAccessSize = 1, NativeMemoryAccess = new(1, 32, false, false, change == "ordered") };
            var and = new Instruction(2, OpCode.And, result, flags, new Immediate(1L << (bit + (change == "wrong-mask" ? 1 : 0))));
            var instructions = new List<Instruction>();
            if (change != "type-only") instructions.Add(new(0, OpCode.Move, pointer, handle));
            instructions.Add(load); instructions.Add(and); instructions.Add(new(3, OpCode.Return)); method.ControlFlowGraph = new(instructions);
            Assert.That(ReflectionMethodRecovery.Run(method), Is.EqualTo(change == "valid"));
            Assert.That(and.OpCode, Is.EqualTo(change == "valid" ? OpCode.Move : OpCode.And));
            if (change == "valid") Assert.That(((Immediate)and.Operands[1]).Value, Is.Zero);
        }
        finally { _app.PutExtraData(RuntimeLayoutContract.ContextKey, previous!); }
    }
}
