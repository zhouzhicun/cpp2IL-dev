using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeVirtualCallContractTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private TypeAnalysisContext Type(string name) => MetadataQueryIndex.GetOrCreate(_app).FindType(name)!;

    [TestCase("System.IO.MemoryStream", "Read", 3, "System.IO.Stream")]
    [TestCase("System.IO.MemoryStream", "Flush", 0, "System.IO.Stream")]
    [TestCase("System.IO.MemoryStream", "ToString", 0, "System.Object")]
    public void UsesTheDeclarationOfTheSameNativeSlot(string type, string name, int count, string owner)
    {
        var concrete = Type(type).Methods.FirstOrDefault(m => m.Name == name && m.Parameters.Count == count);
        concrete ??= Type("System.Object").Methods.Single(m => m.Name == name && m.Parameters.Count == count);
        var declaration = NativeVirtualCallContract.Declaration(concrete);
        Assert.That(declaration.DeclaringType!.FullName, Is.EqualTo(owner));
        Assert.That(declaration.Name, Is.EqualTo(name));
        Assert.That(declaration.Parameters.Select(p => p.ParameterType.FullName), Is.EqualTo(concrete.Parameters.Select(p => p.ParameterType.FullName)));
        Assert.That(declaration.ReturnType.FullName, Is.EqualTo(concrete.ReturnType.FullName));
    }

    [TestCase("System.Int32", "ToString", 0)]
    [TestCase("System.IO.BinaryReader", "Read", 0)]
    [TestCase("System.IO.MemoryStream", "ToArray", 0)]
    public void ValueTypeNewSlotAndNonVirtualMethodsKeepTheirContract(string type, string name, int count)
    {
        var method = Type(type).Methods.Single(m => m.Name == name && m.Parameters.Count == count);
        Assert.That(NativeVirtualCallContract.Declaration(method), Is.SameAs(method));
    }

    [Test]
    public void ProvisionalDerivedClassHeaderDoesNotForceReceiverToOneOverride()
    {
        var observed = Type("System.IO.MemoryStream"); var contract = Type("System.IO.Stream");
        var implementation = observed.Methods.Single(m => m.Name == "Read" && m.Parameters.Count == 3);
        var declaration = contract.Methods.Single(m => m.Name == "Read" && m.Parameters.Count == 3);
        LocalVariable L(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
        var receiver = L("receiver", contract);
        var klass = L("klass", new RuntimeClassTypeAnalysisContext(observed, observed.DeclaringAssembly));
        var result = L("result", implementation.ReturnType); var target = L("target");
        var pointer = _app.Binary.PointerSizeBytes;
        var offset = RuntimeLayoutContract.Offset(_app, "Il2CppClass.vtable", pointer == 8 ? 0x138 : 0xBC) + implementation.Definition!.slot * 2L * pointer;
        var call = new Instruction(1, OpCode.IndirectCall, target, result, receiver,
            L("buffer", implementation.Parameters[0].ParameterType), new Immediate(0), new Immediate(1)) { CallArgumentLayout = CallArgumentLayout.Signature };
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Caller", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", implementation.ReturnType, MethodAttributes.Public | MethodAttributes.Static);
        method.ControlFlowGraph = new([new(0, OpCode.Move, target, new MemoryOperand(klass, addend: offset)), call, new(2, OpCode.Return, result)]);
        method.Locals = [receiver, klass, result, target]; method.ParameterLocals = [receiver]; method.AnalysisWarnings = [];
        Assert.That(MetadataResolver.ResolveVirtualCalls(method), Is.True);
        Assert.That(call.Operands[0], Is.SameAs(declaration));
        Assert.That(call.RequiresVirtualDispatch, Is.True);
        Assert.That(receiver.Type, Is.SameAs(contract));
    }

    [TestCase(false)] [TestCase(true)]
    public void StandaloneVirtualSlotRetainsDispatchAndClassHeaderObject(bool methodInfoHalf)
    {
        var observed = Type("System.IO.MemoryStream"); var contract = Type("System.IO.Stream");
        var implementation = observed.Methods.Single(m => m.Name == "Read" && m.Parameters.Count == 3);
        var receiver = new LocalVariable("receiver", new Register(null, "RECEIVER"), contract);
        var klass = new LocalVariable("klass", new Register(null, "KLASS"), new RuntimeClassTypeAnalysisContext(observed, observed.DeclaringAssembly));
        var target = new LocalVariable("target", new Register(null, "TARGET"), _app.SystemTypes.SystemIntPtrType);
        var pointer = _app.Binary.PointerSizeBytes;
        var offset = RuntimeLayoutContract.Offset(_app, "Il2CppClass.vtable", pointer == 8 ? 0x138 : 0xBC)
            + implementation.Definition!.slot * 2L * pointer + (methodInfoHalf ? pointer : 0);
        var header = new Instruction(0, OpCode.Move, klass, new MemoryOperand(receiver)) { MemoryAccessSize = pointer };
        var load = new Instruction(1, OpCode.Move, target, new MemoryOperand(klass, addend: offset));
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Slot", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Read", _app.SystemTypes.SystemIntPtrType, MethodAttributes.Public | MethodAttributes.Static);
        method.ControlFlowGraph = new([header, load, new(2, OpCode.Return, target)]);
        method.Locals = [receiver, klass, target]; method.ParameterLocals = [receiver]; method.AnalysisWarnings = [];
        if (methodInfoHalf) Assert.That(MetadataResolver.ResolveVirtualCalls(method), Is.True);
        else MultiTargetVirtualCall.Run(method);
        Assert.That(load.Operands[1], Is.TypeOf<RuntimeMethodInfoAnalysisContext>());
        var info = (RuntimeMethodInfoAnalysisContext)load.Operands[1];
        Assert.That(info.RequiresVirtualDispatch, Is.True);
        Assert.That(info.VirtualDispatchReceiver, Is.SameAs(receiver));
        Assert.That(info.RepresentedMethod.DeclaringType!.FullName, Is.EqualTo("System.IO.Stream"));
    }
}
