using System;
using System.IO;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.BinaryStructures;
using AMethod = AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes;
using AType = AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes;

namespace Cpp2IL.Core.Tests.Analysis;

public class ReferenceMemoryRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static LocalVariable L(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
    private static Instruction Store(LocalVariable pointer, IOperand value, bool ordered = false) =>
        new(1, OpCode.Move, new MemoryOperand(pointer), value)
        { Address = 0x1234, NativeMemoryAccess = new(8, 64, false, false, ordered), MemoryAccessSize = 8 };
    private delegate T Writer<T>(ref T target, T next);
    private sealed class Holder<T>(T value) { public T Value = value; }

    [TestCase("null", false)] [TestCase("null", true)]
    [TestCase("literal", false)] [TestCase("literal", true)]
    [TestCase("value", false)] [TestCase("value", true)]
    public void ActualGeneratorWritesCallerStorageAndPreservesPreviousRead(string source, bool ordered)
    {
        Execute<object>(_app.SystemTypes.SystemObjectType, source, ordered);
        Execute<string>(_app.SystemTypes.SystemStringType, source, ordered);
    }

    private void Execute<T>(TypeAnalysisContext type, string source, bool ordered) where T : class
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "ReferenceWriter",
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var context = new InjectedMethodAnalysisContext(owner, "Write", type, MethodAttributes.Public | MethodAttributes.Static,
            [new ByRefTypeAnalysisContext(type), type], ["target", "next"]);
        var target = L("target", context.Parameters[0].ParameterType); var next = L("next", type); var previous = L("previous", type);
        var store = Store(target, source == "null" ? new Immediate(0) : source == "literal" ? new StringLiteral("kept literal") : next, ordered);
        context.Locals = [target, next, previous]; context.ParameterLocals = [target, next]; context.AnalysisWarnings = [];
        context.ControlFlowGraph = new ISILControlFlowGraph([
            new(0, OpCode.Move, previous, new MemoryOperand(target)), store, new(2, OpCode.Return, previous)]);
        Assert.That(MetadataResolver.ResolveFieldOffsets(context), Is.True);
        Assert.That(store.OpCode, Is.EqualTo(OpCode.WriteMemory));
        Assert.That(store.Destination, Is.Null, "a byref write is a side effect, not an SSA definition of the address");
        DeadCodeEliminator.Run(context);
        Assert.That(context.ControlFlowGraph.Instructions, Does.Contain(store));
        Assert.That(ReferenceMemoryRecovery.TryLift(store, 8), Is.False);

        // Independent CLR metadata: do not mutate the shared game model's primitive types.
        var module = new ModuleDefinition("writer.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        var core = ModuleDefinition.FromFile(typeof(object).Assembly.Location);
        var mapped = new InjectedTypeAnalysisContext(type.DeclaringAssembly, "System", type.Name,
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        mapped.PutExtraData("AsmResolverType", core.TopLevelTypes.Single(t => t.FullName == type.FullName));
        target.Type = new ByRefTypeAnalysisContext(mapped); next.Type = previous.Type = mapped;
        store.SetOperand(0, mapped); context.ReturnType = mapped;
        var ownerDefinition = new TypeDefinition("Independent", "ReferenceWriter", AType.Public | AType.Abstract | AType.Sealed,
            module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(ownerDefinition);
        var signature = typeof(T) == typeof(string) ? module.CorLibTypeFactory.String : module.CorLibTypeFactory.Object;
        var definition = new MethodDefinition("Write", AMethod.Public | AMethod.Static,
            MethodSignature.CreateStatic(signature, [new ByReferenceTypeSignature(signature), signature]));
        definition.ParameterDefinitions.Add(new(1, "target", 0)); definition.ParameterDefinitions.Add(new(2, "next", 0));
        ownerDefinition.Methods.Add(definition); IlGenerator.GenerateIl(context, definition);
        definition.CilMethodBody!.ComputeMaxStackOnBuild = true;
        Assert.That(definition.CilMethodBody.Instructions.Count(i => i.OpCode == CilOpCodes.Stind_Ref), Is.EqualTo(1));
        Assert.That(definition.CilMethodBody.Instructions.Count(i => i.OpCode == CilOpCodes.Volatile), Is.EqualTo(ordered ? 1 : 0));
        Assert.That(definition.CilMethodBody.Instructions.Any(i => i.OpCode == CilOpCodes.Starg), Is.False);
        foreach (var local in definition.CilMethodBody.LocalVariables)
            local.VariableType = module.DefaultImporter.ImportTypeSignature(local.VariableType);
        var assembly = new AssemblyDefinition("References" + Guid.NewGuid().ToString("N"), new Version(1, 0)); assembly.Modules.Add(module);
        using var stream = new MemoryStream(); module.Write(stream);
        var run = Assembly.Load(stream.ToArray()).GetType("Independent.ReferenceWriter")!.GetMethod("Write")!.CreateDelegate<Writer<T>>();
        for (var trial = 0; trial < 1000; trial++)
        {
            T Before() => (T)(object)new string((char)('a' + trial % 26), trial % 91 + 1);
            var replacement = (T)(object)new string('z', trial % 83 + 1);
            var expected = source == "null" ? default : source == "literal" ? (T)(object)"kept literal" : replacement;
            var old = Before(); var slot = old;
            Assert.That(run(ref slot, replacement), Is.SameAs(old)); Assert.That(slot, Is.SameAs(expected));
            var holder = new Holder<T>(Before()); old = holder.Value;
            Assert.That(run(ref holder.Value, replacement), Is.SameAs(old)); Assert.That(holder.Value, Is.SameAs(expected));
            T[] array = [Before(), Before(), Before()]; old = array[1]; var left = array[0]; var right = array[2];
            Assert.That(run(ref array[1], replacement), Is.SameAs(old)); Assert.That(array[1], Is.SameAs(expected));
            Assert.That(array[0], Is.SameAs(left)); Assert.That(array[2], Is.SameAs(right));
        }
    }

    [TestCase("width")] [TestCase("register")] [TestCase("unknown-width")] [TestCase("conflicting-width")]
    [TestCase("offset")] [TestCase("index")] [TestCase("scale")] [TestCase("pointer")]
    [TestCase("value-type")] [TestCase("generic")] [TestCase("nonzero")]
    [TestCase("integer-source")] [TestCase("untyped-source")] [TestCase("incompatible-reference")]
    [TestCase("signed")] [TestCase("floating")] [TestCase("class-handle")]
    public void UnprovedStoresRemainUnchanged(string shape)
    {
        var type = _app.SystemTypes.SystemStringType;
        TypeAnalysisContext referent = shape == "value-type" ? _app.SystemTypes.SystemInt64Type : shape == "class-handle"
            ? new RuntimeClassTypeAnalysisContext(type, type.DeclaringAssembly) : shape == "generic"
            ? new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR, 0, type) : type;
        var target = L("p", shape == "pointer" ? new PointerTypeAnalysisContext(referent) : new ByRefTypeAnalysisContext(referent));
        IOperand source = shape switch
        {
            "nonzero" => new Immediate(1), "integer-source" => L("value", _app.SystemTypes.SystemInt64Type),
            "untyped-source" => L("value"), "incompatible-reference" => L("value", _app.SystemTypes.SystemObjectType),
            _ => new Immediate(0),
        };
        var store = Store(target, source);
        if (shape is "offset" or "index" or "scale") store.SetOperand(0,
            new MemoryOperand(target, shape == "index" ? L("index") : null, shape == "offset" ? 8 : 0, shape == "scale" ? 8 : 0));
        if (shape == "width") store.NativeMemoryAccess = new(4, 64, false, false, false);
        if (shape == "register") store.NativeMemoryAccess = new(8, 32, false, false, false);
        if (shape == "signed") store.NativeMemoryAccess = new(8, 64, true, false, false);
        if (shape == "floating") store.NativeMemoryAccess = new(8, 64, false, true, false);
        if (shape == "unknown-width") store.NativeMemoryAccess = null;
        if (shape == "conflicting-width") store.MemoryAccessSize = 4;
        var operands = store.Operands.ToArray(); var access = store.NativeMemoryAccess;
        Assert.That(ReferenceMemoryRecovery.TryLift(store, 8), Is.False);
        Assert.That(store.OpCode, Is.EqualTo(OpCode.Move)); Assert.That(store.Operands.ToArray(), Is.EqualTo(operands));
        Assert.That(store.NativeMemoryAccess, Is.SameAs(access));
    }

    [TestCase(4)] [TestCase(8)]
    public void NativePointerWidthIsRequiredInsteadOfAssuming64Bits(int width)
    {
        var target = L("p", new ByRefTypeAnalysisContext(_app.SystemTypes.SystemObjectType));
        var store = Store(target, new Immediate(0)); store.MemoryAccessSize = width;
        store.NativeMemoryAccess = new(width, width * 8, false, false, false);
        Assert.That(ReferenceMemoryRecovery.TryLift(store, width), Is.True);
        Assert.That(store.Address, Is.EqualTo(0x1234)); Assert.That(store.MemoryAccessSize, Is.EqualTo(width));
    }
}
