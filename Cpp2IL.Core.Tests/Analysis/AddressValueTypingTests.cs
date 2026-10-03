using System;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using AField = AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes;
namespace Cpp2IL.Core.Tests.Analysis;
public class AddressValueTypingTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static LocalVariable L(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
    [TestCase("reference", false)] [TestCase("value", false)] [TestCase("field", false)] [TestCase("array", false)]
    [TestCase("reference", true)] [TestCase("value", true)] [TestCase("field", true)] [TestCase("array", true)]
    public void AddressExpressionTypesThePointerIndependentlyOfStorageLocation(string shape, bool pointeeGuess)
    {
        var type = shape == "value" ? _app.SystemTypes.SystemInt64Type : _app.SystemTypes.SystemStringType;
        IOperand target = L("storage", type);
        if (shape == "field")
        {
            var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Holder", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
            target = new FieldReference(owner.InjectFieldContext("Member", type, FieldAttributes.Public), L("owner", owner), 16);
        }
        if (shape == "array") target = new ArrayAccess(L("array", new SzArrayTypeAnalysisContext(type)), new Immediate(1));
        var pointer = L("address", pointeeGuess ? type : null); var move = new Instruction(0, OpCode.Move, pointer, new AddressOf(target));
        Assert.That(LocalVariables.PropagateMove(move, 8), Is.True);
        Assert.That(pointer.Type, Is.TypeOf<ByRefTypeAnalysisContext>());
        Assert.That(((ByRefTypeAnalysisContext)pointer.Type!).ElementType, Is.SameAs(type));
        Assert.That(LocalVariables.PropagateMove(move, 8), Is.False);
    }
    [Test]
    public void OutArgumentTypesItsStorageThroughPreservedNativePointerSpills()
    {
        var t = _app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Spill" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var parse = owner.InjectMethodContext("Parse", t.SystemBooleanType, MethodAttributes.Static | MethodAttributes.Public, t.SystemStringType, new ByRefTypeAnalysisContext(t.SystemBooleanType));
        var method = owner.InjectMethodContext("Run", t.SystemBooleanType, MethodAttributes.Static | MethodAttributes.Public, t.SystemStringType);
        var text = L(method.Parameters[0].ParameterName, t.SystemStringType); var cell = L("cell");
        var address = L("address"); var spill = L("spill"); var reload = L("reload"); var result = L("result");
        Instruction Transfer(int index, LocalVariable to, LocalVariable from) => new(index, OpCode.Move, to, from)
            { Address = 0x4000 + (ulong)index * 4, MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, false) };
        method.ControlFlowGraph = new ISILControlFlowGraph([
            new(0, OpCode.Move, cell, new Immediate(0)), new(1, OpCode.Move, address, new AddressOf(cell)),
            Transfer(2, spill, address), Transfer(3, reload, spill), new(4, OpCode.Call, parse, result, text, reload), new(5, OpCode.Return, result)]);
        method.ParameterLocals = [text]; method.Locals = [text, cell, address, spill, reload, result]; method.AnalysisWarnings = [];
        LocalVariables.ResolveTypesAndFields(method);
        Assert.That(cell.Type, Is.SameAs(t.SystemBooleanType), "out pointee typing must not depend on inlining its address expression");
        SsaSimplifier.Run(method); CopyCoalescer.Run(method); Simplifier.Simplify(method); LocalVariables.RemoveUnused(method);
        var harness = new AggregateExecutionHarness(_app);
        var parsed = new FieldDefinition("Parsed", AField.Static | AField.Public, new FieldSignature(harness.Signature(t.SystemBooleanType))); harness.Owner.Fields.Add(parsed);
        var binding = harness.Method(parse); binding.CilMethodBody = new CilMethodBody();
        var il = binding.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldarg_1);
        il.Add(CilOpCodes.Call, binding.DeclaringModule!.DefaultImporter.ImportMethod(typeof(bool).GetMethod("TryParse", [typeof(string), typeof(bool).MakeByRefType()])!));
        il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Ldind_U1); il.Add(CilOpCodes.Stsfld, parsed); il.Add(CilOpCodes.Ret);
        var generated = harness.Emit(method); var run = generated.GetMethod("Run")!;
        string?[] inputs = [null, "", "True", "false", " TrUe ", "0", "1", "no", "False\0", "false ", "trueish"];
        for (var trial = 0; trial < 3000; trial++)
        {
            var input = inputs[trial % inputs.Length]; var success = bool.TryParse(input, out var expected);
            Assert.That(run.Invoke(null, [input]), Is.EqualTo(success)); Assert.That(generated.GetField("Parsed")!.GetValue(null), Is.EqualTo(expected));
        }
    }
}
