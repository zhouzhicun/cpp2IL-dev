using System;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using OpCode = Cpp2IL.Core.ISIL.OpCode;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeAddressArgumentEmissionTests
{
    private ApplicationAnalysisContext app = null!;
    [OneTimeSetUp] public void Load() => app = TestGameLoader.LoadSimple2019Game();

    [MethodImpl(MethodImplOptions.NoInlining)]
    public static int CompactReadAndWrite(IntPtr address, int replacement)
    {
        // A real moving collection occurs inside the callee, after conversion to an unmanaged pointer.
        GC.Collect(2, GCCollectionMode.Forced, true, true);
        var result = Marshal.ReadInt32(address);
        Marshal.WriteInt32(address, replacement);
        return result;
    }

    [TestCase("field", false)] [TestCase("field", true)]
    [TestCase("static", false)] [TestCase("static", true)]
    [TestCase("array", false)] [TestCase("array", true)]
    [TestCase("local", false)] [TestCase("local", true)]
    [TestCase("byref", false)] [TestCase("byref", true)]
    public void NativePointerArgumentsPreserveStorageAcrossCompactingCollection(string storage, bool unsigned)
    {
        var t = app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "Storage" + Guid.NewGuid().ToString("N"),
            t.SystemObjectType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        var field = owner.InjectFieldContext("Value", t.SystemInt32Type, FieldAttributes.Public | (storage == "static" ? FieldAttributes.Static : 0));
        var argumentType = storage switch
        {
            "array" => (TypeAnalysisContext)new SzArrayTypeAnalysisContext(t.SystemInt32Type),
            "local" => t.SystemInt32Type,
            "byref" => new ByRefTypeAnalysisContext(t.SystemInt32Type),
            _ => owner
        };
        var method = owner.InjectMethodContext("Run", t.SystemInt32Type, MethodAttributes.Public | MethodAttributes.Static, argumentType);
        var input = new LocalVariable(method.Parameters[0].ParameterName, new(null, "ARG"), argumentType) { ParameterIndex = 0 };
        var result = new LocalVariable("result", new(null, "RESULT"), t.SystemInt32Type);
        var native = unsigned ? t.SystemUIntPtrType : t.SystemIntPtrType;
        var callee = owner.InjectMethodContext("Consume", t.SystemInt32Type, MethodAttributes.Public | MethodAttributes.Static, native, t.SystemInt32Type);
        IOperand address = storage switch
        {
            "array" => new AddressOf(new ArrayAccess(input, new Immediate(1))),
            "local" => new AddressOf(input),
            "byref" => input,
            _ => new AddressOf(new FieldReference(field, input, 0))
        };
        method.ControlFlowGraph = new([new(0, OpCode.Call, callee, result, address, new Immediate(2468)) { CallArgumentLayout = CallArgumentLayout.Signature },
            new(1, OpCode.Return, result)]);
        method.ParameterLocals = [input]; method.Locals = [input, result]; method.AnalysisWarnings = [];
        var harness = new AggregateExecutionHarness(app);
        var target = harness.Method(callee); target.CilMethodBody = new();
        var il = target.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Conv_I); il.Add(CilOpCodes.Ldarg_1);
        il.Add(CilOpCodes.Call, target.DeclaringModule!.DefaultImporter.ImportMethod(typeof(NativeAddressArgumentEmissionTests).GetMethod(nameof(CompactReadAndWrite))!));
        il.Add(CilOpCodes.Ret);
        var loaded = harness.Emit(method); var run = loaded.GetMethod("Run")!;
        var emitted = method.GetExtraData<AsmResolver.DotNet.MethodDefinition>("AsmResolverMethod")!.CilMethodBody!;
        // Check before executing: the old invalid IL would pass the field's integer contents as an address.
        Assert.That(emitted.LocalVariables.Count(l => l.VariableType is PinnedTypeSignature), Is.EqualTo(1));
        var pin = emitted.LocalVariables.Single(l => l.VariableType is PinnedTypeSignature);
        Assert.That(emitted.Instructions.Count(i => i.OpCode == CilOpCodes.Stloc && ReferenceEquals(i.Operand, pin)), Is.EqualTo(2));
        object value;
        var runtimeType = run.GetParameters()[0].ParameterType;
        if (storage == "array") value = new[] { 111, 1234, 333 };
        else if (storage is "local" or "byref") value = 1234;
        else
        {
            value = Activator.CreateInstance(runtimeType)!;
            runtimeType.GetField("Value")!.SetValue(storage == "static" ? null : value, 1234);
        }
        object[] arguments = [value];
        Assert.That(run.Invoke(null, arguments), Is.EqualTo(1234));
        if (storage == "array") Assert.That((int[])value, Is.EqualTo(new[] { 111, 2468, 333 }));
        else if (storage == "byref") Assert.That(arguments[0], Is.EqualTo(2468));
        else if (storage == "local") Assert.That(value, Is.EqualTo(1234));
        else Assert.That(runtimeType.GetField("Value")!.GetValue(storage == "static" ? null : value), Is.EqualTo(2468));
    }
}
