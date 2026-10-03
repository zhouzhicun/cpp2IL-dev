using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Tests.Analysis;

public class RawCallRewriteLayoutTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static Register R(string name) => new(null, name);

    [Test]
    public void ReflectionRewriteConsumesTheNativeLayout([Values(1, 2, 3)] int count, [Values(false, true)] bool noResult)
    {
        var types = Enumerable.Repeat(_app.SystemTypes.SystemStringType, count).ToArray();
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "System", "Type", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var resultType = noResult ? _app.SystemTypes.SystemVoidType : _app.SystemTypes.SystemObjectType;
        var target = owner.InjectMethodContext("GetType", resultType, MethodAttributes.Static, types);
        var caller = owner.InjectMethodContext("Run", _app.SystemTypes.SystemObjectType, MethodAttributes.Static, types);
        var inputs = caller.Parameters.Select((p, i) => new LocalVariable(p.ParameterName, R("INPUT" + i), p.ParameterType)).ToList();
        var result = new LocalVariable("result", R("RESULT"), resultType);
        var arguments = new List<IOperand> { new Immediate(1234) };
        arguments.AddRange(inputs);
        arguments.Add(new RuntimeMethodInfoAnalysisContext(target, owner.DeclaringAssembly));
        arguments.Add(new RuntimeMethodInfoAnalysisContext(caller, owner.DeclaringAssembly));
        while (arguments.Count < 16) arguments.Add(new Immediate(0));
        var operands = new List<IOperand> { new Immediate(5678) };
        if (!noResult) operands.Add(result);
        operands.AddRange(arguments);
        var call = new Instruction(0, noResult ? OpCode.CallVoid : OpCode.Call, operands) { CallArgumentLayout = CallArgumentLayout.NativeRegisters };
        caller.ControlFlowGraph = new([call, new(1, OpCode.Return, noResult ? inputs[0] : result)]);
        caller.ParameterLocals = inputs; caller.Locals = noResult ? [.. inputs] : [.. inputs, result]; caller.AnalysisWarnings = [];
        ReflectionHelperRecovery.Run(caller);
        Assert.That(call.CallArgumentLayout, Is.EqualTo(CallArgumentLayout.Signature));
        Assert.That(call.Operands.Skip(noResult ? 1 : 2), Is.EqualTo(inputs));
        var harness = new AggregateExecutionHarness(_app); var binding = harness.Method(target);
        binding.CilMethodBody = new CilMethodBody(); var il = binding.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldc_I4, count); il.Add(CilOpCodes.Newarr, binding.DeclaringModule!.CorLibTypeFactory.Object.Type);
        for (var i = 0; i < count; i++)
        { il.Add(CilOpCodes.Dup); il.Add(CilOpCodes.Ldc_I4, i); il.Add(CilOpCodes.Ldarg, binding.Parameters[i]); il.Add(CilOpCodes.Stelem_Ref); }
        il.Add(CilOpCodes.Call, binding.DeclaringModule.DefaultImporter.ImportMethod(typeof(StackCallObserver).GetMethod("Record")!));
        if (noResult) il.Add(CilOpCodes.Pop);
        il.Add(CilOpCodes.Ret);
        var run = harness.Emit(caller).GetMethod("Run")!;
        for (var trial = 0; trial < 3000; trial++)
        {
            object?[] values = Enumerable.Range(0, count).Select(i => trial % 7 == i ? null : (object)new string([(char)(trial + i), 'x'])).ToArray();
            StackCallObserver.Calls = 0; StackCallObserver.Result = new object();
            StackCallObserver.Failure = trial % 11 == 0 ? new InvalidOperationException("binding") : null;
            object? returned = null;
            try { returned = run.Invoke(null, values); Assert.That(StackCallObserver.Failure, Is.Null); }
            catch (TargetInvocationException e) { Assert.That(e.InnerException, Is.SameAs(StackCallObserver.Failure)); }
            Assert.That(StackCallObserver.Calls, Is.EqualTo(1));
            for (var i = 0; i < count; i++) Assert.That(StackCallObserver.Values[i], Is.SameAs(values[i]));
            if (StackCallObserver.Failure == null) Assert.That(returned, Is.SameAs(noResult ? values[0] : StackCallObserver.Result));
        }
    }

    [Test]
    public void OversizedMetadataExtentDoesNotRequireNestedAlignmentForAnIndirectArgument()
    {
        // Use independent metadata types with a known extent but unavailable recursive alignment.
        var types = _app.Assemblies.SelectMany(a => a.Types).Where(t => t.IsValueType
            && TypeSizes.UnboxedSize(t, 8) > 16 && Arm64HfaLayout.Get(t) == null && TypeSizes.SizeAndAlignment(t, 8) == null).Take(8).ToArray();
        Assert.That(types, Is.Not.Empty);
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "IndirectComposite", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        foreach (var type in types)
        {
            var target = owner.InjectMethodContext("Consume" + owner.Methods.Count, _app.SystemTypes.SystemVoidType, MethodAttributes.Static, type, _app.SystemTypes.SystemSingleType);
            var registers = Enumerable.Range(0, 8).Select(i => (IOperand)R("X" + i)).Concat(Enumerable.Range(0, 8).Select(i => (IOperand)R("V" + i))).ToArray();
            var pointer = new AddressOf(new LocalVariable("copy", R("stack_-80"), type)); registers[0] = pointer;
            var call = new Instruction(0, OpCode.CallVoid, new List<IOperand> { target }.Concat(registers).ToList()) { CallArgumentLayout = CallArgumentLayout.NativeRegisters };
            new Arm64CallingConventionResolver().RemapRawArguments(call, target);
            Assert.That(call.CallArgumentLayout, Is.EqualTo(CallArgumentLayout.Signature), type.FullName);
            Assert.That(call.Operands, Is.EqualTo(new IOperand[] { target, pointer, registers[8], registers[1] }));
        }
    }
}
