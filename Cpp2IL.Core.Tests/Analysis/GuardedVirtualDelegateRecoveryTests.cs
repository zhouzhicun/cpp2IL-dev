using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils.AsmResolver;
using AType = AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes;
using AMethod = AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes;

namespace Cpp2IL.Core.Tests.Analysis;

public delegate int IndependentReadDelegate();
public static class DirectConstructionCallback
{
    public static int Read() => 73;
}

public class GuardedVirtualDelegateRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    [TestCase(false)] [TestCase(true)]
    public void TargetNullGuardAndVirtualOverrideSurviveConstruction(bool inverseGuard)
    {
        var h = new Harness(_app, inverseGuard);
        var guard = h.Body.Single(i => i.OpCode == OpCode.ConditionalJump);
        var failure = h.Body.Single(i => i.OpCode == OpCode.Throw);
        Assert.That(ObjectConstructionRecovery.Run(h.Method), Is.True);
        Assert.That(h.Allocation.OpCode, Is.EqualTo(OpCode.Nop));
        Assert.That(h.Call.OpCode, Is.EqualTo(OpCode.ConstructObject));
        Assert.That(guard.OpCode, Is.EqualTo(OpCode.ConditionalJump));
        Assert.That(failure.OpCode, Is.EqualTo(OpCode.Throw));
        var (run, cil) = h.Emit();
        Assert.That(cil.Count(i => i.OpCode == CilOpCodes.Newobj && i.Operand is IMethodDescriptor m
            && m.DeclaringType?.FullName == typeof(IndependentReadDelegate).FullName), Is.EqualTo(1));
        Assert.That(cil.Count(i => i.OpCode == CilOpCodes.Ldvirtftn), Is.EqualTo(1));
        foreach (var target in new ReceiverVirtualBase[] { new(), new ReceiverVirtualDerived(), new ReceiverVirtualSibling() })
        {
            var result = (IndependentReadDelegate)run.Invoke(null, [target, new object()])!;
            Assert.That(result.Target, Is.SameAs(target));
            Assert.That(result(), Is.EqualTo(target.Read()));
        }
        Assert.That(() => run.Invoke(null, [null, new object()]), Throws.TypeOf<TargetInvocationException>()
            .With.InnerException.TypeOf<NullReferenceException>());
    }

    [TestCase("different-target")] [TestCase("unknown-origin")] [TestCase("direct-pointer")]
    [TestCase("unrelated-guard")] [TestCase("observable-effect")] [TestCase("escape")]
    [TestCase("early-return")] [TestCase("target-write")]
    public void MissingProofRetainsAllocationAndDiagnostic(string shape)
    {
        var h = new Harness(_app);
        var pointer = (RuntimeMethodInfoAnalysisContext)h.Call.Operands[3];
        if (shape is "different-target" or "unknown-origin" or "direct-pointer")
            h.Call.SetOperand(3, new RuntimeMethodInfoAnalysisContext(pointer.RepresentedMethod, _app.Assemblies.First())
            {
                RequiresVirtualDispatch = shape != "direct-pointer",
                VirtualDispatchReceiver = shape == "unknown-origin" ? null : shape == "different-target" ? h.Other : h.Target
            });
        if (shape == "unrelated-guard") h.Body.Single(i => i.OpCode == OpCode.CheckEqual).SetOperand(1, h.Other);
        if (shape == "observable-effect") h.Body.Insert(1, new(-1, OpCode.CallVoid, new Immediate(0x8000)));
        if (shape == "escape") h.Body.Insert(1, new(-1, OpCode.Move, new MemoryOperand(h.Other), h.Allocation.Operands[0]));
        if (shape == "early-return")
        {
            var failure = h.Body.Single(i => i.OpCode == OpCode.Throw);
            failure.OpCode = OpCode.Return; failure.SetOperands(new Immediate(0));
        }
        if (shape == "target-write") h.Body.Insert(1, new(-1, OpCode.Move, h.Target, new Immediate(0)));
        h.Refresh();
        var before = string.Join("\n", h.Method.ControlFlowGraph!.Instructions);
        Assert.That(ObjectConstructionRecovery.Run(h.Method), Is.False);
        Assert.That(string.Join("\n", h.Method.ControlFlowGraph.Instructions), Is.EqualTo(before));
    }

    [Test]
    public void DirectFunctionPointerDoesNotBecomeVirtualMerelyBecauseMethodIsVirtual()
    {
        var h = new Harness(_app);
        var pointer = (RuntimeMethodInfoAnalysisContext)h.Call.Operands[3];
        h.Call.SetOperand(3, new RuntimeMethodInfoAnalysisContext(pointer.RepresentedMethod, _app.Assemblies.First()));
        h.Body.RemoveAll(i => i.OpCode is OpCode.CheckEqual or OpCode.ConditionalJump or OpCode.Throw);
        h.Refresh();
        Assert.That(ObjectConstructionRecovery.Run(h.Method), Is.True);
        var (run, cil) = h.Emit();
        Assert.That(cil.Any(i => i.OpCode == CilOpCodes.Ldvirtftn), Is.False);
        var result = (IndependentReadDelegate)run.Invoke(null, [new ReceiverVirtualDerived(), new object()])!;
        Assert.That(result(), Is.EqualTo(11));
    }

    [TestCase(false, false)] [TestCase(true, false)]
    [TestCase(false, true)] [TestCase(true, true)]
    public void FixedMethodMetadataSurvivesAllocationNullGuard(bool inverseGuard, bool staticCallback)
    {
        var h = new Harness(_app, inverseGuard, staticCallback);
        var oldPointer = (RuntimeMethodInfoAnalysisContext)h.Call.Operands[3];
        h.Call.SetOperand(3, new RuntimeMethodInfoAnalysisContext(oldPointer.RepresentedMethod, _app.Assemblies.First()));
        if (staticCallback) h.Call.SetOperand(2, new Immediate(0));
        // This guard checks the newly allocated delegate, not the delegate's target.
        h.Body.Single(i => i.OpCode is OpCode.CheckEqual or OpCode.CheckNotEqual).SetOperand(1, h.Allocation.Operands[0]);
        h.Allocation.Address = 0x4100; h.Call.Address = 0x4120;
        h.Refresh();
        Assert.That(ObjectConstructionRecovery.Run(h.Method), Is.True);
        Assert.That(h.Allocation.OpCode, Is.EqualTo(OpCode.ConstructObject));
        Assert.That(h.Allocation.Address, Is.EqualTo(0x4100));
        Assert.That(h.Call.OpCode, Is.EqualTo(OpCode.Nop));
        Assert.That(h.Call.Address, Is.EqualTo(0x4120));
        var (run, cil) = h.Emit();
        Assert.That(cil.Count(i => i.OpCode == CilOpCodes.Ldftn), Is.EqualTo(1));
        Assert.That(cil.Any(i => i.OpCode == CilOpCodes.Ldvirtftn), Is.False);
        foreach (var target in new ReceiverVirtualBase[] { new(), new ReceiverVirtualDerived(), new ReceiverVirtualSibling() })
        {
            var result = (IndependentReadDelegate)run.Invoke(null, [target, new object()])!;
            Assert.That(result.Target, staticCallback ? Is.Null : Is.SameAs(target));
            // An explicit base method pointer must stay direct even for a derived target.
            Assert.That(result(), Is.EqualTo(staticCallback ? 73 : 11));
        }
    }

    [TestCase("observable-failure")] [TestCase("receiver-escape")]
    [TestCase("unknown-pointer")] [TestCase("virtual-target")]
    public void FixedPointerDoesNotBypassMissingConstructionProof(string shape)
    {
        var h = new Harness(_app);
        var oldPointer = (RuntimeMethodInfoAnalysisContext)h.Call.Operands[3];
        h.Call.SetOperand(3, shape == "unknown-pointer"
            ? new LocalVariable("unknownPointer", new Register(null, "UNKNOWN_POINTER"), _app.SystemTypes.SystemIntPtrType)
            : new RuntimeMethodInfoAnalysisContext(oldPointer.RepresentedMethod, _app.Assemblies.First())
            { RequiresVirtualDispatch = shape == "virtual-target", VirtualDispatchReceiver = h.Target });
        h.Body.Single(i => i.OpCode == OpCode.CheckEqual).SetOperand(1, h.Allocation.Operands[0]);
        if (shape == "observable-failure")
        {
            var failure = h.Body.Single(i => i.OpCode == OpCode.Throw);
            var effect = new Instruction(-1, OpCode.CallVoid, new Immediate(0x8000));
            h.Body.Insert(h.Body.IndexOf(failure), effect);
            h.Body.Single(i => i.OpCode == OpCode.ConditionalJump).SetOperand(0, effect);
        }
        if (shape == "receiver-escape") h.Body.Insert(1, new(-1, OpCode.Move, new MemoryOperand(h.Other), h.Allocation.Operands[0]));
        h.Refresh();
        var before = string.Join("\n", h.Method.ControlFlowGraph!.Instructions);
        Assert.That(ObjectConstructionRecovery.Run(h.Method), Is.False);
        Assert.That(string.Join("\n", h.Method.ControlFlowGraph.Instructions), Is.EqualTo(before));
    }

    [TestCase(false, false)] [TestCase(false, true)]
    [TestCase(true, false)] [TestCase(true, true)]
    public void AllocationAndTargetGuardsKeepVirtualDispatchAndNullException(bool priorTargetGuard, bool invertAllocationTest)
    {
        var h = new Harness(_app);
        PrepareBothGuards(h, priorTargetGuard, invertAllocationTest);
        Assert.That(ObjectConstructionRecovery.Run(h.Method), Is.True);
        Assert.That(h.Allocation.OpCode, Is.EqualTo(OpCode.Nop));
        Assert.That(h.Call.OpCode, Is.EqualTo(OpCode.ConstructObject));
        Assert.That(h.Body.Single(i => i.Address == 0x6200).OpCode, Is.EqualTo(OpCode.Move));
        var (run, cil) = h.Emit();
        Assert.That(cil.Count(i => i.OpCode == CilOpCodes.Ldvirtftn), Is.EqualTo(1));
        foreach (var target in new ReceiverVirtualBase[] { new(), new ReceiverVirtualDerived(), new ReceiverVirtualSibling() })
        {
            var result = (IndependentReadDelegate)run.Invoke(null, [target, new object()])!;
            Assert.That(result.Target, Is.SameAs(target));
            Assert.That(result(), Is.EqualTo(target.Read()));
        }
        Assert.That(() => run.Invoke(null, [null, new object()]), Throws.TypeOf<TargetInvocationException>()
            .With.InnerException.TypeOf<NullReferenceException>());
    }

    [TestCase("target-redefined")] [TestCase("target-exposed")]
    [TestCase("bypass-guard")] [TestCase("allocation-failure-effect")]
    public void CombinedGuardsRequireStableTargetAndUnobservableAllocationFailure(string shape)
    {
        var h = new Harness(_app);
        PrepareBothGuards(h, true, false);
        if (shape == "target-redefined") h.Body.Insert(h.Body.IndexOf(h.Allocation), new(-1, OpCode.Move, h.Target, h.Other));
        if (shape == "target-exposed") h.Body.Insert(h.Body.IndexOf(h.Allocation), new(-1, OpCode.CallVoid, new Immediate(0xCA), new AddressOf(h.Target)));
        if (shape == "allocation-failure-effect")
        {
            var failure = h.Body.Last(i => i.OpCode == OpCode.Throw);
            var effect = new Instruction(-1, OpCode.CallVoid, new Immediate(0xCA));
            h.Body.Insert(h.Body.IndexOf(failure), effect);
            h.Body.Last(i => i.OpCode == OpCode.ConditionalJump).SetOperand(0, effect);
        }
        h.Refresh();
        if (shape == "bypass-guard")
        {
            var cfg = h.Method.ControlFlowGraph!;
            var allocationBlock = cfg.FindBlockByInstruction(h.Allocation)!;
            cfg.EntryBlock.Successors.Add(allocationBlock); allocationBlock.Predecessors.Add(cfg.EntryBlock);
        }
        var before = string.Join("\n", h.Method.ControlFlowGraph!.Instructions);
        Assert.That(ObjectConstructionRecovery.Run(h.Method), Is.False);
        Assert.That(string.Join("\n", h.Method.ControlFlowGraph.Instructions), Is.EqualTo(before));
    }

    private static void PrepareBothGuards(Harness h, bool priorTargetGuard, bool invertAllocationTest)
    {
        var targetTest = h.Body.Single(i => i.OpCode == OpCode.CheckEqual);
        var failure = h.Body.Single(i => i.OpCode == OpCode.Throw);
        var boolean = ((LocalVariable)targetTest.Operands[0]).Type;
        var allocated = new LocalVariable("allocationNull", new Register(null, "ALLOCATION_NULL"), boolean);
        var allocationTest = new Instruction(-1, invertAllocationTest ? OpCode.CheckNotEqual : OpCode.CheckEqual,
            allocated, h.Allocation.Operands[0], new Immediate(0)) { Address = 0x6200 };
        h.Body.Clear();
        void TargetGuard()
        {
            h.Body.Add(targetTest);
            h.Body.Add(new(-1, OpCode.ConditionalJump, failure, targetTest.Operands[0]));
        }
        if (priorTargetGuard) TargetGuard();
        h.Body.Add(h.Allocation); h.Body.Add(allocationTest);
        if (invertAllocationTest) h.Body.Add(new(-1, OpCode.Not, allocated, allocated));
        h.Body.Add(new(-1, OpCode.ConditionalJump, failure, allocated));
        if (!priorTargetGuard) TargetGuard();
        h.Body.Add(h.Call); h.Body.Add(new(-1, OpCode.Return, h.Allocation.Operands[0])); h.Body.Add(failure);
        h.Refresh();
    }

    private sealed class Harness
    {
        private readonly ApplicationAnalysisContext _app;
        private readonly Dictionary<Type, TypeAnalysisContext> _types = [];
        private readonly Dictionary<string, ModuleDefinition> _modules = [];
        private readonly ModuleDefinition _module = new("delegate.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        internal readonly MethodAnalysisContext Method;
        private readonly MethodAnalysisContext _ctor;
        internal readonly LocalVariable Target, Other;
        internal readonly Instruction Allocation, Call;
        internal readonly List<Instruction> Body;
        internal Harness(ApplicationAnalysisContext app, bool inverse = false, bool staticCallback = false)
        {
            _app = app;
            var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "Factory", Map(typeof(object)), TypeAttributes.Public);
            Method = owner.InjectMethodContext("Make", Map(typeof(IndependentReadDelegate)), MethodAttributes.Public | MethodAttributes.Static,
                Map(typeof(ReceiverVirtualBase)), Map(typeof(object)));
            Target = new("target", new Register(null, "TARGET"), Map(typeof(ReceiverVirtualBase)));
            Other = new("other", new Register(null, "OTHER"), Map(typeof(object)));
            var result = new LocalVariable("result", new Register(null, "RESULT"), Map(typeof(IndependentReadDelegate)));
            var condition = new LocalVariable("condition", new Register(null, "CONDITION"), Map(typeof(bool)));
            _ctor = new InjectedMethodAnalysisContext(Map(typeof(IndependentReadDelegate)), ".ctor", app.SystemTypes.SystemVoidType,
                MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName, [Map(typeof(object)), Map(typeof(IntPtr))]);
            _ctor.PutExtraData("AsmResolverMethod", Definition(typeof(IndependentReadDelegate)).Methods.Single(m => m.Name == ".ctor"));
            var callbackType = staticCallback ? typeof(DirectConstructionCallback) : typeof(ReceiverVirtualBase);
            var target = new InjectedMethodAnalysisContext(Map(callbackType), "Read", Map(typeof(int)),
                MethodAttributes.Public | (staticCallback ? MethodAttributes.Static : MethodAttributes.Virtual | MethodAttributes.NewSlot), []);
            target.PutExtraData("AsmResolverMethod", Definition(callbackType).Methods.Single(m => m.Name == "Read"));
            var pointer = new RuntimeMethodInfoAnalysisContext(target, app.Assemblies.First())
                { RequiresVirtualDispatch = true, VirtualDispatchReceiver = Target };
            Allocation = new(-1, OpCode.Newobj, result, Map(typeof(IndependentReadDelegate)));
            Call = new(-1, OpCode.CallVoid, _ctor, result, Target, pointer);
            var failure = new Instruction(-1, OpCode.Throw, Map(typeof(NullReferenceException)));
            var guard = new Instruction(-1, OpCode.ConditionalJump, inverse ? Call : failure, condition);
            Body = [Allocation, new(-1, inverse ? OpCode.CheckNotEqual : OpCode.CheckEqual, condition, Target, new Immediate(0)), guard];
            if (inverse) Body.Add(failure);
            Body.Add(Call); Body.Add(new(-1, OpCode.Return, result));
            if (!inverse) Body.Add(failure);
            Refresh();
        }
        private TypeDefinition Definition(Type type)
        {
            if (!_modules.TryGetValue(type.Assembly.Location, out var module))
                _modules[type.Assembly.Location] = module = ModuleDefinition.FromFile(type.Assembly.Location);
            return module.GetAllTypes().Single(t => t.FullName == type.FullName);
        }
        private TypeAnalysisContext Map(Type type)
        {
            if (_types.TryGetValue(type, out var found)) return found;
            var context = new InjectedTypeAnalysisContext(_app.Assemblies.First(), type.Namespace!, type.Name,
                type.BaseType == null ? null : Map(type.BaseType), type.Attributes);
            _types[type] = context; context.PutExtraData("AsmResolverType", Definition(type)); return context;
        }
        internal void Refresh()
        {
            // Building the CFG rewrites instruction branch targets to Block operands.
            // Rebuilding a changed fixture must not retain blocks from its old graph.
            foreach (var i in Body)
                if (i.OpCode is OpCode.Jump or OpCode.ConditionalJump
                    && i.Operands[0] is Cpp2IL.Core.Graphs.Block oldTarget
                    && oldTarget.Instructions.FirstOrDefault() is { } target)
                    i.SetOperand(0, target);
            for (var i = 0; i < Body.Count; i++) Body[i].Index = i;
            Method.ControlFlowGraph = new(Body); Method.ParameterLocals = [Target, Other];
            Method.Locals = Body.SelectMany(i => i.Operands).OfType<LocalVariable>().Concat([Target, Other]).Distinct().ToList();
            Method.AnalysisWarnings = [];
        }
        internal (MethodInfo, AsmResolver.DotNet.Code.Cil.CilInstructionCollection) Emit()
        {
            _ctor.ReturnType = Map(typeof(void));
            var container = new TypeDefinition("Generated", "Factory", AType.Public | AType.Abstract | AType.Sealed, _module.CorLibTypeFactory.Object.Type);
            _module.TopLevelTypes.Add(container);
            var method = new MethodDefinition("Make", AMethod.Public | AMethod.Static, MethodSignature.CreateStatic(Method.ReturnType.ToTypeSignature(),
                Method.Parameters.Select(p => p.ParameterType.ToTypeSignature()).ToArray()));
            container.Methods.Add(method);
            method.ParameterDefinitions.Add(new(1, Target.Name, 0));
            method.ParameterDefinitions.Add(new(2, Other.Name, 0));
            IlGenerator.GenerateIl(Method, method); Assert.That(Method.AnalysisWarnings, Is.Empty);
            method.CilMethodBody!.ComputeMaxStackOnBuild = true;
            foreach (var local in method.CilMethodBody.LocalVariables) local.VariableType = _module.DefaultImporter.ImportTypeSignature(local.VariableType);
            foreach (var instruction in method.CilMethodBody.Instructions)
            {
                if (instruction.Operand is IMethodDescriptor called) instruction.Operand = _module.DefaultImporter.ImportMethod(called);
                else if (instruction.Operand is ITypeDefOrRef type) instruction.Operand = _module.DefaultImporter.ImportType(type);
            }
            method.Signature = _module.DefaultImporter.ImportMethodSignature(method.Signature!);
            var assembly = new AssemblyDefinition("Delegate" + Guid.NewGuid().ToString("N"), new Version(1, 0)); assembly.Modules.Add(_module);
            using var stream = new MemoryStream(); _module.Write(stream);
            return (Assembly.Load(stream.ToArray()).GetType("Generated.Factory")!.GetMethod("Make")!, method.CilMethodBody.Instructions);
        }
    }
}
