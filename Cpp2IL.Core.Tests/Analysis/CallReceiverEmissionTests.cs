using System;
using System.Collections;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils.AsmResolver;
using AType = AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes;
using AMethod = AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes;
namespace Cpp2IL.Core.Tests.Analysis;

public interface IReceiverCounter { int Increment(); }
public struct ReceiverCounter : IReceiverCounter { public int Value; public int Increment() => ++Value; }
public class ReceiverBase { public int Value; public int Read() => Value; }
public class ReceiverDerived : ReceiverBase { }
public class ReceiverVirtualBase { public virtual int Read() => 11; }
public class ReceiverVirtualDerived : ReceiverVirtualBase { public override int Read() => 27; }
public class ReceiverVirtualSibling : ReceiverVirtualBase { public override int Read() => -39; }
public struct ReceiverStringCounter { public int Value; public override string ToString() => (++Value).ToString(); }

public class CallReceiverEmissionTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    [TestCase(false)] [TestCase(true)]
    public void NativeDispatchEvidenceDistinguishesVirtualFromDirectBaseCalls(bool dispatch)
    {
        var (run, body) = new Harness(_app).Emit(typeof(ReceiverVirtualBase), typeof(ReceiverVirtualBase).GetMethod("Read")!, virtualDispatch: dispatch);
        Assert.That(body.Instructions.Any(i => i.OpCode == CilOpCodes.Callvirt), Is.EqualTo(dispatch));
        Assert.That(run.Invoke(null, [new ReceiverVirtualDerived()]), Is.EqualTo(dispatch ? 27 : 11));
    }
    [Test] public void AbstractReflectionAccessorDispatchesToRuntimeMethodInfo()
    {
        var (run, body) = new Harness(_app).Emit(typeof(MethodBase), typeof(MemberInfo).GetProperty("Name")!.GetMethod!, virtualDispatch: true);
        Assert.That(body.Instructions.Any(i => i.OpCode == CilOpCodes.Callvirt), Is.True);
        var target = typeof(ReceiverVirtualDerived).GetMethod("Read")!;
        Assert.That(run.Invoke(null, [target]), Is.EqualTo("Read"));
    }
    [Test] public void BaseSlotContractDispatchesBothSiblingOverridesWithoutDowncasts()
    {
        var (run, body) = new Harness(_app).Emit(typeof(ReceiverVirtualBase), typeof(ReceiverVirtualBase).GetMethod("Read")!, virtualDispatch: true);
        Assert.That(body.Instructions.Any(i => i.OpCode == CilOpCodes.Castclass), Is.False);
        Assert.That(run.Invoke(null, [new ReceiverVirtualDerived()]), Is.EqualTo(27));
        Assert.That(run.Invoke(null, [new ReceiverVirtualSibling()]), Is.EqualTo(-39));
        Assert.That(run.Invoke(null, [new ReceiverVirtualBase()]), Is.EqualTo(11));
        Assert.That(() => run.Invoke(null, [null]), Throws.TypeOf<TargetInvocationException>().With.InnerException.TypeOf<NullReferenceException>());
    }
    [TestCase(false, false)] [TestCase(true, false)] [TestCase(false, true)] [TestCase(true, true)]
    public void GenericNativeVirtualCallPreservesOverridesAndAddressSemantics(bool fieldReceiver, bool structure)
    {
        var (openType, body) = new Harness(_app).EmitGenericVirtual(fieldReceiver);
        Assert.That(body.Instructions.Any(i => i.OpCode == CilOpCodes.Constrained), Is.True);
        Assert.That(body.Instructions.Any(i => i.OpCode == CilOpCodes.Callvirt), Is.True);
        var type = openType.MakeGenericType(structure ? typeof(ReceiverStringCounter) : typeof(string));
        var instance = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(type);
        type.GetField("Value")!.SetValue(instance, structure ? new ReceiverStringCounter { Value = 41 } : "real override");
        Assert.That(type.GetMethod("Run")!.Invoke(instance, null), Is.EqualTo(structure ? "42" : "real override"));
        if (structure) Assert.That(((ReceiverStringCounter)type.GetField("Value")!.GetValue(instance)!).Value, Is.EqualTo(fieldReceiver ? 42 : 41));
    }
    [TestCase(typeof(int))] [TestCase(typeof(byte))] [TestCase(typeof(string))]
    public void ArrayCopyToUsesActualSource(Type element)
    {
        var (run, body) = new Harness(_app).Emit(element.MakeArrayType(), typeof(Array).GetMethod("CopyTo", [typeof(Array), typeof(int)])!);
        Assert.That(body.Instructions.Any(i => i.OpCode == CilOpCodes.Ldnull), Is.False);
        for (var i = 0; i < 3000; i++)
        {
            var source = Array.CreateInstance(element, i % 17); var destination = Array.CreateInstance(element, 21); var offset = i % 5;
            for (var j = 0; j < source.Length; j++) source.SetValue(element == typeof(string) ? "item" + (i + j) : Convert.ChangeType((i * 17 + j) % 251, element), j);
            run.Invoke(null, [source, destination, offset]);
            for (var j = 0; j < source.Length; j++) Assert.That(destination.GetValue(j + offset), Is.EqualTo(source.GetValue(j)));
        }
        Assert.That(() => run.Invoke(null, [null, Array.CreateInstance(element, 4), 0]), Throws.TypeOf<TargetInvocationException>().With.InnerException.TypeOf<NullReferenceException>());
    }
    [TestCase(typeof(int[]))] [TestCase(typeof(int[,]))] [TestCase(typeof(string[]))]
    public void ArraysUseArrayAndObjectInstanceMembers(Type arrayType)
    {
        var length = new Harness(_app).Emit(arrayType, typeof(Array).GetProperty("Length")!.GetMethod!).Run;
        var getType = new Harness(_app).Emit(arrayType, typeof(object).GetMethod("GetType")!).Run;
        for (var i = 0; i < 50; i++)
        {
            var array = Array.CreateInstance(arrayType.GetElementType()!, Enumerable.Range(0, arrayType.GetArrayRank()).Select(n => (i + n) % 11).ToArray());
            Assert.That(length.Invoke(null, [array]), Is.EqualTo(array.Length));
            Assert.That(getType.Invoke(null, [array]), Is.EqualTo(array.GetType()));
        }
    }
    [TestCase(typeof(int[]))] [TestCase(typeof(int[,]))] [TestCase(typeof(string[]))]
    public void ArrayInterfaceCallsDispatchOnOriginalInstance(Type arrayType)
    {
        var (count, body) = new Harness(_app).Emit(arrayType, typeof(ICollection).GetProperty("Count")!.GetMethod!);
        Assert.That(body.Instructions.Any(i => i.OpCode == CilOpCodes.Callvirt), Is.True);
        var clone = new Harness(_app).Emit(arrayType, typeof(ICloneable).GetMethod("Clone")!).Run;
        var array = Array.CreateInstance(arrayType.GetElementType()!, Enumerable.Repeat(3, arrayType.GetArrayRank()).ToArray());
        Assert.That(count.Invoke(null, [array]), Is.EqualTo(array.Length));
        var copy = (Array)clone.Invoke(null, [array])!;
        Assert.That(copy, Is.Not.SameAs(array)); Assert.That(copy.GetType(), Is.EqualTo(arrayType)); Assert.That(copy.Length, Is.EqualTo(array.Length));
    }
    [TestCase(false)] [TestCase(true)]
    public void TypeHintCannotDiscardInstanceWithoutNativeProof(bool misleading)
    {
        var (run, body) = new Harness(_app).Emit(typeof(ReceiverDerived), typeof(ReceiverBase).GetMethod("Read")!, misleading);
        Assert.That(body.Instructions.Any(i => i.OpCode == CilOpCodes.Ldnull), Is.False);
        for (var i = 0; i < 3000; i++) Assert.That(run.Invoke(null, [new ReceiverDerived { Value = unchecked(i * 123456789) }]), Is.EqualTo(unchecked(i * 123456789)));
    }
    [TestCase("value")] [TestCase("byref")] [TestCase("address")]
    public void ValueTypeInterfaceCallsUseConstrainedDispatch(string representation)
    {
        var (run, body) = new Harness(_app).Emit(representation == "byref" ? typeof(ReceiverCounter).MakeByRefType() : typeof(ReceiverCounter),
            typeof(IReceiverCounter).GetMethod("Increment")!, address: representation == "address");
        Assert.That(body.Instructions.Any(i => i.OpCode == CilOpCodes.Constrained), Is.True);
        for (var i = 0; i < 3000; i++)
        {
            var value = unchecked(i * 123456789); object[] args = [new ReceiverCounter { Value = value }];
            Assert.That(run.Invoke(null, args), Is.EqualTo(unchecked(value + 1)));
            Assert.That(((ReceiverCounter)args[0]).Value, Is.EqualTo(representation == "byref" ? unchecked(value + 1) : value));
        }
    }
    private sealed class Harness(ApplicationAnalysisContext app)
    {
        private readonly ModuleDefinition _module = new("receiver.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        private readonly Dictionary<Type, TypeAnalysisContext> _types = [];
        private readonly Dictionary<string, ModuleDefinition> _modules = [];
        internal (Type OpenType, AsmResolver.DotNet.Code.Cil.CilMethodBody Body) EmitGenericVirtual(bool fieldReceiver)
        {
            var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Generated", "Holder`1", Map(typeof(object)), TypeAttributes.Public);
            var parameter = new GenericParameterTypeAnalysisContext("T", 0, LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, owner);
            owner.GenericParameters.Add(parameter);
            var container = new TypeDefinition("Generated", "Holder`1", AType.Public, _module.CorLibTypeFactory.Object.Type);
            container.GenericParameters.Add(new GenericParameter("T")); _module.TopLevelTypes.Add(container);
            owner.PutExtraData("AsmResolverType", container);
            var field = owner.InjectFieldContext("Value", parameter, FieldAttributes.Public);
            var fieldDef = new FieldDefinition("Value", AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes.Public, parameter.ToTypeSignature());
            container.Fields.Add(fieldDef); field.PutExtraData("AsmResolverField", fieldDef);
            var callee = new InjectedMethodAnalysisContext(Map(typeof(object)), "ToString", Map(typeof(string)), MethodAttributes.Public | MethodAttributes.Virtual, []);
            callee.PutExtraData("AsmResolverMethod", Definition(typeof(object)).Methods.Single(m => m.Name == "ToString"));
            var context = owner.InjectMethodContext("Run", Map(typeof(string)), MethodAttributes.Public);
            var self = new LocalVariable("this", new Register(null, "THIS"), new GenericInstanceTypeAnalysisContext(owner, [parameter])) { IsThis = true };
            var copied = new LocalVariable("copy", new Register(null, "COPY"), parameter);
            var result = new LocalVariable("result", new Register(null, "RESULT"), Map(typeof(string)));
            var receiver = new FieldReference(field, self, 16);
            var instructions = new List<Instruction>();
            if (!fieldReceiver) instructions.Add(new(0, OpCode.Move, copied, receiver));
            instructions.Add(new(1, OpCode.Call, callee, result, fieldReceiver ? receiver : copied) { RequiresVirtualDispatch = true });
            instructions.Add(new(2, OpCode.Return, result));
            context.ControlFlowGraph = new(instructions); context.ParameterLocals = [self]; context.Locals = [self, copied, result]; context.AnalysisWarnings = [];
            var def = new MethodDefinition("Run", AMethod.Public, MethodSignature.CreateInstance(Map(typeof(string)).ToTypeSignature())); container.Methods.Add(def);
            IlGenerator.GenerateIl(context, def); Assert.That(context.AnalysisWarnings, Is.Empty); def.CilMethodBody!.ComputeMaxStackOnBuild = true;
            foreach (var local in def.CilMethodBody.LocalVariables) local.VariableType = _module.DefaultImporter.ImportTypeSignature(local.VariableType);
            foreach (var instruction in def.CilMethodBody.Instructions)
            {
                if (instruction.Operand is IMethodDescriptor method) instruction.Operand = _module.DefaultImporter.ImportMethod(method);
                else if (instruction.Operand is ITypeDefOrRef type) instruction.Operand = _module.DefaultImporter.ImportType(type);
            }
            def.Signature = _module.DefaultImporter.ImportMethodSignature(def.Signature!);
            var assembly = new AssemblyDefinition("GenericReceiver" + Guid.NewGuid().ToString("N"), new Version(1, 0)); assembly.Modules.Add(_module);
            using var stream = new MemoryStream(); _module.Write(stream);
            return (Assembly.Load(stream.ToArray()).GetType("Generated.Holder`1")!, def.CilMethodBody);
        }
        private TypeDefinition Definition(Type type)
        {
            if (!_modules.TryGetValue(type.Assembly.Location, out var module)) _modules[type.Assembly.Location] = module = ModuleDefinition.FromFile(type.Assembly.Location);
            return module.GetAllTypes().Single(t => t.FullName == type.FullName);
        }
        private TypeAnalysisContext Map(Type type)
        {
            if (_types.TryGetValue(type, out var known)) return known;
            if (type.IsByRef) return new ByRefTypeAnalysisContext(Map(type.GetElementType()!));
            if (type.IsArray) return type.IsSZArray ? new SzArrayTypeAnalysisContext(Map(type.GetElementType()!)) : new ArrayTypeAnalysisContext(Map(type.GetElementType()!), type.GetArrayRank());
            var context = new InjectedTypeAnalysisContext(app.Assemblies.First(), type.Namespace!, type.Name, type.BaseType == null ? null : Map(type.BaseType), type.Attributes);
            _types[type] = context; context.PutExtraData("AsmResolverType", Definition(type)); return context;
        }
        internal (MethodInfo Run, AsmResolver.DotNet.Code.Cil.CilMethodBody Body) Emit(Type receiverType, MethodInfo target, bool misleading = false, bool address = false, bool virtualDispatch = false)
        {
            var callee = new InjectedMethodAnalysisContext(Map(target.DeclaringType!), target.Name, Map(target.ReturnType), target.Attributes, target.GetParameters().Select(p => Map(p.ParameterType)).ToArray());
            callee.PutExtraData("AsmResolverMethod", Definition(target.DeclaringType!).Methods.Single(m => m.Name == target.Name && m.Signature!.ParameterTypes.Select(p => p.FullName).SequenceEqual(target.GetParameters().Select(p => p.ParameterType.FullName))));
            var argTypes = new[] { receiverType }.Concat(target.GetParameters().Select(p => p.ParameterType)).ToArray();
            var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "Caller", Map(typeof(object)), TypeAttributes.Public);
            var context = owner.InjectMethodContext("Run", Map(target.ReturnType), MethodAttributes.Public | MethodAttributes.Static, argTypes.Select(Map).ToArray());
            var parameters = context.Parameters.Select((p, n) => new LocalVariable(p.ParameterName, new Register(null, "ARG" + n), p.ParameterType)).ToArray();
            if (misleading) parameters[0].Type = new SzArrayTypeAnalysisContext(Map(typeof(int)));
            IOperand receiver = address ? new AddressOf(parameters[0]) : parameters[0];
            var result = new LocalVariable("result", new Register(null, "RESULT"), Map(target.ReturnType));
            var operands = new List<IOperand> { callee }; if (target.ReturnType != typeof(void)) operands.Add(result);
            operands.Add(receiver); operands.AddRange(parameters.Skip(1));
            context.ControlFlowGraph = new ISILControlFlowGraph([new(0, target.ReturnType == typeof(void) ? OpCode.CallVoid : OpCode.Call, operands), target.ReturnType == typeof(void) ? new(1, OpCode.Return) : new(1, OpCode.Return, result)]);
            context.ControlFlowGraph.Instructions.First(i => i.IsCall).RequiresVirtualDispatch = virtualDispatch;
            context.Locals = parameters.ToList(); if (target.ReturnType != typeof(void)) context.Locals.Add(result);
            context.ParameterLocals = parameters.ToList(); context.AnalysisWarnings = [];
            var container = new TypeDefinition("Generated", "Calls", AType.Public | AType.Abstract | AType.Sealed, _module.CorLibTypeFactory.Object.Type); _module.TopLevelTypes.Add(container);
            var signature = MethodSignature.CreateStatic(Map(target.ReturnType).ToTypeSignature(), argTypes.Select(t => Map(t).ToTypeSignature()).ToArray());
            var def = new MethodDefinition("Run", AMethod.Public | AMethod.Static, signature); container.Methods.Add(def);
            for (var i = 0; i < parameters.Length; i++) def.ParameterDefinitions.Add(new((ushort)(i + 1), parameters[i].Name, 0));
            if (target.ReturnType == typeof(void)) context.ReturnType = callee.ReturnType = app.SystemTypes.SystemVoidType;
            IlGenerator.GenerateIl(context, def); Assert.That(context.AnalysisWarnings, Is.Empty); def.CilMethodBody!.ComputeMaxStackOnBuild = true;
            foreach (var local in def.CilMethodBody.LocalVariables) local.VariableType = _module.DefaultImporter.ImportTypeSignature(local.VariableType);
            foreach (var instruction in def.CilMethodBody.Instructions)
            {
                if (instruction.Operand is IMethodDescriptor method) instruction.Operand = _module.DefaultImporter.ImportMethod(method);
                else if (instruction.Operand is ITypeDefOrRef type) instruction.Operand = _module.DefaultImporter.ImportType(type);
            }
            def.Signature = _module.DefaultImporter.ImportMethodSignature(def.Signature!);
            var assembly = new AssemblyDefinition("Receiver" + Guid.NewGuid().ToString("N"), new Version(1, 0)); assembly.Modules.Add(_module);
            using var stream = new MemoryStream(); _module.Write(stream);
            return (Assembly.Load(stream.ToArray()).GetType("Generated.Calls")!.GetMethod("Run")!, def.CilMethodBody);
        }
    }
}
