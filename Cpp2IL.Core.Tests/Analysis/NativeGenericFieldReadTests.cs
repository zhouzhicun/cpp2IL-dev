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
using LibCpp2IL.BinaryStructures;
using AField = AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes;
using AMethod = AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes;
using AType = AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes;

namespace Cpp2IL.Core.Tests.Analysis;

public partial class NativeGenericArrayCopyTests
{
    private (NativeMethod Method, Instruction Pack, InjectedTypeAnalysisContext Owner) FieldReturn(bool wide, string mutation)
    {
        var types = _app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "FieldEvidence", "Holder`1",
            types.SystemObjectType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        var t = new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, owner);
        owner.GenericParameters.Add(t);
        owner.InjectFieldContext("Prefix", types.SystemInt32Type, FieldAttributes.Public);
        owner.InjectFieldContext("Value", t, FieldAttributes.Public);
        owner.InjectFieldContext("Suffix", types.SystemInt32Type, FieldAttributes.Public);
        var method = new NativeMethod(owner, t);
        var instance = new GenericInstanceTypeAnalysisContext(owner, [t]);
        var parameter = new LocalVariable("source", new(null, "ARG0"), instance);
        method.Parameters.Add(new InjectedParameterAnalysisContext("source", instance, ParameterAttributes.None, 0, method));
        method.ParameterLocals = [parameter]; method.ParameterOperands = [parameter.Register]; method.AnalysisWarnings = [];
        var physical = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "FieldEvidence", "Record" + Guid.NewGuid().ToString("N"),
            types.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        for (var i = 0; i < 4; i++) physical.InjectFieldContext("Part" + i, wide ? types.SystemDoubleType : types.SystemSingleType, FieldAttributes.Public);
        var closed = new GenericInstanceTypeAnalysisContext(physical, []);
        _app.MethodsByAddress[method.UnderlyingPointer] = [method, new ConcreteGenericMethodAnalysisContext(method, [closed], [])];
        if (mutation == "absent") _app.MethodsByAddress[method.UnderlyingPointer] = [method];
        if (mutation == "conflict") _app.MethodsByAddress[method.UnderlyingPointer].Add(new ConcreteGenericMethodAnalysisContext(method, [types.SystemInt64Type], []));
        if (mutation == "foreign_parameter")
            parameter.Type = new GenericInstanceTypeAnalysisContext(owner, [new GenericParameterTypeAnalysisContext("T", 0,
                Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, physical)]);
        if (mutation == "explicit_layout") owner.OverrideAttributes = TypeAttributes.Public | TypeAttributes.ExplicitLayout;
        var width = wide ? 8 : 4; var offset = wide ? 24 : 20;
        List<Instruction> code = []; List<LocalVariable> lanes = [];
        for (var i = 0; i < 4; i++)
        {
            var lane = new LocalVariable("lane" + i, new(null, "V" + i), wide ? types.SystemDoubleType : types.SystemSingleType);
            lanes.Add(lane);
            code.Add(new(10 + i, OpCode.Move, lane, new MemoryOperand(parameter, null, offset + i * width + (mutation == "wrong_offset" ? 4 : 0)))
                { MemoryAccessSize = width, NativeMemoryAccess = new(width, width * 8, false, true, mutation == "ordered") });
        }
        if (mutation == "missing_provenance") code[0].NativeMemoryAccess = null;
        if (mutation == "signed") code[0].NativeMemoryAccess = new(width, width * 8, true, true, false);
        if (mutation == "truncated") code[0].NativeMemoryAccess = new(width, 16, false, true, false);
        if (mutation == "lane_overrun")
        { code[0].NativeMemoryAccess = null; code[0].NativeMemoryLane = new(64, 0, width, false); }
        if (mutation == "partial") code.RemoveAt(3);
        if (mutation == "overlap") code[3].SetOperand(1, code[0].Operands[1]);
        if (mutation == "intervening_store") code.Insert(1, new(20, OpCode.Move, new MemoryOperand(parameter, null, offset), new Immediate(0)) { MemoryAccessSize = width });
        if (mutation == "mixed_owner")
        {
            var other = new LocalVariable("other", new(null, "ARG1"), instance);
            method.Parameters.Add(new InjectedParameterAnalysisContext("other", instance, ParameterAttributes.None, 1, method));
            method.ParameterLocals.Add(other); method.ParameterOperands.Add(other.Register);
            code[2].SetOperand(1, new MemoryOperand(other, null, offset + 2 * width));
        }
        var result = new LocalVariable("result", new(null, "RESULT"), t);
        var empty = new LocalVariable("empty", new(null, "EMPTY"), t);
        if (mutation == "after_read") code.Add(new(29, OpCode.Move,
            new FieldReference(new ConcreteGenericFieldAnalysisContext(owner.Fields[1], instance), parameter, offset), empty));
        var pack = new Instruction(30, OpCode.PackFloatAggregate, new List<IOperand> { result, t }.Concat(lanes).ToList());
        code.Add(pack); code.Add(new(31, OpCode.Return, result));
        method.Locals = [.. method.ParameterLocals, .. lanes, result, empty]; method.ControlFlowGraph = new(code);
        method.InstructionEvidence = new(code);
        return (method, pack, owner);
    }

    [TestCase(false, false)] [TestCase(true, false)] [TestCase(false, true)] [TestCase(true, true)]
    public void GenericFieldReturnUsesManagedFieldAndExecutesForDifferentT(bool wide, bool mutateAfterRead)
    {
        var (method, pack, owner) = FieldReturn(wide, mutateAfterRead ? "after_read" : "valid");
        try
        {
            var layout = NativeGenericFieldLayout.Get(method, method.ParameterLocals[0].Type!)!;
            Assert.That(layout.Single(f => f.Field.Name == "Value").Offset, Is.EqualTo(wide ? 24 : 20));
            Assert.That(NativeGenericFieldLayout.Get(method, method.ParameterLocals[0].Type!), Is.SameAs(layout));
            Assert.That(AggregateArrayLoadRecovery.Run(method), Is.True);
            Assert.That(pack.OpCode, Is.EqualTo(OpCode.Move));
            DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
            var field = method.ControlFlowGraph!.Instructions.Where(i => i.OpCode == OpCode.Move)
                .Select(i => i.Operands[1]).OfType<FieldReference>().Single();
            Assert.That(((ConcreteGenericFieldAnalysisContext)field.Field).BaseFieldContext, Is.SameAs(owner.Fields[1]));
            Assert.That(field.Field.FieldType, Is.SameAs(method.ReturnType));
            var emitted = EmitGenericField(method, owner);
            foreach (var value in new object[] { Guid.NewGuid(), 123L, "field snapshot", new DateTime(2026, 10, 4) })
            {
                var type = emitted.MakeGenericType(value.GetType());
                var instance = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(type);
                type.GetField("Value")!.SetValue(instance, value);
                type.GetField("Prefix")!.SetValue(instance, -123);
                Assert.That(type.GetMethod("Copy")!.Invoke(null, [instance]), Is.EqualTo(value));
                Assert.That(type.GetField("Prefix")!.GetValue(instance), Is.EqualTo(-123));
                Assert.That(type.GetField("Value")!.GetValue(instance), Is.EqualTo(mutateAfterRead
                    ? value.GetType().IsValueType ? Activator.CreateInstance(value.GetType()) : null : value));
                Assert.That(() => type.GetMethod("Copy")!.Invoke(null, [null]),
                    Throws.TypeOf<TargetInvocationException>().With.InnerException.TypeOf<NullReferenceException>());
            }
        }
        finally { _app.MethodsByAddress.Remove(method.UnderlyingPointer); }
    }

    [TestCase("absent")] [TestCase("conflict")] [TestCase("foreign_parameter")]
    [TestCase("explicit_layout")] [TestCase("wrong_offset")] [TestCase("ordered")]
    [TestCase("missing_provenance")] [TestCase("partial")] [TestCase("overlap")]
    [TestCase("intervening_store")] [TestCase("mixed_owner")]
    [TestCase("signed")] [TestCase("truncated")] [TestCase("lane_overrun")]
    public void GenericFieldReturnRejectsIncompleteOrUnrelatedEvidence(string mutation)
    {
        var (method, pack, _) = FieldReturn(false, mutation);
        try
        {
            Assert.That(AggregateArrayLoadRecovery.Run(method), Is.False);
            Assert.That(pack.OpCode, Is.EqualTo(OpCode.PackFloatAggregate));
        }
        finally { _app.MethodsByAddress.Remove(method.UnderlyingPointer); }
    }

    [Test]
    public void GenericInheritedFieldKeepsItsDeclaringMetadataDefinition()
    {
        var (method, pack, owner) = FieldReturn(false, "valid");
        try
        {
            var parent = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "FieldEvidence", "Base`1",
                _app.SystemTypes.SystemObjectType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
            var parameter = new GenericParameterTypeAnalysisContext("U", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, parent);
            parent.GenericParameters.Add(parameter);
            parent.InjectFieldContext("BasePrefix", _app.SystemTypes.SystemInt32Type, FieldAttributes.Public);
            var inherited = parent.InjectFieldContext("InheritedValue", parameter, FieldAttributes.Public);
            owner.Fields.RemoveAt(1);
            owner.OverrideBaseType = new GenericInstanceTypeAnalysisContext(parent, [owner.GenericParameters[0]]);
            // Generic instances capture their base context at construction time.
            method.ParameterLocals[0].Type = new GenericInstanceTypeAnalysisContext(owner, [owner.GenericParameters[0]]);
            Assert.That(AggregateArrayLoadRecovery.Run(method), Is.True);
            Assert.That(pack.OpCode, Is.EqualTo(OpCode.Move));
            var field = method.ControlFlowGraph!.Instructions.SelectMany(i => i.Operands).OfType<FieldReference>().Single();
            Assert.That(((ConcreteGenericFieldAnalysisContext)field.Field).BaseFieldContext, Is.SameAs(inherited));
            Assert.That(field.Field.FieldType, Is.SameAs(method.ReturnType));
        }
        finally { _app.MethodsByAddress.Remove(method.UnderlyingPointer); }
    }

    private static Type EmitGenericField(MethodAnalysisContext method, InjectedTypeAnalysisContext owner)
    {
        var module = new ModuleDefinition("field.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        var container = new TypeDefinition("FieldEvidence", "Holder`1", AType.Public, module.CorLibTypeFactory.Object.Type);
        container.GenericParameters.Add(new GenericParameter("T")); module.TopLevelTypes.Add(container);
        owner.PutExtraData("AsmResolverType", container);
        foreach (var field in owner.Fields)
        {
            var definition = new FieldDefinition(field.Name, AField.Public,
                field.FieldType is GenericParameterTypeAnalysisContext ? field.FieldType.ToTypeSignature() : module.CorLibTypeFactory.Int32);
            container.Fields.Add(definition); field.PutExtraData("AsmResolverField", definition);
        }
        var definitionMethod = new MethodDefinition("Copy", AMethod.Public | AMethod.Static,
            MethodSignature.CreateStatic(method.ReturnType.ToTypeSignature(), [method.Parameters[0].ParameterType.ToTypeSignature()]));
        container.Methods.Add(definitionMethod);
        IlGenerator.GenerateIl(method, definitionMethod);
        Assert.That(method.AnalysisWarnings, Is.Empty);
        Assert.That(definitionMethod.CilMethodBody!.Instructions.Any(i => i.OpCode == CilOpCodes.Ldfld), Is.True);
        definitionMethod.CilMethodBody.ComputeMaxStackOnBuild = true;
        var assembly = new AssemblyDefinition("GenericField" + Guid.NewGuid().ToString("N"), new Version(1, 0)); assembly.Modules.Add(module);
        using var stream = new MemoryStream(); module.Write(stream);
        return Assembly.Load(stream.ToArray()).GetType("FieldEvidence.Holder`1")!;
    }
}
