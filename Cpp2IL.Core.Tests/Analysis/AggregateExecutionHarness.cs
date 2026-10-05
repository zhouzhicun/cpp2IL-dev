using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Utils.AsmResolver;
using AField = AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes;
using AMethod = AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes;
using AType = AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes;
namespace Cpp2IL.Core.Tests.Analysis;

// Provide independent CLR metadata after analysis; no Unity assemblies or model-type globals are modified.
internal sealed class AggregateExecutionHarness(ApplicationAnalysisContext app, bool preserveFieldVisibility = false, bool preserveInheritance = false)
{
    private readonly ModuleDefinition _module = new("aggregate.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
    private readonly ModuleDefinition _core = ModuleDefinition.FromFile(typeof(object).Assembly.Location);
    private readonly Dictionary<string, TypeAnalysisContext> _types = [];
    internal TypeDefinition Owner { get; } = new("Generated", "Functions", AType.Public | AType.Abstract | AType.Sealed);
    internal TypeSignature Signature(TypeAnalysisContext type) => Map(type).ToTypeSignature();
    internal MethodDefinition Constructor(MethodAnalysisContext constructor)
    {
        var owner = Map(constructor.DeclaringType!).GetExtraData<TypeDefinition>("AsmResolverType")!;
        if (constructor.Parameters.Count == 0)
            foreach (var old in owner.Methods.Where(m => m.Name == ".ctor" && m.Signature!.ParameterTypes.Count == 0).ToArray()) owner.Methods.Remove(old);
        var definition = new MethodDefinition(".ctor", AMethod.Public | AMethod.SpecialName | AMethod.RuntimeSpecialName,
            MethodSignature.CreateInstance(_module.CorLibTypeFactory.Void, constructor.Parameters.Select(p => Signature(p.ParameterType)).ToArray()));
        owner.Methods.Add(definition); constructor.PutExtraData("AsmResolverMethod", definition);
        definition.CilMethodBody = new CilMethodBody();
        definition.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        definition.CilMethodBody.Instructions.Add(CilOpCodes.Call, _module.DefaultImporter.ImportMethod(typeof(object).GetConstructor(Type.EmptyTypes)!));
        return definition;
    }
    internal TypeAnalysisContext Map(TypeAnalysisContext type)
    {
        if (type is GenericParameterTypeAnalysisContext) return type;
        if (type is SzArrayTypeAnalysisContext array) return new SzArrayTypeAnalysisContext(Map(array.ElementType));
        if (type is ArrayTypeAnalysisContext rectangular) return new ArrayTypeAnalysisContext(Map(rectangular.ElementType), rectangular.Rank);
        if (type is ByRefTypeAnalysisContext byref) return new ByRefTypeAnalysisContext(Map(byref.ElementType));
        if (_types.TryGetValue(type.FullName, out var known)) return known;
        if (type is GenericInstanceTypeAnalysisContext { GenericType.FullName: "System.Nullable`1" or "System.Collections.Generic.KeyValuePair`2" } nullable)
        {
            var nullableDefinition = new InjectedTypeAnalysisContext(app.Assemblies.First(), nullable.GenericType.Namespace, nullable.GenericType.Name,
                app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
            nullableDefinition.GenericParameters.AddRange(nullable.GenericType.GenericParameters);
            nullableDefinition.PutExtraData("AsmResolverType", _core.TopLevelTypes.Single(t => t.FullName == nullable.GenericType.FullName));
            var instance = new GenericInstanceTypeAnalysisContext(nullableDefinition, nullable.GenericArguments.Select(Map).ToList());
            _types[type.FullName] = instance;
            return instance;
        }
        var primitive = type.FullName is "System.Object" or "System.String" or "System.Type" or "System.Array" or "System.Reflection.MethodBase" or "System.Reflection.MemberInfo" or "System.Threading.Interlocked"
            or "System.Single" or "System.Double" or "System.Boolean" or "System.Void"
            or "System.Byte" or "System.SByte" or "System.Char" or "System.Int16" or "System.UInt16"
            or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr" or "System.RuntimeFieldHandle";
        var mapped = new InjectedTypeAnalysisContext(app.Assemblies.First(), primitive ? type.Namespace : "Generated",
            primitive ? type.Name : "Value" + _types.Count, type.IsValueType ? app.SystemTypes.SystemValueTypeType : app.SystemTypes.SystemObjectType,
            TypeAttributes.Public | TypeAttributes.SequentialLayout);
        _types[type.FullName] = mapped;
        if (primitive) { mapped.PutExtraData("AsmResolverType", _core.TopLevelTypes.Single(t => t.FullName == type.FullName)); return mapped; }
        var explicitLayout = (type.Attributes & TypeAttributes.LayoutMask) == TypeAttributes.ExplicitLayout;
        var definition = new TypeDefinition(mapped.Namespace, mapped.Name, AType.Public | (type.IsEnumType ? AType.AutoLayout : explicitLayout ? AType.ExplicitLayout : AType.SequentialLayout) | (preserveInheritance && !type.IsValueType ? 0 : AType.Sealed),
            _module.DefaultImporter.ImportType(type.IsEnumType ? typeof(Enum) : type.IsValueType ? typeof(ValueType) : typeof(object)));
        _module.TopLevelTypes.Add(definition); mapped.PutExtraData("AsmResolverType", definition);
        TypeDefinition? parentDefinition = null;
        if (preserveInheritance && !type.IsValueType && type.BaseType is { FullName: not "System.Object" } parent)
        {
            var mappedParent = Map(parent);
            mapped.OverrideBaseType = mappedParent;
            parentDefinition = mappedParent.GetExtraData<TypeDefinition>("AsmResolverType")!;
            definition.BaseType = parentDefinition;
        }
        if (type.IsEnumType)
        {
            mapped.OverrideBaseType = type.BaseType;
            mapped.EnumUnderlyingType = Map(type.EnumUnderlyingType!);
        }
        if (!type.IsValueType)
        {
            var constructor = new MethodDefinition(".ctor", AMethod.Public | AMethod.SpecialName | AMethod.RuntimeSpecialName,
                MethodSignature.CreateInstance(_module.CorLibTypeFactory.Void));
            definition.Methods.Add(constructor); constructor.CilMethodBody = new CilMethodBody();
            constructor.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
            constructor.CilMethodBody.Instructions.Add(CilOpCodes.Call, parentDefinition == null
                ? _module.DefaultImporter.ImportMethod(typeof(object).GetConstructor(Type.EmptyTypes)!)
                : parentDefinition.Methods.Single(m => m.Name == ".ctor" && m.Signature!.ParameterTypes.Count == 0));
            constructor.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        }
        var fields = type is GenericInstanceTypeAnalysisContext generic ? generic.GenericType.Fields : type.Fields;
        foreach (var field in fields)
        {
            var ft = type is GenericInstanceTypeAnalysisContext instance ? GenericInstantiation.Instantiate(field.FieldType, instance.GenericArguments, []) : field.FieldType;
            var visibility = preserveFieldVisibility ? field.Visibility : FieldAttributes.Public;
            var mappedField = mapped.InjectFieldContext(field.Name, Map(ft), visibility | (field.IsStatic ? FieldAttributes.Static : 0));
            var fd = new FieldDefinition(field.Name, (AField)(int)visibility | (field.IsStatic ? AField.Static : 0), new FieldSignature(Signature(ft)));
            if (type.IsEnumType && !field.IsStatic) fd.Attributes |= AField.SpecialName | AField.RuntimeSpecialName;
            if (explicitLayout && !field.IsStatic)
                fd.FieldOffset = checked((int)Cpp2IL.Core.Analysis.GenericInstanceFieldLayout.Layout(type, app.Binary.PointerSizeBytes).Single(f => ReferenceEquals(f.Field, field)).Offset);
            definition.Fields.Add(fd); mappedField.PutExtraData("AsmResolverField", fd);
        }
        return mapped;
    }
    internal MethodDefinition Method(MethodAnalysisContext method)
    {
        if (Owner.DeclaringModule == null) { Owner.BaseType = _module.CorLibTypeFactory.Object.Type; _module.TopLevelTypes.Add(Owner); }
        var parameters = method.Parameters.Select(p => Signature(p.ParameterType)).ToArray();
        var def = new MethodDefinition(method.Name, AMethod.Public | (method.IsStatic ? AMethod.Static : 0),
            method.IsStatic ? MethodSignature.CreateStatic(Signature(method.ReturnType), parameters)
                : MethodSignature.CreateInstance(Signature(method.ReturnType), parameters));
        var owner = method.IsStatic ? Owner : Map(method.DeclaringType!).GetExtraData<TypeDefinition>("AsmResolverType")!;
        owner.Methods.Add(def); method.PutExtraData("AsmResolverMethod", def);
        if (method.GenericParameters.Count != 0)
        {
            def.Signature!.IsGeneric = true;
            def.Signature.GenericParameterCount = method.GenericParameters.Count;
            foreach (var parameter in method.GenericParameters)
                def.GenericParameters.Add(new GenericParameter(parameter.Name, 0));
        }
        for (var i = 0; i < method.Parameters.Count; i++) def.ParameterDefinitions.Add(new((ushort)(i + 1), method.Parameters[i].ParameterName, 0));
        return def;
    }
    internal Type Emit(MethodAnalysisContext method)
    {
        var def = Method(method);
        // Match the emitter's operand walk, including destinations absent from the use-only cleanup.
        // An unused ldelema result can survive for its exception behavior and still needs a local signature.
        foreach (var local in method.Locals.Concat(method.ParameterLocals)
                     .Concat(method.ControlFlowGraph!.Instructions.SelectMany(Cpp2IL.Core.Analysis.Patterns.MatchContext.ReadLocals))
                     .Concat(method.ControlFlowGraph!.Instructions.SelectMany(i => i.Operands).SelectMany(OperandLocals.Read)).Distinct())
            if (local.Type != null) local.Type = Map(local.Type);
        MethodAnalysisContext CoreLibraryMethod(MethodAnalysisContext call)
        {
            var mapped = new InjectedMethodAnalysisContext(Map(call.DeclaringType!), call.Name, call.IsVoid ? app.SystemTypes.SystemVoidType : Map(call.ReturnType), call.Attributes,
                call.Parameters.Select(p => Map(p.ParameterType)).ToArray());
            mapped.PutExtraData("AsmResolverMethod", _core.TopLevelTypes.Single(t => t.FullName == call.DeclaringType!.FullName).Methods.Single(m =>
                m.Name == call.Name && m.Signature != null && m.Signature.ParameterTypes.Select(p => p.FullName).SequenceEqual(call.Parameters.Select(p => p.ParameterType.FullName))));
            return mapped;
        }
        MethodAnalysisContext CoreGenericMethod(ConcreteGenericMethodAnalysisContext call)
        {
            var definition = call.BaseMethodContext;
            var mapped = new InjectedMethodAnalysisContext(Map(definition.DeclaringType!), definition.Name,
                Map(definition.ReturnType), definition.Attributes, definition.Parameters.Select(p => Map(p.ParameterType)).ToArray());
            mapped.GenericParameters.AddRange(definition.GenericParameters);
            return new ConcreteGenericMethodAnalysisContext(mapped, [], call.MethodGenericParameters.Select(Map));
        }
        IOperand Operand(IOperand operand) => operand switch
        {
            ConcreteGenericMethodAnalysisContext { DeclaringType.FullName: "System.Threading.Interlocked", Name: "CompareExchange" } call
                => CoreGenericMethod(call),
            MethodAnalysisContext { DeclaringType.FullName: "System.Array" or "System.Reflection.MethodBase" or "System.Reflection.MemberInfo" } call => CoreLibraryMethod(call),
            MethodAnalysisContext { DeclaringType.FullName: "System.Int32", Name: "ToString", Parameters.Count: 0 } call => CoreLibraryMethod(call),
            MethodAnalysisContext { DeclaringType.FullName: "System.Threading.Interlocked", GenericParameters.Count: 0,
                ReturnType.FullName: "System.Int32" or "System.Int64" } call when call.Name == "CompareExchange"
                => CoreLibraryMethod(call),
            ConcreteGenericMethodAnalysisContext { DeclaringType: GenericInstanceTypeAnalysisContext { GenericType.FullName: "System.Nullable`1" or "System.Collections.Generic.KeyValuePair`2" } nullable } call
                => new ConcreteGenericMethodAnalysisContext(new InjectedMethodAnalysisContext(((GenericInstanceTypeAnalysisContext)Map(nullable)).GenericType,
                    call.Name, Map(call.BaseMethodContext.ReturnType), call.Attributes, []), nullable.GenericArguments.Select(Map), []),
            RuntimeFieldInfoAnalysisContext field => new RuntimeFieldInfoAnalysisContext(
                Map(field.RepresentedField.DeclaringType).Fields.Single(f => f.Name == field.RepresentedField.Name), field.DeclaringAssembly),
            TypeAnalysisContext t => Map(t),
            RuntimeTypeSize size => new RuntimeTypeSize(Map(size.Type)),
            StaticFieldChoices choices => new StaticFieldChoices(Map(choices.FieldType), choices.Cases.Select(c => (c.Index, Map(c.Field.DeclaringType).Fields.Single(f => f.Name == c.Field.Name))).ToArray()),
            FieldReference f => new FieldReference(Map(f.Field.DeclaringType).Fields.Single(x => x.Name == f.Field.Name), f.Local, f.Offset),
            ArrayAccess a => new ArrayAccess(a.Array, Operand(a.Index)),
            MemoryOperand m => new MemoryOperand(m.Base == null ? null : Operand(m.Base), m.Index == null ? null : Operand(m.Index), m.Addend, m.Scale),
            AddressOf a => new AddressOf(Operand(a.Target)),
            _ => operand
        };
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
            for (var i = 0; i < instruction.Operands.Count; i++) instruction.SetOperand(i, Operand(instruction.Operands[i]));
        // IsVoid uses the application's canonical context identity; mapping it to an injected
        // CLR metadata view would make the emitter push a spurious value before a void ret.
        if (!method.IsVoid) method.ReturnType = Map(method.ReturnType);
        IlGenerator.GenerateIl(method, def);
        foreach (var local in def.CilMethodBody!.LocalVariables) local.VariableType = _module.DefaultImporter.ImportTypeSignature(local.VariableType);
        Assert.That(method.AnalysisWarnings, Is.Empty);
        var assembly = new AssemblyDefinition("Aggregate" + Guid.NewGuid().ToString("N"), new Version(1, 0)); assembly.Modules.Add(_module);
        using var stream = new MemoryStream(); _module.Write(stream);
        return Assembly.Load(stream.ToArray()).GetType(def.DeclaringType!.FullName)!;
    }
    internal static object Make(Type type, object[] leaves, ref int index)
    {
        if (type.IsPrimitive) return leaves[index++];
        var value = Activator.CreateInstance(type)!;
        foreach (var field in type.GetFields(BindingFlags.Public | BindingFlags.Instance)) field.SetValue(value, Make(field.FieldType, leaves, ref index));
        return value;
    }
    internal static IEnumerable<object> Flatten(object value) => value.GetType().IsPrimitive ? [value]
        : value.GetType().GetFields(BindingFlags.Public | BindingFlags.Instance).SelectMany(f => Flatten(f.GetValue(value)!));
    internal static long Bits(object value) => value is double d ? BitConverter.DoubleToInt64Bits(d) : value is float f ? BitConverter.SingleToInt32Bits(f)
        : value is long l ? l : value is ulong ul ? unchecked((long)ul) : value is uint ui ? ui : Convert.ToInt64(value);
}
