using System;
using System.Linq;
using System.Reflection;
using System.Threading.Tasks;
using Cpp2IL.Core.Model;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Tests.Analysis;

public class TypeMemoryLayoutTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    private InjectedTypeAnalysisContext Generic()
    {
        var type = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "LayoutTests", "Box" + Guid.NewGuid().ToString("N"), _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var parameter = new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, type);
        type.GenericParameters.Add(parameter);
        type.InjectFieldContext("Tag", _app.SystemTypes.SystemInt32Type, FieldAttributes.Public);
        type.InjectFieldContext("Value", parameter, FieldAttributes.Public);
        return type;
    }

    [Test]
    public void ClosedGenericLayoutRetainsConcreteTypesAndSeparatesTargetWidths()
    {
        var definition = Generic();
        var closed = new GenericInstanceTypeAnalysisContext(definition, [_app.SystemTypes.SystemStringType]);
        var index = TypeMemoryLayoutIndex.GetOrCreate(_app);
        var wide = index.GetLayout(closed, 8);
        var narrow = index.GetLayout(closed, 4);
        var field = wide.InstanceFields.Single(f => f.Field.Name == "Value");
        Assert.That(field.Offset, Is.EqualTo(24));
        Assert.That(field.Size, Is.EqualTo(8));
        Assert.That(field.Alignment, Is.EqualTo(8));
        Assert.That(field.FieldType, Is.SameAs(_app.SystemTypes.SystemStringType));
        Assert.That(field.Field.DeclaringType, Is.SameAs(closed));
        Assert.That(narrow.InstanceFields.Single(f => f.Field.Name == "Value").Offset, Is.EqualTo(12));
        Assert.That(narrow.InstanceFields.Single(f => f.Field.Name == "Value").Size, Is.EqualTo(4));
        Assert.That(index.GetLayout(closed, 8), Is.SameAs(wide));
        Assert.That(narrow, Is.Not.SameAs(wide));
    }

    [Test]
    public void OpenParametersAreUnknownRatherThanPointerSized()
    {
        var definition = Generic();
        var layout = TypeMemoryLayoutIndex.GetOrCreate(_app).GetLayout(definition);
        var value = layout.InstanceFields.Single(f => f.Field.Name == "Value");
        Assert.That(value.Size, Is.Null);
        Assert.That(value.Offset, Is.Null);
        Assert.That(layout.InstanceSize, Is.Null);
        Assert.That(layout.UnknownReasons, Is.Not.Empty);
        Assert.That(layout.FindFieldAtOffset(24, false), Is.Null);
        Assert.That(layout.InstanceFields.Single(f => f.Field.Name == "Tag").Offset, Is.EqualTo(16));
    }

    [Test]
    public void OpenArgumentInsideReferenceDoesNotEraseIndependentFieldLayout()
    {
        var definition = Generic();
        definition.Fields[1].FieldType = new SzArrayTypeAnalysisContext(definition.GenericParameters[0]);
        definition.InjectFieldContext("Position", _app.AllTypes.First(t => t.FullName == "UnityEngine.Vector2"), FieldAttributes.Public);
        var open = new GenericInstanceTypeAnalysisContext(definition, definition.GenericParameters);
        var layout = TypeMemoryLayoutIndex.GetOrCreate(_app).GetLayout(open);
        Assert.That(layout.InstanceFields.Single(f => f.Field.Name == "Value").Offset, Is.EqualTo(24));
        Assert.That(layout.InstanceFields.Single(f => f.Field.Name == "Position").Offset, Is.EqualTo(32));
        Assert.That(layout.InstanceFields.Single(f => f.Field.Name == "Position").Size, Is.EqualTo(8));
    }

    [Test]
    public void UnknownTailDoesNotEraseAValueTypesKnownPrefix()
    {
        var definition = Generic();
        definition.BaseType = _app.SystemTypes.SystemValueTypeType;
        definition.InjectFieldContext("Tail", _app.SystemTypes.SystemInt64Type, FieldAttributes.Public);
        var layout = TypeMemoryLayoutIndex.GetOrCreate(_app).GetLayout(new GenericInstanceTypeAnalysisContext(definition, definition.GenericParameters));
        Assert.That(layout.InstanceFields.Single(f => f.Field.Name == "Tag").Offset, Is.Zero);
        Assert.That(layout.InstanceFields.Single(f => f.Field.Name == "Value").Offset, Is.Null);
        Assert.That(layout.InstanceFields.Single(f => f.Field.Name == "Tail").Offset, Is.Null);
    }

    [Test]
    public void ParallelLookupsShareOneLayoutAndExplicitInvalidationRebuildsIt()
    {
        var definition = Generic();
        var closed = new GenericInstanceTypeAnalysisContext(definition, [_app.SystemTypes.SystemStringType]);
        var index = TypeMemoryLayoutIndex.GetOrCreate(_app);
        var results = new TypeMemoryLayout[32];
        Parallel.For(0, results.Length, i => results[i] = index.GetLayout(closed));
        Assert.That(results.All(r => ReferenceEquals(r, results[0])), Is.True);
        definition.InjectFieldContext("Extra", _app.SystemTypes.SystemInt32Type, FieldAttributes.Public);
        Assert.That(index.GetLayout(closed), Is.SameAs(results[0]));
        index.Clear();
        var updated = index.GetLayout(closed);
        Assert.That(updated, Is.Not.SameAs(results[0]));
        Assert.That(updated.InstanceFields.Any(f => f.Field.Name == "Extra"), Is.True);
        Assert.That(MetadataQueryIndex.GetOrCreate(_app).FindFieldAtOffset(closed, 32, false)?.Name, Is.EqualTo("Extra"));
    }

    [Test]
    public void ArraysHaveVariableSizeAndKnownElementStride()
    {
        var layout = TypeMemoryLayoutIndex.GetOrCreate(_app).GetLayout(new SzArrayTypeAnalysisContext(_app.SystemTypes.SystemInt32Type));
        Assert.That(layout.IsVariableSize, Is.True);
        Assert.That(layout.InstanceSize, Is.Null);
        Assert.That(layout.ArrayDataOffset, Is.EqualTo(32));
        Assert.That(layout.ArrayElementStride, Is.EqualTo(4));
    }

    [Test]
    public void StaticStorageIsSeparateAndConstantsHaveNoStorage()
    {
        var definition = Generic();
        definition.InjectFieldContext("Shared", _app.SystemTypes.SystemStringType, FieldAttributes.Public | FieldAttributes.Static);
        definition.InjectFieldContext("Constant", _app.SystemTypes.SystemInt32Type, FieldAttributes.Public | FieldAttributes.Static | FieldAttributes.Literal);
        var closed = new GenericInstanceTypeAnalysisContext(definition, [_app.SystemTypes.SystemStringType]);
        var layout = TypeMemoryLayoutIndex.GetOrCreate(_app).GetLayout(closed);
        Assert.That(layout.StaticFields.Select(f => f.Field.Name), Is.EqualTo(new[] { "Shared" }));
        Assert.That(layout.FindFieldAtOffset(0, true)?.Name, Is.EqualTo("Shared"));
        Assert.That(layout.FindFieldAtOffset(0, false), Is.Null);
    }

    [Test]
    public void ForeignWidthDoesNotReuseNativeStructSize()
    {
        var vector = _app.AllTypes.First(t => t.FullName == "UnityEngine.Vector3");
        var index = TypeMemoryLayoutIndex.GetOrCreate(_app);
        Assert.That(index.GetLayout(vector, 8).InstanceSize, Is.EqualTo(12));
        Assert.That(index.GetLayout(vector, 4).InstanceSize, Is.Null);
        var definition = Generic();
        definition.InjectFieldContext("Tail", _app.SystemTypes.SystemInt32Type, FieldAttributes.Public);
        var closed = new GenericInstanceTypeAnalysisContext(definition, [vector]);
        var layout = index.GetLayout(closed, 4);
        Assert.That(layout.InstanceFields.Single(f => f.Field.Name == "Tail").Offset, Is.Null);
    }

    [Test]
    public void UnsupportedGenericBaseDoesNotProveDerivedOffsets()
    {
        var parent = Generic();
        parent.Attributes = TypeAttributes.Public | TypeAttributes.ExplicitLayout;
        var child = Generic();
        child.BaseType = new GenericInstanceTypeAnalysisContext(parent, [child.GenericParameters[0]]);
        var layout = TypeMemoryLayoutIndex.GetOrCreate(_app).GetLayout(new GenericInstanceTypeAnalysisContext(child, [_app.SystemTypes.SystemInt64Type]));
        Assert.That(layout.InstanceFields.All(f => f.Offset == null), Is.True);
    }

    [Test]
    public void CyclicBaseHierarchyIsUnknownWithoutEnteringRawLayoutRecursion()
    {
        var a = Generic();
        var b = Generic();
        var closedA = new GenericInstanceTypeAnalysisContext(a, [_app.SystemTypes.SystemInt64Type]);
        var closedB = new GenericInstanceTypeAnalysisContext(b, [_app.SystemTypes.SystemInt64Type]);
        a.BaseType = closedB;
        b.BaseType = closedA;
        var layout = TypeMemoryLayoutIndex.GetOrCreate(_app).GetLayout(closedA);
        Assert.That(layout.UnknownReasons, Has.Some.Contains("Cyclic"));
        Assert.That(layout.InstanceFields.All(f => f.Offset == null), Is.True);
    }
}
