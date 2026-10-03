using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Tests.Analysis;

public class NestedValueLayoutTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    private GenericInstanceTypeAnalysisContext Record(params TypeAnalysisContext[] members)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Record" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        for (var i = 0; i < members.Length; i++) owner.InjectFieldContext("Member" + i, members[i], FieldAttributes.Public);
        return new GenericInstanceTypeAnalysisContext(owner, []);
    }

    [TestCase(1, 3)] [TestCase(2, 3)] [TestCase(4, 3)] [TestCase(4, 4)] [TestCase(8, 3)]
    public void AnArrayOfFieldsRetainsMemberAlignmentRatherThanAggregateSize(int width, int count)
    {
        var member = width switch { 1 => _app.SystemTypes.SystemByteType, 2 => _app.SystemTypes.SystemInt16Type,
            4 => _app.SystemTypes.SystemSingleType, _ => _app.SystemTypes.SystemDoubleType };
        var payload = Record(Enumerable.Repeat(member, count).ToArray());
        var outer = Record(_app.SystemTypes.SystemByteType, payload, _app.SystemTypes.SystemByteType);
        Assert.That(TypeSizes.SizeAndAlignment(payload, 8), Is.EqualTo(((long)width * count, (long)width)));
        Assert.That(GenericInstanceFieldLayout.Layout(outer, 8).Select(f => f.Offset),
            Is.EqualTo(new long[] { 0, width, width * (count + 1) }));
        Assert.That(TypeSizes.UnboxedSize(outer, 8), Is.EqualTo(width * (count + 2)));
    }

    [TestCase("UnityEngine.Vector2", 8)] [TestCase("UnityEngine.Vector3", 12)]
    [TestCase("UnityEngine.Vector4", 16)] [TestCase("UnityEngine.Color", 16)]
    public void MetadataBackedRecordsAndClosedNullableAgreeOnNestedOffsets(string name, int size)
    {
        var payload = _app.AllTypes.Single(t => t.FullName == name);
        Assert.That(TypeSizes.SizeAndAlignment(payload, 8), Is.EqualTo(((long)size, 4L)));
        var nullableDefinition = _app.AllTypes.Single(t => t.FullName == "System.Nullable`1");
        var nullable = new GenericInstanceTypeAnalysisContext(nullableDefinition, [payload]);
        Assert.That(TypeSizes.UnboxedSize(nullable, 8), Is.EqualTo(size + 4));
        var fields = GenericInstanceFieldLayout.Layout(nullable, 8).ToArray();
        // Older corlibs put the value before the flag. Field order comes from this binary's metadata.
        var valueFirst = fields[0].Type == payload;
        Assert.That(fields.Select(f => f.Offset), Is.EqualTo(new long[] { 0, valueFirst ? size : 4 }));
        Assert.That(fields.Single(f => f.Type == payload).Offset, Is.EqualTo(valueFirst ? 0 : 4));
        Assert.That(GenericInstanceFieldLayout.FindFieldAtOffset(nullableDefinition, valueFirst ? 0 : 4, [payload]),
            Is.SameAs(nullableDefinition.Fields.Single(f => f.Name == "value")));
        Assert.That(GenericInstanceFieldLayout.FindFieldAtOffset(nullableDefinition, valueFirst ? 4 : 8, [payload]), Is.Null);
    }

    [TestCase(4)] [TestCase(8)]
    public void RecursiveAndStaticFieldsDoNotIntroducePointerSizedAlignment(int pointerSize)
    {
        var inner = Record(_app.SystemTypes.SystemInt16Type, _app.SystemTypes.SystemByteType);
        ((InjectedTypeAnalysisContext)inner.GenericType).InjectFieldContext("Global", _app.SystemTypes.SystemDoubleType, FieldAttributes.Public | FieldAttributes.Static);
        var middle = Record(_app.SystemTypes.SystemByteType, inner);
        var outer = Record(_app.SystemTypes.SystemByteType, middle);
        Assert.That(TypeSizes.SizeAndAlignment(inner, pointerSize), Is.EqualTo((4L, 2L)));
        Assert.That(TypeSizes.SizeAndAlignment(middle, pointerSize), Is.EqualTo((6L, 2L)));
        Assert.That(TypeSizes.SizeAndAlignment(outer, pointerSize), Is.EqualTo((8L, 2L)));
        Assert.That(GenericInstanceFieldLayout.Layout(outer, pointerSize).Last().Offset, Is.EqualTo(2));
    }

    [TestCase(false)] [TestCase(true)]
    public void UnknownAndExplicitNestedLayoutsDoNotSupplyAnInventedAlignment(bool explicitLayout)
    {
        TypeAnalysisContext inner = explicitLayout ? Record(_app.SystemTypes.SystemInt64Type) :
            new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Unknown", _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public);
        if (explicitLayout) inner.OverrideAttributes = TypeAttributes.Public | TypeAttributes.ExplicitLayout;
        Assert.That(TypeSizes.SizeAndAlignment(inner, 8), Is.Null);
        Assert.That(TypeSizes.UnboxedSize(Record(_app.SystemTypes.SystemByteType, inner), 8), Is.Zero);
    }

    [Test]
    public void MalformedRecursiveValueTypeTerminatesWithoutAStorageGuess()
    {
        var record = Record(_app.SystemTypes.SystemInt32Type);
        ((InjectedTypeAnalysisContext)record.GenericType).InjectFieldContext("Recursive", record, FieldAttributes.Public);
        Assert.That(TypeSizes.SizeAndAlignment(record, 8), Is.Null);
        Assert.That(TypeSizes.UnboxedSize(record, 8), Is.Zero);
    }

    [TestCase(1)] [TestCase(4)] [TestCase(8)]
    public void DerivedFieldsUseTheOccupiedBaseExtentBeforeTheirOwnAlignment(int alignment)
    {
        var baseType = _app.AllTypes.Single(t => t.FullName == "UnityEngine.Events.PersistentCall");
        var pointerSize = _app.Binary.PointerSizeBytes;
        var last = baseType.Fields.Where(f => !f.IsStatic).MaxBy(f => f.BackingData!.FieldOffset)!;
        Assert.That(last.FieldType.IsEnumType, Is.True);
        Assert.That(last.BackingData!.FieldOffset + 4, Is.LessThan(baseType.Definition!.RawSizes!.instance_size));
        var occupied = last.BackingData.FieldOffset + 4L;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Derived" + alignment,
            baseType, TypeAttributes.Public);
        var memberType = alignment switch { 1 => _app.SystemTypes.SystemByteType, 4 => _app.SystemTypes.SystemSingleType,
            _ => _app.SystemTypes.SystemDoubleType };
        var member = owner.InjectFieldContext("Extra", memberType, FieldAttributes.Public);
        var derived = new GenericInstanceTypeAnalysisContext(owner, []);
        var expected = (occupied + alignment - 1) / alignment * alignment;
        Assert.That(GenericInstanceFieldLayout.Layout(derived, pointerSize).Single().Offset, Is.EqualTo(expected));
        Assert.That(GenericInstanceFieldLayout.FindFieldAtOffset(owner, expected, []), Is.SameAs(member));
    }
}
