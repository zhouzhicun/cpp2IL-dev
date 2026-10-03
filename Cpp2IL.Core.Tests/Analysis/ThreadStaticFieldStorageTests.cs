using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class ThreadStaticFieldStorageTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp]
    public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    [TestCase(0, "thread0")]
    [TestCase(8, "thread8")]
    [TestCase(4, null)]
    [TestCase(-1, null)]
    [TestCase(int.MaxValue, null)]
    public void TaggedOffsetsSelectOnlyThreadFields(long offset, string? expected)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "Statics", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        foreach (var (name, raw, attributes) in new[] {
            ("ordinary", 0, FieldAttributes.Static),
            ("instance", int.MinValue, FieldAttributes.Public),
            ("constant", int.MinValue, FieldAttributes.Static | FieldAttributes.Literal),
            ("thread0", int.MinValue, FieldAttributes.Static),
            ("thread8", int.MinValue + 8, FieldAttributes.Static),
            ("missing", -1, FieldAttributes.Static) })
            owner.Fields.Add(new InjectedFieldAnalysisContext(name, _app.SystemTypes.SystemObjectType, attributes, owner, raw));
        Assert.That(new ThreadStaticFieldStorageTypeAnalysisContext(owner).FindField(offset)?.Name, Is.EqualTo(expected));
    }
}
