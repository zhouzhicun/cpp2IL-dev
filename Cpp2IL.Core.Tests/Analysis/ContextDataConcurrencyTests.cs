using System.Threading.Tasks;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class ContextDataConcurrencyTests
{
    private sealed class Context : ContextWithDataStorage { }
    private sealed record Value(int Worker,int Index);

    [TestCase(2)] [TestCase(8)] [TestCase(16)]
    public void IndependentCacheWritersCanResizeReadAndReplaceConcurrently(int workers)
    {
        var context=new Context();
        Parallel.For(0,workers,worker=>
        {
            for(var index=0;index<10000;index++)
            {
                var key=worker+":"+(index%2048);var value=new Value(worker,index);
                context.PutExtraData(key,value);
                Assert.That(context.GetExtraData<Value>(key),Is.SameAs(value));
                context.PutExtraData("shared",value);
                Assert.That(context.GetExtraData<Value>("shared"),Is.Not.Null);
                Assert.That(context.GetExtraData<string>(key),Is.Null);
            }
        });
        for(var worker=0;worker<workers;worker++)
            for(var slot=0;slot<2048;slot++)
            {
                var value=context.GetExtraData<Value>(worker+":"+slot);
                Assert.That(value!.Worker,Is.EqualTo(worker));
                Assert.That(value.Index%2048,Is.EqualTo(slot));
            }
    }

    [Test]
    public void NullAndCaseSensitiveKeysKeepTheirExistingContract()
    {
        var context=new Context();context.PutExtraData("A","first");context.PutExtraData("a","second");
        Assert.That(context.GetExtraData<string>("A"),Is.EqualTo("first"));
        Assert.That(context.GetExtraData<string>("a"),Is.EqualTo("second"));
        context.PutExtraData<string>("A",null!);
        Assert.That(context.GetExtraData<string>("A"),Is.Null);
        Assert.That(context.GetExtraData<string>("missing"),Is.Null);
    }
}
