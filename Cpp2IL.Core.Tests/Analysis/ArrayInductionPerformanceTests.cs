using System;
using System.Diagnostics;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;

namespace Cpp2IL.Core.Tests.Analysis;

public partial class ArrayInductionAddressRecoveryTests
{
    [Test]
    public void UnmatchedPhiCandidatesDoNotRebuildWholeMethodForEachCandidate()
    {
        long Measure(int count)
        {
            var flow = Build();
            // Keep a realistic loop CFG, with unrelated SSA joins but no recoverable address.
            flow.Header.Instructions.RemoveAll(i => i.OpCode == OpCode.Phi);
            for (var i = 0; i < count; i++)
            {
                var local = new LocalVariable("unrelated" + i, new Register(null, "u" + i));
                flow.Method.Locals.Add(local);
                flow.Header.Instructions.Insert(0, new(-1, OpCode.Phi, local, new Immediate(0), new Immediate(1)));
            }
            var start = GC.GetAllocatedBytesForCurrentThread();
            var timer = Stopwatch.StartNew();
            Assert.That(ArrayByteOffsetInductionRecovery.Run(flow.Method), Is.False);
            var allocated = GC.GetAllocatedBytesForCurrentThread() - start;
            TestContext.Out.WriteLine($"Phi candidates={count}, allocated={allocated}, elapsed={timer.Elapsed.TotalMilliseconds:F2} ms");
            return allocated;
        }
        Measure(10); // warmup
        var small = Measure(100);
        var large = Measure(400);
        // A 4x input increase must not cause quadratic whole-method snapshots (16x).
        Assert.That(large, Is.LessThan(small * 8));
    }
}
