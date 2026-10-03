using System;
using System.Linq;
using System.Reflection;
using System.Threading;
using System.Threading.Tasks;
using AsmResolver.DotNet;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

// Exercises the entire new helper-summary path through a real CLR call. These
// tests do not substitute a C# implementation for the emitted method body.
public class AtomicHelperExecutionTests
{
    private ApplicationAnalysisContext app = null!;
    private delegate int Cas32(ref int location, int replacement, int comparand);
    private delegate long Cas64(ref long location, long replacement, long comparand);
    private sealed class IntCell { internal int Value; }
    private sealed class LongCell { internal long Value; }
    [OneTimeSetUp] public void Load() => app = TestGameLoader.LoadSimple2019Game();

    private Delegate Emit(int bytes, bool acquireRelease)
    {
        // Same assembler family as arm64_atomic_helper_oracle.py, decoded here
        // independently. Only the native summary supplies the helper identity.
        var size = bytes == 8 ? 0x40000000U : 0;
        var order = acquireRelease ? 0x8000U : 0;
        uint[] words = [0xD5033BBF, 0x885F7C08U | size | order,
            bytes == 8 ? 0xEB02011FU : 0x6B02011FU, 0x54000081,
            0x88097C01U | size | order, 0x35FFFF89, 0x14000002, 0xD5033F5F, 0xD5033BBF,
            bytes == 8 ? 0xAA0803E0U : 0x2A0803E0U, 0xD65F03C0];
        var native = Disassembler.Disassemble(words.SelectMany(BitConverter.GetBytes).ToArray(), 0x4000).ToList();
        var evidence = native.Select(i => i.ToString()).ToArray();
        var summary = Arm64NativeHelperSummary.Describe(native, (_, _) => [], _ => null);
        Assert.That(summary?.Kind, Is.EqualTo(NativeHelperKind.AtomicCompareExchange));
        Assert.That(summary!.AtomicAccessBytes, Is.EqualTo(bytes));

        var type = bytes == 4 ? app.SystemTypes.SystemInt32Type : app.SystemTypes.SystemInt64Type;
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "Cas" + Guid.NewGuid().ToString("N"),
            app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        TypeAnalysisContext[] parameters = [new ByRefTypeAnalysisContext(type), type, type];
        var method = owner.InjectMethodContext("Run", type, MethodAttributes.Public | MethodAttributes.Static, parameters);
        var args = parameters.Select((parameter, i) => new LocalVariable(method.Parameters[i].ParameterName,
            new Register(null, "X" + i), parameter) { ParameterIndex = i }).ToArray();
        var result = new LocalVariable("observed", new Register(null, "RESULT"));
        var call = new Instruction(0, OpCode.Call, new StringLiteral("unidentified_native_helper"), result, args[0], args[1], args[2])
        {
            Address = 0x1800, NativeHelperSummary = summary, NativePrototype = summary.Prototype
        };
        method.ParameterLocals = args.ToList(); method.Locals = [.. args, result]; method.AnalysisWarnings = [];
        method.ControlFlowGraph = new([call, new(1, OpCode.Return, result)]);
        KeyFunctionRecovery.Run(method);
        Assert.That(call.Operands[0], Is.InstanceOf<MethodAnalysisContext>());
        var target = (MethodAnalysisContext)call.Operands[0];
        Assert.That(target.DeclaringType!.FullName, Is.EqualTo("System.Threading.Interlocked"));
        Assert.That(target.Name, Is.EqualTo("CompareExchange"));
        Assert.That(target.ReturnType.FullName, Is.EqualTo(type.FullName));
        Assert.That(call.Operands[2], Is.SameAs(args[0]), "The byref must address caller storage, not a copied local.");
        Assert.That(call.CallArgumentLayout, Is.EqualTo(CallArgumentLayout.Signature));
        Assert.That(call.Address, Is.EqualTo(0x1800));
        Assert.That(native.Select(i => i.ToString()), Is.EqualTo(evidence));
        DeadCodeEliminator.Run(method.ControlFlowGraph);
        Assert.That(method.ControlFlowGraph.Instructions, Does.Contain(call));

        var harness = new AggregateExecutionHarness(app);
        var emitted = harness.Emit(method).GetMethod("Run")!;
        var il = harness.Owner.Methods.Single(m => m.Name == "Run").CilMethodBody!.Instructions;
        Assert.That(il.Count(i => i.OpCode == CilOpCodes.Call && i.Operand is IMethodDescriptor callee
            && callee.Name?.ToString() == "CompareExchange" && callee.DeclaringType?.FullName == "System.Threading.Interlocked"), Is.EqualTo(1));
        Assert.That(il.Any(i => i.OpCode == CilOpCodes.Ldind_I4 || i.OpCode == CilOpCodes.Ldind_I8
            || i.OpCode == CilOpCodes.Stind_I4 || i.OpCode == CilOpCodes.Stind_I8), Is.False,
            "The CAS must not degrade into separate ordinary loads/stores.");
        return bytes == 4 ? emitted.CreateDelegate<Cas32>() : emitted.CreateDelegate<Cas64>();
    }

    [TestCase(4, false)] [TestCase(4, true)] [TestCase(8, false)] [TestCase(8, true)]
    public void GeneratedCasReturnsObservedValueAndWritesOnlyWhenEqual(int bytes, bool acquireRelease)
    {
        var run = Emit(bytes, acquireRelease);
        var random = new Random(0xCA5);
        long[] edges = [0, 1, -1, int.MinValue, int.MaxValue, long.MinValue, long.MaxValue,
            0x5555555555555555L, unchecked((long)0xAAAAAAAAAAAAAAAAUL)];
        var cases = edges.Concat(Enumerable.Range(0, 250).Select(_ => unchecked((long)NextBits(random))));
        foreach (var initial in cases)
        foreach (var match in new[] { false, true })
        {
            var replacement = unchecked((long)NextBits(random));
            if (run is Cas32 narrow)
            {
                var cell = unchecked((int)initial); var before = cell;
                var observed = narrow(ref cell, unchecked((int)replacement), match ? before : before ^ 1);
                Assert.That(observed, Is.EqualTo(before));
                Assert.That(cell, Is.EqualTo(match ? unchecked((int)replacement) : before));
            }
            else
            {
                var cell = initial;
                var observed = ((Cas64)run)(ref cell, replacement, match ? initial : initial ^ 1);
                Assert.That(observed, Is.EqualTo(initial));
                Assert.That(cell, Is.EqualTo(match ? replacement : initial));
            }
        }
    }

    [TestCase(4, false)] [TestCase(4, true)] [TestCase(8, false)] [TestCase(8, true)]
    public void GeneratedCasPreservesEveryUpdateUnderActualContention(int bytes, bool acquireRelease)
    {
        var run = Emit(bytes, acquireRelease);
        var narrowCell = new IntCell(); var wideCell = new LongCell();
        const int threads = 4, updates = 5000;
        var retries = new int[threads];
        using var firstCompare = new Barrier(threads);
        using var timeout = new CancellationTokenSource(TimeSpan.FromSeconds(30));
        long Atomic(long replacement, long comparand) => run is Cas32 narrow
            ? narrow(ref narrowCell.Value, (int)replacement, (int)comparand)
            : ((Cas64)run)(ref wideCell.Value, replacement, comparand);
        var workers = Enumerable.Range(0, threads).Select(index => Task.Factory.StartNew(() =>
        {
            for (var n = 0; n < updates; n++)
            {
                // Every shared access goes through the generated method. The
                // first barrier forces all workers to compare against zero, so
                // at least three real compare failures must be observed.
                var expected = Atomic(0, 0);
                if (n == 0) firstCompare.SignalAndWait(timeout.Token);
                while (true)
                {
                    timeout.Token.ThrowIfCancellationRequested();
                    var observed = Atomic(expected + 1, expected);
                    if (observed == expected) break;
                    retries[index]++; expected = observed;
                }
            }
        }, CancellationToken.None, TaskCreationOptions.LongRunning, TaskScheduler.Default)).ToArray();
        try
        {
            Task.WaitAll(workers, timeout.Token);
            Assert.That(Atomic(0, 0), Is.EqualTo((long)threads * updates));
            Assert.That(retries.Sum(), Is.GreaterThanOrEqualTo(threads - 1));
        }
        finally { timeout.Cancel(); }
    }

    private static ulong NextBits(Random random)
    {
        Span<byte> bytes = stackalloc byte[8]; random.NextBytes(bytes);
        return BitConverter.ToUInt64(bytes);
    }
}
