using System;
using System.Linq;
using System.Reflection;
using System.Threading.Tasks;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Tests.Analysis;

public class HelperSemanticBindingTests
{
    private delegate object? Exchange(ref object? location, object? replacement, object? comparand);

    [Test]
    public void CachedNativeProofBindsAfterManagedTypesArriveAndExecutesReferenceCas()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var type = app.SystemTypes.SystemObjectType;
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "ReferenceCas" + Guid.NewGuid().ToString("N"),
            type, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", type, MethodAttributes.Public | MethodAttributes.Static,
            new ByRefTypeAnalysisContext(type), type, type);
        var args = method.Parameters.Select((p, i) => new LocalVariable(p.ParameterName, new Register(null, "X" + i),
            i == 0 ? null : p.ParameterType) { ParameterIndex = i }).ToArray();
        var result = new LocalVariable("previous", new Register(null, "RESULT"));
        var summary = OutlinedAtomicHelperTests.Summary()!;
        var call = new Instruction(0, OpCode.Call, new Immediate(0x1000), result, args[0], args[1], args[2])
            { NativeHelperSummary = summary, NativePrototype = summary.Prototype, Address = 0x5000 };
        method.ParameterLocals = args.ToList(); method.Locals = [.. args, result]; method.AnalysisWarnings = [];
        method.ControlFlowGraph = new([call, new(1, OpCode.Return, result)]);
        KeyFunctionRecovery.Run(method);
        Assert.That(call.Operands[0], Is.TypeOf<Immediate>(), "A native address cannot prove the managed pointee type.");
        args[0].Type = method.Parameters[0].ParameterType;
        KeyFunctionRecovery.Run(method);
        Assert.That(call.Operands[0], Is.InstanceOf<MethodAnalysisContext>());
        Assert.That(((MethodAnalysisContext)call.Operands[0]).Name, Is.EqualTo("CompareExchange"));
        Assert.That(call.Operands[2], Is.SameAs(args[0]), "Do not exchange a copy of the caller's storage.");
        var harness = new AggregateExecutionHarness(app);
        var run = harness.Emit(method).GetMethod("Run")!.CreateDelegate<Exchange>();
        var a = new object(); var b = new object(); object? cell = a;
        Assert.That(run(ref cell, b, null), Is.SameAs(a)); Assert.That(cell, Is.SameAs(a));
        Assert.That(run(ref cell, b, a), Is.SameAs(a)); Assert.That(cell, Is.SameAs(b));
        Assert.That(run(ref cell, null, b), Is.SameAs(b)); Assert.That(cell, Is.Null);
        // Contended updates use only the generated CAS to read/write the shared reference.
        cell = new Counter(0);
        Parallel.For(0, 4, _ =>
        {
            for (var n = 0; n < 1000; n++)
            {
                object? old;
                do { old = run(ref cell, null, null); }
                while (!ReferenceEquals(run(ref cell, new Counter(((Counter)old!).Value + 1), old), old));
            }
        });
        Assert.That(((Counter)cell!).Value, Is.EqualTo(4000));
    }
    private sealed record Counter(int Value);
}
