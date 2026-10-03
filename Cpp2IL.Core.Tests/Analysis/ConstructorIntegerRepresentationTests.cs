using System;
using System.Linq;
using System.Reflection;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public partial class InlinedConstructorRecoveryTests
{
    [TestCase(false)] [TestCase(true)]
    public void ConstructorArgumentsWithOppositeIntegerSignednessKeepAllBits(bool unsignedParameter)
    {
        var t = _app.SystemTypes;
        var expected32 = unsignedParameter ? t.SystemUInt32Type : t.SystemInt32Type;
        var expected64 = unsignedParameter ? t.SystemUInt64Type : t.SystemInt64Type;
        var actual32 = unsignedParameter ? t.SystemInt32Type : t.SystemUInt32Type;
        var actual64 = unsignedParameter ? t.SystemInt64Type : t.SystemUInt64Type;
        var f = Build(fieldTypes: [expected32, expected64, t.SystemObjectType]);
        f.Parameters[0].Type = f.Caller.Parameters[0].ParameterType = actual32;
        f.Parameters[1].Type = f.Caller.Parameters[1].ParameterType = actual64;
        var summary = Summary(f); Assert.That(summary, Is.Not.Null);
        Assert.That(ObjectConstructionRecovery.Run(f.Caller, m => ReferenceEquals(m, f.Ctor) ? summary : null), Is.True);
        var harness = new AggregateExecutionHarness(_app); var ctor = harness.Constructor(f.Ctor);
        for (var i = 0; i < 3; i++)
        {
            ctor.CilMethodBody!.Instructions.Add(CilOpCodes.Ldarg_0);
            ctor.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg, ctor.Parameters[i]);
            ctor.CilMethodBody.Instructions.Add(CilOpCodes.Stfld, ctor.DeclaringType!.Fields.Single(field => field.Name == f.Fields[i].Name));
        }
        ctor.CilMethodBody!.Instructions.Add(CilOpCodes.Ret);
        var run = harness.Emit(f.Caller).GetMethod("Run")!;
        ulong[] edges = [0, 1, 0x7fffffff, 0x80000000, uint.MaxValue, long.MaxValue, 0x8000000000000000UL, ulong.MaxValue];
        var random = new Random(377);
        for (var i = 0; i < 3000; i++)
        {
            var bytes = new byte[8]; random.NextBytes(bytes);
            var bits = i < edges.Length ? edges[i] : BitConverter.ToUInt64(bytes);
            object first = unsignedParameter ? (object)unchecked((int)bits) : (uint)bits;
            object second = unsignedParameter ? (object)unchecked((long)bits) : bits;
            var reference = new object(); var result = run.Invoke(null, [first, second, reference])!;
            var v32 = result.GetType().GetField("Field0")!.GetValue(result)!;
            var v64 = result.GetType().GetField("Field1")!.GetValue(result)!;
            Assert.That(unsignedParameter ? (uint)v32 : unchecked((uint)(int)v32), Is.EqualTo((uint)bits));
            Assert.That(unsignedParameter ? (ulong)v64 : unchecked((ulong)(long)v64), Is.EqualTo(bits));
            Assert.That(result.GetType().GetField("Field2")!.GetValue(result), Is.SameAs(reference));
        }
    }

    [TestCase("long")] [TestCase("short")] [TestCase("bool")] [TestCase("float")] [TestCase("object")]
    public void IntegerConstructorBindingDoesNotInventNarrowingOrOtherRepresentations(string kind)
    {
        var t = _app.SystemTypes; var f = Build();
        f.Parameters[0].Type = f.Caller.Parameters[0].ParameterType = kind switch
        {
            "long" => t.SystemInt64Type, "short" => t.SystemInt16Type, "bool" => t.SystemBooleanType,
            "float" => t.SystemSingleType, _ => t.SystemObjectType
        };
        var summary = Summary(f); Assert.That(summary, Is.Not.Null);
        var before = f.Caller.ControlFlowGraph!.Instructions.Select(i => i.ToString()).ToArray();
        Assert.That(ObjectConstructionRecovery.Run(f.Caller, _ => summary), Is.False);
        Assert.That(f.Caller.ControlFlowGraph.Instructions.Select(i => i.ToString()), Is.EqualTo(before));
    }
}
