using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Tests.Analysis;

public class Arm64HfaLayoutTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private GenericInstanceTypeAnalysisContext Aggregate(params TypeAnalysisContext[] fields)
    {
        var type = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Record" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        for (var i = 0; i < fields.Length; i++) type.InjectFieldContext("Member" + i, fields[i], FieldAttributes.Public);
        return new GenericInstanceTypeAnalysisContext(type, []);
    }

    [TestCase(1, false)] [TestCase(2, false)] [TestCase(3, false)] [TestCase(4, false)]
    [TestCase(1, true)] [TestCase(2, true)] [TestCase(3, true)] [TestCase(4, true)]
    public void ParameterAndReturnUseTheSameLayout(int count, bool wide)
    {
        var scalar = wide ? _app.SystemTypes.SystemDoubleType : _app.SystemTypes.SystemSingleType;
        var type = Aggregate(Enumerable.Repeat(scalar, count).ToArray());
        var owner = (InjectedTypeAnalysisContext)type.GenericType;
        var method = owner.InjectMethodContext("Flow", type, MethodAttributes.Static,
            _app.SystemTypes.SystemObjectType, type, scalar, _app.SystemTypes.SystemBooleanType);
        var abi = new Arm64CallingConventionResolver(); var args = abi.ResolveForManaged(method);
        Assert.That(Arm64HfaLayout.Get(type)!.Count, Is.EqualTo(count));
        Assert.That(args.Select(a => ((Register)a).Name), Is.EqualTo(new[] { "X0", "V0", "V" + count, "X1", "X2" }));
        Assert.That(abi.ReturnRegister(method).Name, Is.EqualTo("V0"));
        Assert.That(abi.ReturnsInRegisterPair(method), Is.False); Assert.That(abi.ReturnsViaHiddenBuffer(method), Is.False);
        Assert.That(abi.HfaLanes(method.Parameters[1]), Is.EqualTo(count));
    }

    [TestCase(false)] [TestCase(true)]
    public void NestedLeavesRetainPathsAndAWholeSpilledAggregateRetainsMemorySize(bool wide)
    {
        var scalar = wide ? _app.SystemTypes.SystemDoubleType : _app.SystemTypes.SystemSingleType;
        var nested = Aggregate(Aggregate(scalar, scalar), scalar);
        var layout = Arm64HfaLayout.Get(nested)!;
        Assert.That(layout.Select(l => l.Path.Count), Is.EqualTo(new[] { 2, 2, 1 }));
        Assert.That(layout.Select(l => l.Offset), Is.EqualTo(new long[] { 0, wide ? 8 : 4, wide ? 16 : 8 }));
        var owner = (InjectedTypeAnalysisContext)nested.GenericType;
        var method = owner.InjectMethodContext("Many", nested, MethodAttributes.Static, nested, nested, nested, scalar, _app.SystemTypes.SystemInt32Type);
        var args = new Arm64CallingConventionResolver().ResolveForManaged(method);
        Assert.That(((Register)args[0]).Name, Is.EqualTo("V0")); Assert.That(((Register)args[1]).Name, Is.EqualTo("V3"));
        Assert.That(((StackOffset)args[2]).Offset, Is.Zero);
        Assert.That(((StackOffset)args[3]).Offset, Is.EqualTo(wide ? 24 : 16));
        Assert.That(((Register)args[4]).Name, Is.EqualTo("X0")); Assert.That(((Register)args[5]).Name, Is.EqualTo("X1"));
    }

    [TestCase("mixed_float")] [TestCase("integer")] [TestCase("five")] [TestCase("reference")] [TestCase("explicit")]
    [TestCase("unknown")] [TestCase("primitive")]
    public void UnprovedOrNonHomogeneousTypesAreNotHfa(string shape)
    {
        TypeAnalysisContext type = shape switch {
            "mixed_float" => Aggregate(_app.SystemTypes.SystemSingleType, _app.SystemTypes.SystemDoubleType),
            "integer" => Aggregate(_app.SystemTypes.SystemSingleType, _app.SystemTypes.SystemInt32Type),
            "five" => Aggregate(Enumerable.Repeat(_app.SystemTypes.SystemSingleType, 5).ToArray()),
            "reference" => Aggregate(_app.SystemTypes.SystemObjectType),
            "unknown" => new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Unknown", _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public),
            "primitive" => _app.SystemTypes.SystemDoubleType,
            _ => Aggregate(_app.SystemTypes.SystemSingleType, _app.SystemTypes.SystemSingleType) };
        if (shape == "explicit") type.OverrideAttributes = TypeAttributes.Public | TypeAttributes.ExplicitLayout;
        Assert.That(Arm64HfaLayout.Get(type), Is.Null);
    }

    [TestCase(false)] [TestCase(true)]
    public void EntryMapsNestedRegisterOrStackLanesAndKeepsTheirIndependentValues(bool stacked)
    {
        var scalar = _app.SystemTypes.SystemDoubleType;
        var type = Aggregate(Aggregate(scalar, scalar), scalar);
        var owner = (InjectedTypeAnalysisContext)type.GenericType;
        var method = owner.InjectMethodContext("Read", scalar, MethodAttributes.Static, type);
        method.ParameterOperands = stacked ? [new StackOffset(16), new Register(null, "X0")]
            : new Arm64CallingConventionResolver().ResolveForManaged(method).ToList();
        method.ParameterLocals = []; method.Locals = [];
        var instructions = new List<Instruction>();
        for (var i = 0; i < 3; i++)
        {
            var input = new LocalVariable("lane" + i, new Register(null, stacked ? "stack_" + (16 + 8 * i).ToString("X") : "V" + i));
            var output = new LocalVariable("value" + i, new Register(null, "OUT" + i), scalar);
            method.Locals.AddRange([input, output]);
            instructions.Add(new(i, OpCode.Move, output, input)
                { MemoryAccessSize = stacked ? 8 : 0, NativeMemoryAccess = stacked ? new(8,64,false,true,false) : null });
        }
        method.ControlFlowGraph = new ISILControlFlowGraph(instructions);
        HfaParameterRecovery.Run(method, new Arm64CallingConventionResolver());
        Assert.That(instructions.All(i => i.Operands[1] is FieldReference), Is.True);
        Assert.That(method.ParameterLocals.Single().Name, Is.EqualTo(method.Parameters[0].ParameterName));
        Assert.That(method.ControlFlowGraph.EntryBlock.Instructions, Is.Empty);
        Assert.That(method.ControlFlowGraph.EntryBlock.Successors.Single().Instructions.Count(i => i.Operands.Any(o => o is AddressOf)), Is.EqualTo(2));
    }

    [TestCase(false)] [TestCase(true)]
    public void GeneralPackRetainsEveryMemberWhenNoConstructorOrVectorIdiomExists(bool wide)
    {
        var scalar = wide ? _app.SystemTypes.SystemDoubleType : _app.SystemTypes.SystemSingleType;
        var type = Aggregate(Aggregate(scalar, scalar), scalar);
        var method = ((InjectedTypeAnalysisContext)type.GenericType).InjectMethodContext("Flow", type, MethodAttributes.Static);
        var result = new LocalVariable("result", new Register(null, "RESULT"), type);
        IOperand[] values = wide ? [new DoubleLiteral(1), new DoubleLiteral(-2), new DoubleLiteral(3)] : [new FloatLiteral(1), new FloatLiteral(-2), new FloatLiteral(3)];
        var pack = new Instruction(0, OpCode.PackFloatAggregate, result, type, values[0], values[1], values[2]);
        method.ControlFlowGraph = new ISILControlFlowGraph([pack, new(1, OpCode.Return, result)]); method.Locals = [result]; method.ParameterLocals = [];
        Assert.That(pack.SourcesAndConstants, Is.EquivalentTo(values));
        Assert.That(HfaValueRecovery.Run(method), Is.True);
        var writes = method.ControlFlowGraph.Instructions.Where(i => i is { OpCode: OpCode.Move, Operands: [FieldReference, _] }).ToArray();
        Assert.That(writes.Length, Is.EqualTo(3)); Assert.That(writes.Select(i => i.Operands[1]), Is.EqualTo(values));
        Assert.That(pack.OpCode, Is.EqualTo(OpCode.Move)); Assert.That(HfaValueRecovery.Run(method), Is.False);
    }
}
