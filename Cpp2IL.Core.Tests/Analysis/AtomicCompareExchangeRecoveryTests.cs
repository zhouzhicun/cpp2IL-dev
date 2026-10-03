using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Tests.Analysis;

public class AtomicCompareExchangeRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static LocalVariable L(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
    private MethodAnalysisContext Caller()
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "AtomicOwner", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        return owner.InjectMethodContext("Update", _app.SystemTypes.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static);
    }
    private static Instruction Call(LocalVariable result, IOperand location, IOperand value, IOperand comparand) =>
        new(1, OpCode.Call, new StringLiteral("il2cpp_codegen_atomic_compare_exchange"), result, location, value, comparand);

    [Test] public void ReferenceSlotUsesMatchingGenericInstantiationAndRetainsObservedResult()
    {
        var caller = Caller();
        var type = _app.SystemTypes.SystemStringType;
        var location = L("slot", new ByRefTypeAnalysisContext(type));
        var value = L("next", type); var expected = L("old", type); var result = L("observed");
        var call = Call(result, location, value, expected);
        KeyFunctionRecovery.RewriteCompareExchange(call, caller);
        Assert.That(call.Operands[0], Is.TypeOf<ConcreteGenericMethodAnalysisContext>());
        var target = (ConcreteGenericMethodAnalysisContext)call.Operands[0];
        Assert.That(target.MethodGenericParameters.Single(), Is.SameAs(type));
        Assert.That(((ByRefTypeAnalysisContext)target.Parameters[0].ParameterType).ElementType.FullName, Is.EqualTo(type.FullName));
        Assert.That(call.Operands.Skip(1), Is.EqualTo(new IOperand[] { result, location, value, expected }));
        Assert.That(result.Type, Is.SameAs(type));
        Assert.That(call.CallArgumentLayout, Is.EqualTo(CallArgumentLayout.Signature));
    }

    [Test] public void IntegerSlotKeepsTheIntegerCompareExchangeOverload()
    {
        var caller = Caller(); var type = _app.SystemTypes.SystemInt64Type;
        var call = Call(L("observed"), L("slot", new ByRefTypeAnalysisContext(type)), L("next", type), L("old", type));
        KeyFunctionRecovery.RewriteCompareExchange(call, caller);
        Assert.That(call.Operands[0], Is.InstanceOf<MethodAnalysisContext>());
        var target = (MethodAnalysisContext)call.Operands[0];
        Assert.That(target.GenericParameters, Is.Empty);
        Assert.That(target.ReturnType.FullName, Is.EqualTo(type.FullName));
        Assert.That(target.Parameters[1].ParameterType.FullName, Is.EqualTo(type.FullName));
    }

    [TestCase(4,"System.Int32",true)] [TestCase(8,"System.Int64",true)]
    [TestCase(4,"System.Int64",false)] [TestCase(8,"System.Int32",false)]
    [TestCase(4,"System.String",false)] [TestCase(8,"System.String",true)]
    public void ProvenNativeWidthMustMatchTheActualManagedSlot(int bytes,string name,bool accepted)
    {
        var caller=Caller();var t=_app.SystemTypes;
        var type=name=="System.Int32"?t.SystemInt32Type:name=="System.Int64"?t.SystemInt64Type:t.SystemStringType;
        var call=Call(L("observed"),L("slot",new ByRefTypeAnalysisContext(type)),L("next",type),L("old",type));
        call.NativeHelperSummary=new(new NativeCallPrototype("test",NativeAbiType.Pointer,NativeAbiType.Pointer,NativeAbiType.Pointer,NativeAbiType.Pointer),[],NativeHelperKind.AtomicCompareExchange)
            {AtomicAccessBytes=bytes};
        KeyFunctionRecovery.RewriteCompareExchange(call,caller);
        Assert.That(call.Operands[0] is MethodAnalysisContext,Is.EqualTo(accepted));
        Assert.That(call.NativeHelperSummary.AtomicAccessBytes,Is.EqualTo(bytes));
    }

    [Test] public void StaticFieldIsPassedByAddressWithoutAnIntermediateObjectSlot()
    {
        var caller = Caller();
        // Use a native metadata offset: injected fields intentionally have no proven native layout.
        var field = _app.AllTypes.Where(t => t.GenericParameters.Count == 0).SelectMany(t => t.Fields)
            .First(f => f.IsStatic && f.BackingData?.FieldOffset == 0 && !f.FieldType.IsValueType
                && f.FieldType.FullName == "System.String");
        var owner = field.DeclaringType;
        var storage = L("storage", new StaticFieldStorageTypeAnalysisContext(owner, owner.DeclaringAssembly));
        var call = Call(L("observed"), storage, L("next", field.FieldType), L("old", field.FieldType));
        KeyFunctionRecovery.RewriteCompareExchange(call, caller);
        Assert.That(call.Operands[0], Is.TypeOf<ConcreteGenericMethodAnalysisContext>());
        Assert.That(call.Operands[2], Is.TypeOf<AddressOf>());
        Assert.That(((FieldReference)((AddressOf)call.Operands[2]).Target).Field, Is.SameAs(field));
    }

    [Test] public void UnknownStorageDoesNotExchangeAnInventedLocal()
    {
        var caller = Caller(); var location = L("unknown");
        var call = Call(L("result"), location, L("next", _app.SystemTypes.SystemStringType), L("old", _app.SystemTypes.SystemStringType));
        KeyFunctionRecovery.RewriteCompareExchange(call, caller);
        Assert.That(call.Operands[0], Is.TypeOf<StringLiteral>());
        Assert.That(call.Operands[2], Is.SameAs(location));
    }

    [Test] public void ExchangeDoesNotReplaceOrBypassTheCallersRetryLoop()
    {
        var caller = Caller(); var type = _app.SystemTypes.SystemStringType;
        var expected = L("old", type); var observed = L("observed", type); var next = L("next", type); var condition = L("retry");
        var snapshot = new Instruction(0, OpCode.Move, expected, observed);
        var call = Call(observed, L("slot", new ByRefTypeAnalysisContext(type)), next, expected);
        var compare = new Instruction(2, OpCode.CheckNotEqual, condition, observed, expected);
        var branch = new Instruction(3, OpCode.ConditionalJump, snapshot, condition);
        caller.ControlFlowGraph = new ISILControlFlowGraph([snapshot, call, compare, branch, new(4, OpCode.Return)]);
        KeyFunctionRecovery.Run(caller);
        Assert.That(call.Operands[0], Is.TypeOf<ConcreteGenericMethodAnalysisContext>());
        Assert.That(compare.Operands.Skip(1), Is.EqualTo(new[] { observed, expected }));
        // CFG construction replaces instruction targets with blocks before recovery runs.
        Assert.That(branch.Operands[0], Is.InstanceOf<Block>());
        Assert.That(((Block)branch.Operands[0]).Instructions, Does.Contain(snapshot));
        Assert.That(caller.ControlFlowGraph.Instructions, Does.Contain(call).And.Contain(branch));
    }
}
