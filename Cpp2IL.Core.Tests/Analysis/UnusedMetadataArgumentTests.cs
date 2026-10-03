using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
namespace Cpp2IL.Core.Tests.Analysis;
public class UnusedMetadataArgumentTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private InjectedTypeAnalysisContext Owner() => new(_app.Assemblies.First(), "Independent", "MetadataArguments" + Guid.NewGuid().ToString("N"), _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
    private static LocalVariable L(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
    private MethodAnalysisContext Method(InjectedTypeAnalysisContext owner, string name, TypeAnalysisContext result, params TypeAnalysisContext[] args) => owner.InjectMethodContext(name, result, MethodAttributes.Public | MethodAttributes.Static, args);
    private TypeAnalysisContext Metadata(string kind, InjectedTypeAnalysisContext owner, MethodAnalysisContext method) => kind switch
    {
        "method" => new RuntimeMethodInfoAnalysisContext(method, owner.DeclaringAssembly),
        "field" => new RuntimeFieldInfoAnalysisContext(owner.InjectFieldContext("Field", _app.SystemTypes.SystemInt32Type, FieldAttributes.Public), owner.DeclaringAssembly),
        "class" => new RuntimeClassTypeAnalysisContext(owner, owner.DeclaringAssembly),
        "type-context" => new RgctxTableTypeAnalysisContext(owner, owner.DeclaringAssembly),
        "method-context" => new MethodRgctxTableTypeAnalysisContext(method, owner.DeclaringAssembly),
        _ => new StaticFieldStorageTypeAnalysisContext(owner, owner.DeclaringAssembly)
    };
    private static void SetBody(MethodAnalysisContext method, List<Instruction> body)
    {
        for (var i = 0; i < body.Count; i++) body[i].Index = i;
        method.ControlFlowGraph = new ISILControlFlowGraph(body); method.AnalysisWarnings = [];
        method.Locals = body.SelectMany(MatchContext.ReadLocals).Concat(body.Select(i => i.Destination).OfType<LocalVariable>()).Concat(method.ParameterLocals).Distinct().ToList();
    }
    [Test]
    public void MetadataAddressDefaultsPreserveManagedCallEffects([Values("method", "field", "class", "type-context", "method-context", "static-storage")] string kind, [Values("direct", "copy", "phi")] string form) => Execute(kind, form);
    [TestCase("direct")] [TestCase("copy")]
    public void HiddenMethodInfoIsNotAUserManagedArgument(string form) => Execute("hidden", form);
    private void Execute(string kind, string form)
    {
        var owner = Owner(); var t = _app.SystemTypes;
        var method = Method(owner, "Run", t.SystemStringType, t.SystemInt64Type, t.SystemStringType, t.SystemBooleanType);
        var producer = Method(owner, "Producer", t.SystemInt64Type, t.SystemInt64Type);
        var target = Method(owner, "Consume", t.SystemStringType, t.SystemStringType, t.SystemStringType);
        var number = L(method.Parameters[0].ParameterName, t.SystemInt64Type); number.ParameterIndex = 0;
        var kept = L(method.Parameters[1].ParameterName, t.SystemStringType); kept.ParameterIndex = 1;
        var choose = L(method.Parameters[2].ParameterName, t.SystemBooleanType); choose.ParameterIndex = 2;
        method.ParameterLocals = [number, kept, choose];
        var produced = L("PRODUCED", t.SystemInt64Type); var result = L("RESULT", t.SystemStringType);
        var producerCall = new Instruction(-1, OpCode.Call, producer, produced, number); List<Instruction> body = [producerCall]; IOperand value;
        if (kind == "hidden") { var hidden = L("METHOD_INFO", t.SystemStringType); hidden.IsMethodInfo = true; method.ParameterLocals.Add(hidden); value = hidden; }
        else value = Metadata(kind, owner, producer);
        if (form == "copy") { var copy = L("COPY", t.SystemStringType); body.Add(new(-1, OpCode.Move, copy, value)); value = copy; }
        if (form == "phi")
        {
            var left = L("LEFT", t.SystemStringType); var right = L("RIGHT", t.SystemStringType); var merged = L("MERGED", t.SystemStringType);
            var rightMove = new Instruction(-1, OpCode.Move, right, Metadata(kind, owner, target)); var phi = new Instruction(-1, OpCode.Phi, merged, left, right);
            body.AddRange([new(-1, OpCode.ConditionalJump, rightMove, choose), new(-1, OpCode.Move, left, value), new(-1, OpCode.Jump, phi), rightMove, phi]); value = merged;
        }
        var call = new Instruction(-1, OpCode.Call, target, result, value, kept); body.AddRange([call, new(-1, OpCode.Return, result)]); SetBody(method, body);
        var queried = new List<int>();
        Assert.That(UnusedArgumentRecovery.Run(method, new(), (callee, register) => { Assert.That(callee, Is.SameAs(target)); queried.Add(register); return register == 0; }), Is.True);
        Assert.That(queried, Is.EqualTo(new[] { 0 })); Assert.That(call.Operands[2], Is.EqualTo(new Immediate(0))); Assert.That(call.Operands[3], Is.SameAs(kept));
        Assert.That(UnusedArgumentRecovery.Run(method, new(), (_, _) => throw new Exception("idempotence")), Is.False);
        for (var i = 0; i < 4; i++) DeadCodeEliminator.Run(method);
        SsaForm.Remove(method); CopyCoalescer.Run(method); Simplifier.Simplify(method); DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        Assert.That(method.ControlFlowGraph!.Instructions.Contains(producerCall), Is.True);
        var harness = new AggregateExecutionHarness(_app); var pd = harness.Method(producer); var td = harness.Method(target); var module = harness.Owner.DeclaringModule!;
        var counter = new FieldDefinition("Counter", AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes.Public | AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes.Static, new FieldSignature(module.CorLibTypeFactory.Int32)); harness.Owner.Fields.Add(counter);
        void Mark(CilInstructionCollection il, int digit) { il.Add(CilOpCodes.Ldsfld, counter); il.Add(CilOpCodes.Ldc_I4, 10); il.Add(CilOpCodes.Mul); il.Add(CilOpCodes.Ldc_I4, digit); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stsfld, counter); }
        var error = module.DefaultImporter.ImportMethod(typeof(InvalidOperationException).GetConstructor(Type.EmptyTypes)!);
        pd.CilMethodBody = new(); var pi = pd.CilMethodBody.Instructions; Mark(pi, 1); pi.Add(CilOpCodes.Ldarg_0); pi.Add(CilOpCodes.Ldc_I8, long.MinValue); var normal = new CilInstruction(CilOpCodes.Ldarg_0);
        pi.Add(CilOpCodes.Bne_Un, normal.CreateLabel()); pi.Add(CilOpCodes.Newobj, error); pi.Add(CilOpCodes.Throw); pi.Add(normal); pi.Add(CilOpCodes.Ret);
        td.CilMethodBody = new(); var ti = td.CilMethodBody.Instructions; Mark(ti, 2); ti.Add(CilOpCodes.Ldarg_0); var valid = new CilInstruction(CilOpCodes.Ldarg_1); ti.Add(CilOpCodes.Brfalse, valid.CreateLabel()); ti.Add(CilOpCodes.Newobj, error); ti.Add(CilOpCodes.Throw); ti.Add(valid); ti.Add(CilOpCodes.Ret);
        var type = harness.Emit(method); var run = type.GetMethod("Run")!; var count = type.GetField("Counter")!; var random = new Random(373);
        for (var trial = 0; trial < 3000; trial++)
        {
            var n = trial % 13 == 0 ? long.MinValue : random.NextInt64(long.MinValue + 1, long.MaxValue); var text = trial % 7 == 0 ? null : new string(("kept\0Ω" + trial).ToCharArray()); count.SetValue(null, 0);
            if (n == long.MinValue) { var failure = Assert.Throws<TargetInvocationException>(() => run.Invoke(null, [n, text, trial % 2 == 0])); Assert.That(failure!.InnerException, Is.TypeOf<InvalidOperationException>()); Assert.That(count.GetValue(null), Is.EqualTo(1)); }
            else { Assert.That(run.Invoke(null, [n, text, trial % 2 == 0]), Is.SameAs(text)); Assert.That(count.GetValue(null), Is.EqualTo(12)); }
        }
    }
    [TestCase("read")] [TestCase("virtual")] [TestCase("typeof")] [TestCase("native-int")] [TestCase("runtime-handle")] [TestCase("reference-phi")] [TestCase("null-phi")]
    [TestCase("unknown-phi")] [TestCase("cycle-phi")] [TestCase("retagged-only")] [TestCase("fake-hidden")] [TestCase("memory")] [TestCase("ordered")] [TestCase("multiple")]
    public void MetadataProvenanceDoesNotReplaceValidOrUnprovedArguments(string shape)
    {
        var owner = Owner(); var t = _app.SystemTypes; var expected = shape == "native-int" ? t.SystemIntPtrType : shape == "runtime-handle" ? _app.Assemblies.SelectMany(a => a.Types).First(x => x.FullName == "System.RuntimeFieldHandle") : t.SystemObjectType;
        var target = Method(owner, "Consume", t.SystemVoidType, expected); if (shape == "virtual") target.Attributes |= MethodAttributes.Virtual;
        var method = Method(owner, "Run", t.SystemVoidType, t.SystemObjectType); var input = L("INPUT", t.SystemObjectType); var value = L("VALUE", Metadata("method", owner, target));
        method.ParameterLocals = [input]; List<Instruction> body = []; IOperand source = shape == "typeof" ? t.SystemStringType : Metadata("field", owner, target);
        if (shape == "fake-hidden") { value.IsMethodInfo = true; source = value; } if (shape == "retagged-only") source = value;
        if (shape is "memory" or "ordered") { var load = new Instruction(-1, OpCode.Move, value, shape == "memory" ? new MemoryOperand(input) : source); if (shape == "ordered") load.NativeMemoryAccess = new(8, 64, false, false, true); body.Add(load); source = value; }
        if (shape.EndsWith("-phi")) { IOperand other = shape switch { "reference-phi" => input, "null-phi" => new Immediate(0), "cycle-phi" => value, _ => L("UNKNOWN") }; body.Add(new(-1, OpCode.Phi, value, source, other)); source = value; }
        if (shape == "multiple") { body.Add(new(-1, OpCode.Move, value, source)); body.Add(new(-1, OpCode.Move, value, source)); source = value; }
        var call = new Instruction(-1, OpCode.CallVoid, target, source); body.AddRange([call, new(-1, OpCode.Return)]); SetBody(method, body);
        Assert.That(UnusedArgumentRecovery.Run(method, new(), (_, _) => shape != "read"), Is.False); Assert.That(call.Operands[1], Is.SameAs(source));
    }
    [TestCase(true, true)] [TestCase(true, false)] [TestCase(false, true)] [TestCase(false, false)]
    public void SparseParameterLocalsCannotShiftSignatureProvenance(bool knownOrdinal, bool integer)
    {
        var owner = Owner(); var t = _app.SystemTypes; var target = Method(owner, "Consume", t.SystemVoidType, t.SystemObjectType);
        var method = Method(owner, "Run", t.SystemVoidType, integer ? t.SystemObjectType : t.SystemInt64Type, integer ? t.SystemInt64Type : t.SystemObjectType);
        var input = L("SECOND", t.SystemObjectType); if (knownOrdinal) input.ParameterIndex = 1;
        method.ParameterLocals = [input]; var call = new Instruction(-1, OpCode.CallVoid, target, input); SetBody(method, [call, new(-1, OpCode.Return)]);
        Assert.That(UnusedArgumentRecovery.Run(method, new(), (_, _) => true), Is.EqualTo(knownOrdinal && integer)); if (!(knownOrdinal && integer)) Assert.That(call.Operands[1], Is.SameAs(input));
    }
}
