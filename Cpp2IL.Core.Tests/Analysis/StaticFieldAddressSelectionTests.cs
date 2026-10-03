using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class StaticFieldAddressSelectionTests
{
    [TestCase(true)] [TestCase(false)]
    public void EscapedAddressRequiresMatchingManagedByRefSignature(bool matching)
    {
        var (method, address, first, _) = Create("System.Int32", "valid", false);
        var end = method.ControlFlowGraph!.Blocks.Single(b => b.Instructions.Contains(address));
        var formal = new ByRefTypeAnalysisContext(matching ? first.FieldType : method.AppContext.SystemTypes.SystemInt64Type);
        var consumer = ((InjectedTypeAnalysisContext)first.DeclaringType!).InjectMethodContext("Consume", method.AppContext.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.Static, formal);
        end.Instructions = [end.Instructions[0], address, new(6, OpCode.CallVoid, consumer, address.Operands[0]),
            new(7, OpCode.Return, new Immediate(0))];
        Assert.That(StaticFieldSelectionRecovery.Run(method), Is.EqualTo(matching));
    }

    [TestCase("System.Int32", -123, 71, false)]
    [TestCase("System.Int64", long.MinValue, long.MaxValue, true)]
    [TestCase("System.Single", -2.5f, 99.5f, false)]
    [TestCase("System.Double", -2.5d, 99.5d, true)]
    public void AddressSelectionPreservesDeferredReadsAndWrites(string kind, object next, object other, bool commute)
    {
        foreach (var writeThroughAddress in new[] { false, true })
        {
            var (method, address, first, second) = Create(kind, "valid", commute);
            var end = method.ControlFlowGraph!.Blocks.Single(b => b.Instructions.Contains(address));
            var pointer = (LocalVariable)address.Operands[0];
            var result = method.Locals.Single(l => l.Name == "value");
            var type = first.FieldType;
            var size = kind is "System.Int64" or "System.Double" ? 8 : 4;
            var access = new NativeMemoryAccess(size, size * 8, false, kind is "System.Single" or "System.Double", false);
            // Select a location first; the subsequent store/read must operate on that location,
            // not on a prematurely captured field value.
            var store = writeThroughAddress
                ? new Instruction(5, OpCode.WriteMemory, type, new MemoryOperand(pointer), method.ParameterLocals[1]) { NativeMemoryAccess = access }
                : new Instruction(5, OpCode.Move, new FieldReference(first, method.Locals.Single(l => l.Name == "storage"), first.Offset), method.ParameterLocals[1]);
            end.Instructions = [end.Instructions[0], address, store,
                new(6, OpCode.ReadMemory, result, type, new MemoryOperand(pointer)) { NativeMemoryAccess = access },
                new(7, OpCode.Return, result)];
            Assert.That(StaticFieldSelectionRecovery.Run(method), Is.True);
            Assert.That(address.OpCode, Is.EqualTo(OpCode.AddressSelectedStaticField));
            Assert.That(pointer.Type, Is.TypeOf<ByRefTypeAnalysisContext>());
            Assert.That(StaticFieldSelectionRecovery.Run(method), Is.False);
            SsaForm.Remove(method); LocalVariables.RemoveUnused(method);
            var emitted = new AggregateExecutionHarness(method.AppContext).Emit(method);
            var run = emitted.GetMethod("Run")!;
            var fields = emitted.Assembly.GetTypes().SelectMany(t => t.GetFields()).ToArray();
            var a = fields.Single(f => f.Name == first.Name); var b = fields.Single(f => f.Name == second.Name);
            foreach (var chooseSecond in new[] { false, true })
            {
                a.SetValue(null, other); b.SetValue(null, other);
                var expected = writeThroughAddress || !chooseSecond ? next : other;
                Assert.That(run.Invoke(null, [chooseSecond, next]), Is.EqualTo(expected));
                Assert.That(a.GetValue(null), Is.EqualTo(writeThroughAddress && chooseSecond ? other : next));
                Assert.That(b.GetValue(null), Is.EqualTo(writeThroughAddress && chooseSecond ? next : other));
            }
        }
    }

    [TestCase("System.String", "first", "second")]
    [TestCase("System.Int32", -1, int.MinValue)]
    public void ReturnedManagedReferenceAliasesSelectedField(string kind, object aValue, object bValue)
    {
        var (method, address, first, second) = Create(kind, "valid", false);
        var end = method.ControlFlowGraph!.Blocks.Single(b => b.Instructions.Contains(address));
        var pointer = (LocalVariable)address.Operands[0];
        method.ReturnType = new ByRefTypeAnalysisContext(first.FieldType);
        end.Instructions = [end.Instructions[0], address, new(7, OpCode.Return, pointer)];
        Assert.That(StaticFieldSelectionRecovery.Run(method), Is.True);
        SsaForm.Remove(method); LocalVariables.RemoveUnused(method);
        var emitted = new AggregateExecutionHarness(method.AppContext).Emit(method);
        var fields = emitted.Assembly.GetTypes().SelectMany(t => t.GetFields()).ToArray();
        fields.Single(f => f.Name == first.Name).SetValue(null, aValue);
        fields.Single(f => f.Name == second.Name).SetValue(null, bValue);
        Assert.That(emitted.GetMethod("Run")!.Invoke(null, [false, aValue]), Is.EqualTo(aValue));
        Assert.That(emitted.GetMethod("Run")!.Invoke(null, [true, aValue]), Is.EqualTo(bValue));
    }

    [TestCase("missing")] [TestCase("unknown")] [TestCase("cycle")]
    [TestCase("multiple")] [TestCase("mismatch")] [TestCase("narrow")]
    [TestCase("unproved-width")] [TestCase("dead")]
    [TestCase("crossing-read")] [TestCase("pointer-arithmetic")]
    [TestCase("indirect-return")] [TestCase("indirect-phi")]
    public void IncompleteAddressProofKeepsNativeArithmetic(string reason)
    {
        var (method, address, first, _) = Create("System.Int32", reason, false);
        var end = method.ControlFlowGraph!.Blocks.Single(b => b.Instructions.Contains(address));
        method.ReturnType = new ByRefTypeAnalysisContext(first.FieldType);
        end.Instructions = [end.Instructions[0], address, new(7, OpCode.Return, address.Operands[0])];
        if (reason == "narrow") address.IntegerArithmeticWidth = 32;
        if (reason == "unproved-width") address.IntegerArithmeticWidth = 0;
        if (reason == "dead") end.Instructions[^1].SetOperand(0, new Immediate(0));
        if (reason == "crossing-read") end.Instructions.Insert(2, new(5, OpCode.ReadMemory,
            method.Locals.Single(l => l.Name == "value"), method.AppContext.SystemTypes.SystemInt64Type,
            new MemoryOperand(address.Operands[0])) { NativeMemoryAccess = new(8, 64, false, false, false) });
        if (reason == "pointer-arithmetic") end.Instructions.Insert(2, new(5, OpCode.Add,
            method.Locals.Single(l => l.Name == "value"), address.Operands[0], new Immediate(8)) { IntegerArithmeticWidth = 64 });
        if (reason == "indirect-return") end.Instructions[^1].SetOperand(0, new MemoryOperand(address.Operands[0]));
        if (reason == "indirect-phi")
        {
            var joined = method.Locals.Single(l => l.Name == "value");
            end.Instructions.Insert(2, new(5, OpCode.Phi, joined, new MemoryOperand(address.Operands[0])));
            end.Instructions[^1].SetOperand(0, joined);
        }
        Assert.That(StaticFieldSelectionRecovery.Run(method), Is.False);
        Assert.That(address.OpCode, Is.EqualTo(OpCode.Add));
    }

    private static (MethodAnalysisContext, Instruction, FieldAnalysisContext, FieldAnalysisContext) Create(string kind, string reason, bool commute)
    {
        var (method, address, first, second) = StaticFieldSelectionTests.Create(reason, 0, kind);
        var memory = (MemoryOperand)address.Operands[1];
        var pointer = new LocalVariable("selectedAddress", new(null, "SELECTED_ADDRESS"));
        method.Locals.Add(pointer);
        address.OpCode = OpCode.Add;
        address.IntegerArithmeticWidth = method.AppContext.Binary.PointerSizeBytes * 8;
        address.SetOperands(pointer, commute ? memory.Index! : memory.Base!, commute ? memory.Base! : memory.Index!);
        return (method, address, first, second);
    }
}
