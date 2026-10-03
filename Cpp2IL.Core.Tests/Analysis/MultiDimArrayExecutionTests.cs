using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class MultiDimArrayExecutionTests
{
    private ApplicationAnalysisContext app = null!;
    [OneTimeSetUp] public void Load() => app = TestGameLoader.LoadSimple2019Game();

    [TestCase(0)] [TestCase(4)] [TestCase(8)] [TestCase(12)]
    [TestCase(0, true)] [TestCase(4, true)] [TestCase(8, true)] [TestCase(12, true)]
    public void StructFieldStoresPreserveOtherFieldsAndReadBackTheScalar(int fieldOffset, bool lateType = false)
    {
        var t = app.SystemTypes;
        var cell = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "Channels" + Guid.NewGuid().ToString("N"),
            t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        for (var n = 0; n < 4; n++) cell.InjectFieldContext("Channel" + n, t.SystemSingleType, FieldAttributes.Public);
        var element = new GenericInstanceTypeAnalysisContext(cell, []);
        var arrayType = new ArrayTypeAnalysisContext(element, 2);
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "FieldArrays" + Guid.NewGuid().ToString("N"),
            t.SystemObjectType, TypeAttributes.Public);
        TypeAnalysisContext[] parameters = [arrayType, t.SystemInt32Type, t.SystemInt32Type, t.SystemSingleType];
        var method = owner.InjectMethodContext("StoreRead", t.SystemSingleType, MethodAttributes.Public | MethodAttributes.Static, parameters);
        var args = parameters.Select((type, i) => new LocalVariable(method.Parameters[i].ParameterName,
            new Register(null, "X" + i), type) { ParameterIndex = i }).ToArray();
        method.ParameterLocals = args.ToList(); method.Locals = args.ToList(); method.AnalysisWarnings = [];
        LocalVariable L(string name, TypeAnalysisContext type)
        { var l = new LocalVariable(name, new Register(null, name), type); method.Locals.Add(l); return l; }
        var length = L("length", t.SystemInt32Type); var product = L("product", t.SystemInt64Type);
        var flat = L("flat", t.SystemInt64Type); var scaled = L("scaled", t.SystemInt64Type);
        var address = L("address", t.SystemIntPtrType); var read = L("read", t.SystemSingleType);
        var getLength = app.AllTypes.Single(type => type.FullName == "System.Array").Methods.Single(m => m.Name == "GetLength" && m.Parameters.Count == 1);
        var memory = new MemoryOperand(address, addend: 32 + fieldOffset);
        var store = new Instruction(5, OpCode.Move, memory, args[3])
            { Address = 0x1234, MemoryAccessSize = 4, NativeMemoryAccess = new(4, 32, false, true, false) };
        var load = new Instruction(6, OpCode.Move, read, memory)
            { Address = 0x1238, MemoryAccessSize = 4, NativeMemoryAccess = new(4, 32, false, true, false) };
        method.ControlFlowGraph = new([
            new(0, OpCode.Call, getLength, length, args[0], new Immediate(1)),
            new(1, OpCode.Multiply, product, args[1], length),
            new(2, OpCode.Add, flat, product, args[2]),
            new(3, OpCode.ShiftLeft, scaled, flat, new Immediate(4)),
            new(4, OpCode.Add, address, args[0], scaled), store, load, new(7, OpCode.Return, read)]);
        if (lateType)
        {
            // No concrete element/layout evidence was available to the earlier array pass.
            args[0].Type = t.SystemObjectType;
            MultiDimArrayRecovery.Run(method);
            Assert.That(load.Operands[1], Is.TypeOf<MemoryOperand>());
            // The method prototype provides the exact array type during final review.
            LateSemanticReview.Run(method);
            var stable = method.ControlFlowGraph.Instructions.Select(i => i.ToString()).ToArray();
            LateSemanticReview.Run(method);
            Assert.That(method.ControlFlowGraph.Instructions.Select(i => i.ToString()), Is.EqualTo(stable));
            Assert.That(load.Address, Is.EqualTo(0x1238));
            Assert.That(store.Address, Is.EqualTo(0x1234));
        }
        else MultiDimArrayRecovery.Run(method);
        Assert.That(method.ControlFlowGraph.Instructions.Any(i => i.Operands.Any(o => o is MemoryOperand)), Is.False);
        DeadCodeEliminator.Run(method.ControlFlowGraph);
        var run = new AggregateExecutionHarness(app).Emit(method).GetMethod("StoreRead")!;
        var runtimeElement = run.GetParameters()[0].ParameterType.GetElementType()!;
        var array = Array.CreateInstance(runtimeElement, 3, 4);
        for (var row = 0; row < 3; row++) for (var column = 0; column < 4; column++)
        {
            object[] original = [row + 0.25f, column + 0.5f, row - column + 0.75f, -3.5f];
            var at = 0; array.SetValue(AggregateExecutionHarness.Make(runtimeElement, original, ref at), row, column);
            var value = 100.125f + row * 4 + column;
            Assert.That(run.Invoke(null, [array, row, column, value]), Is.EqualTo(value));
            original[fieldOffset / 4] = value;
            Assert.That(AggregateExecutionHarness.Flatten(array.GetValue(row, column)!), Is.EqualTo(original));
        }
        var failure = Assert.Throws<TargetInvocationException>(() => run.Invoke(null, [array, 3, 0, 1f]));
        Assert.That(failure!.InnerException, Is.TypeOf<IndexOutOfRangeException>());
    }

    [TestCase(2, false, false)] [TestCase(2, true, false)]
    [TestCase(3, false, false)] [TestCase(3, true, false)]
    [TestCase(3, false, true)] [TestCase(3, true, true)]
    [TestCase(2, false, false, true)] [TestCase(2, true, false, true)]
    [TestCase(3, false, false, true)] [TestCase(3, true, false, true)]
    public void RecoveredReadsAndWritesExecuteWithCorrectIndicesAndBoxing(int rank, bool reference, bool foldedLast, bool highWord = false)
    {
        var t = app.SystemTypes;
        var element = reference ? t.SystemStringType : t.SystemBooleanType;
        var arrayType = new ArrayTypeAnalysisContext(element, rank);
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "Arrays" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var parameters = new List<TypeAnalysisContext> { arrayType };
        parameters.AddRange(Enumerable.Repeat(t.SystemInt32Type, rank)); parameters.Add(element);
        if (highWord) parameters[rank] = t.SystemUInt64Type;
        var method = owner.InjectMethodContext("StoreRead", element, MethodAttributes.Public | MethodAttributes.Static, parameters.ToArray());
        var args = parameters.Select((type, i) => new LocalVariable(method.Parameters[i].ParameterName, new Register(null, "X" + i), type) { ParameterIndex = i }).ToArray();
        method.ParameterLocals = args.ToList(); method.Locals = args.ToList(); method.AnalysisWarnings = [];
        LocalVariable Local(string name, TypeAnalysisContext type) { var l = new LocalVariable(name, new Register(null, name), type); method.Locals.Add(l); return l; }
        var instructions = new List<Instruction>();
        var getLength = app.AllTypes.Single(type => type.FullName == "System.Array").Methods.Single(m => m.Name == "GetLength" && m.Parameters.Count == 1);
        IOperand lastIndex = args[rank];
        if (highWord)
        {
            var high = Local("high", t.SystemInt64Type);
            instructions.Add(new(0, OpCode.ShiftRightUnsigned, high, args[rank], new Immediate(32)) { IntegerShiftWidth = 64 });
            lastIndex = high;
        }
        IOperand flat = args[1];
        for (var dim = 1; dim < rank; dim++)
        {
            var length = Local("length" + dim, t.SystemInt32Type);
            var product = Local("product" + dim, t.SystemInt64Type);
            var sum = Local("sum" + dim, t.SystemInt64Type);
            instructions.Add(new(0, OpCode.Call, getLength, length, args[0], new Immediate(dim)));
            instructions.Add(new(0, OpCode.Multiply, product, flat, length) { IntegerArithmeticWidth = 64 });
            if (foldedLast && dim == rank - 1) flat = product;
            else
            {
                instructions.Add(new(0, OpCode.Add, sum, product, dim == rank - 1 ? lastIndex : args[dim + 1]) { IntegerArithmeticWidth = 64 });
                flat = sum;
            }
        }
        if (reference)
        {
            var scaled = Local("scaled", t.SystemInt64Type);
            instructions.Add(new(0, OpCode.ShiftLeft, scaled, flat, new Immediate(3)) { IntegerShiftWidth = 64 });
            flat = scaled;
        }
        var address = Local("address", t.SystemIntPtrType);
        instructions.Add(new(0, OpCode.Add, address, args[0], flat));
        var read = Local("read", element);
        var displacement = 32 + (foldedLast ? reference ? 8 : 1 : 0);
        instructions.Add(new(0, OpCode.Move, new MemoryOperand(address, addend: displacement), args[^1]) { Address = 0x1234 });
        instructions.Add(new(0, OpCode.Move, read, new MemoryOperand(address, addend: displacement)) { Address = 0x1238 });
        instructions.Add(new(0, OpCode.Return, read));
        method.ControlFlowGraph = new(instructions);
        MultiDimArrayRecovery.Run(method);
        Assert.That(method.ControlFlowGraph.Instructions.Any(i => i.Operands.Any(o => o is MemoryOperand)), Is.False);
        DeadCodeEliminator.Run(method.ControlFlowGraph);
        var run = new AggregateExecutionHarness(app).Emit(method).GetMethod("StoreRead")!;
        var dimensions = rank == 2 ? new[] { 3, 4 } : new[] { 3, 4, 2 };
        var array = Array.CreateInstance(reference ? typeof(string) : typeof(bool), dimensions);
        for (var i = 0; i < 3; i++) for (var j = 0; j < 4; j++) for (var k = 0; k < (rank == 3 ? 2 : 1); k++)
        {
            var indices = rank == 2 ? new[] { i, j } : new[] { i, j, foldedLast ? 1 : k };
            object value = reference ? $"{i}/{j}/{k}" : (i + j + k) % 2 == 1;
            var call = new List<object> { array }; call.AddRange(indices.Cast<object>()); call.Add(value);
            if (highWord) call[rank] = ((ulong)(uint)indices[^1] << 32) | 0xABCDEF01UL;
            Assert.That(run.Invoke(null, call.ToArray()), Is.EqualTo(value));
            Assert.That(array.GetValue(indices), Is.EqualTo(value));
        }
        var bad = new List<object> { array, 3, 0 }; if (rank == 3) bad.Add(0); bad.Add(reference ? "bad" : true);
        if (highWord) bad[rank] = 0xABCDEF01UL;
        var failure = Assert.Throws<TargetInvocationException>(() => run.Invoke(null, bad.ToArray()));
        Assert.That(failure!.InnerException, Is.TypeOf<IndexOutOfRangeException>());
        if (highWord)
        {
            bad[1] = 0;
            foreach (var invalid in new[] { -1, int.MinValue, int.MaxValue, dimensions[^1] })
            {
                bad[rank] = ((ulong)(uint)invalid << 32) | 0xABCDEF01UL;
                var invalidColumn = Assert.Throws<TargetInvocationException>(() => run.Invoke(null, bad.ToArray()));
                Assert.That(invalidColumn!.InnerException, Is.TypeOf<IndexOutOfRangeException>());
            }
        }
    }
}
