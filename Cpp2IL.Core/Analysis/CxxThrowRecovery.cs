using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// A managed throw that IL2CPP emits as a C++ throw (inside a <c>lock</c>/<c>finally</c>, a rethrow of a caught
/// exception): <c>w = __cxa_allocate_exception(n); *w = exception; __cxa_throw(w, typeinfo, dtor)</c>. The wrapper is
/// just a box for the managed object, so the sequence is <c>throw exception</c>.
/// </summary>
public static class CxxThrowRecovery
{
    public static void Run(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var appContext = method.AppContext;

        var instructions = cfg.Instructions.ToList();
        var allocations = new HashSet<LocalVariable>();
        foreach (var instruction in instructions)
            if (instruction is { OpCode: OpCode.Call, Operands: [Immediate allocTarget, LocalVariable wrapper, ..] }
                && Arm64ImportResolver.GetImportName(appContext, allocTarget.UnsignedValue) == "__cxa_allocate_exception")
                allocations.Add(wrapper);

        if (allocations.Count == 0)
        {
            foreach (var instruction in instructions)
                if (instruction.IsCall && instruction.Operands[0] is Immediate t && Arm64ImportResolver.GetImportName(appContext, t.UnsignedValue) is { } n && n.StartsWith("__cxa"))
                    Logging.Logger.VerboseNewline($"cxa in {method.Name}: {instruction}", "CxxThrow");
            return;
        }
        Logging.Logger.VerboseNewline($"cxa allocations in {method.Name}: {allocations.Count}", "CxxThrow");

        foreach (var instruction in instructions)
        {
            if (instruction.OpCode is not (OpCode.Call or OpCode.CallVoid) || instruction.Operands[0] is not Immediate target
                || Arm64ImportResolver.GetImportName(appContext, target.UnsignedValue) != "__cxa_throw")
                continue;

            var firstArg = instruction.OpCode == OpCode.CallVoid ? 1 : 2;
            if (instruction.Operands.Count <= firstArg || instruction.Operands[firstArg] is not LocalVariable wrapper || !allocations.Contains(wrapper))
                continue;

            // the managed exception stored into the wrapper
            var store = instructions.LastOrDefault(i => i is { OpCode: OpCode.Move, Operands: [MemoryOperand { Index: null, Scale: 0, Addend: 0, Base: LocalVariable stored }, _] }
                && ReferenceEquals(stored, wrapper) && instructions.IndexOf(i) < instructions.IndexOf(instruction));
            if (store == null)
            {
                Logging.Logger.VerboseNewline($"cxa throw in {method.Name}: no store into {wrapper}; stores: [{string.Join(" | ", instructions.Where(i => i.OpCode == OpCode.Move && i.Operands[0] is MemoryOperand { Base: LocalVariable b } && ReferenceEquals(b, wrapper)))}]", "CxxThrow");
                continue;
            }

            var thrown = store.Operands[1];
            instruction.OpCode = OpCode.Throw;
            instruction.SetOperands(thrown);
            store.OpCode = OpCode.Nop;
            store.SetOperands();

            foreach (var allocation in instructions)
                if (allocation is { OpCode: OpCode.Call, Operands: [_, LocalVariable allocated, ..] } && ReferenceEquals(allocated, wrapper))
                {
                    allocation.OpCode = OpCode.Nop;
                    allocation.SetOperands();
                }
        }
    }
}
