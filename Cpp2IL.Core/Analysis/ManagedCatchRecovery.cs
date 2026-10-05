using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Seeds a proved catch from the pre-try state, not from the normal return of a call.
/// The synthetic edge exists only during analysis. Emission replaces it with an EH
/// table and consumes the CLR exception-stack value at the explicit entry marker.
/// </summary>
internal static class ManagedCatchRecovery
{
    internal const string Key = "ManagedCatchRecovery";
    internal sealed record Plan(TypedCatchProof Proof, Instruction Gate, Instruction ExceptionValue);
    internal sealed record Regions(Plan Plan, Block Gate, Block TryStart, Block HandlerStart,
        HashSet<Block> TryBlocks, HashSet<Block> HandlerBlocks);

    internal static void Prepare(MethodAnalysisContext method)
    {
        if (method.ConvertedIsil is not { Count: > 0 } source || Arm64TypedCatch.Find(method) is not { } proof) return;
        var parameterNames = method.ParameterOperands.Take(method.Parameters.Count + (method.IsStatic ? 0 : 1))
            .OfType<Register>().Select(r => r.Name).ToHashSet();
        if (proof.Captures.Values.Any(r => !parameterNames.Contains(r.ToString()))) return;
        var first = source.FindIndex(i => i.Address == proof.TryStart);
        var handler = source.FindIndex(i => i.Address == proof.HandlerStart);
        if (first < 0 || handler <= first || source.Take(first).Any(i => i.OpCode is OpCode.Call or OpCode.CallVoid)) return;
        // The legacy remover runs immediately after this seed. It must not silently
        // erase an observable exception operation in the newly reachable user body.
        if (source.Any(i => proof.HandlerAddresses.Contains(i.Address) && i.IsCall
            && i.Operands[0] is Immediate target
            && ExceptionLandingPadRemover.IsExceptionRuntimeFunction(method.AppContext, target.UnsignedValue))) return;
        var markerMethod = new InjectedMethodAnalysisContext(method.DeclaringType!, "__ManagedCatchValue", proof.CatchType,
            MethodAttributes.Private | MethodAttributes.Static, []);
        var value = new Instruction(0, OpCode.Call, markerMethod, new Register(null, proof.ExceptionRegister.ToString()))
        { Address = proof.HandlerStart, CallArgumentLayout = CallArgumentLayout.Signature };
        var gate = new Instruction(0, OpCode.ConditionalJump, value, new Register(null, "__MANAGED_CATCH_DISPATCH"));
        // Preserve each original instruction, including the native runtime evidence.
        // Only the working reachable CFG projection later drops wrapper bookkeeping.
        source.Insert(handler, value); source.Insert(first, gate);
        for (var n = 0; n < source.Count; n++) source[n].Index = n;
        method.PutExtraData(Key, new Plan(proof, gate, value));
    }

    internal static Plan? Get(MethodAnalysisContext method) => method.GetExtraData<Plan>(Key);

    internal static Regions? ForEmission(MethodAnalysisContext method)
    {
        if (Get(method) is not { } plan || method.ControlFlowGraph is not { } cfg) return null;
        var gate = cfg.FindBlockByInstruction(plan.Gate);
        var handler = cfg.FindBlockByInstruction(plan.ExceptionValue);
        if (gate == null || handler == null || plan.Gate.OpCode != OpCode.ConditionalJump
            || gate.Instructions.LastOrDefault() != plan.Gate || gate.Successors.Count != 2
            || handler.Instructions.FirstOrDefault() != plan.ExceptionValue
            || !gate.Successors.Contains(handler))
            throw new InvalidOperationException("Typed catch analysis entry was transformed without an EH proof.");
        var normal = gate.Successors.Single(b => b != handler);
        var tries = Reach(normal); var handlers = Reach(handler);
        var valid = !tries.Overlaps(handlers) && !tries.Contains(gate) && !handlers.Contains(gate)
            && tries.All(b => b.Predecessors.All(p => tries.Contains(p) || b == normal && p == gate))
            && handlers.All(b => b.Predecessors.All(p => handlers.Contains(p) || b == handler && p == gate))
            && plan.ExceptionValue is { OpCode: OpCode.Call, Operands: [MethodAnalysisContext, LocalVariable] }
            && CapturesAreClosed(method, plan, gate, handlers);
        if (valid) return new(plan, gate, normal, handler, tries, handlers);

        // A late pass may lose a signature or introduce a dependency the immutable
        // subset cannot prove. Keep normal execution and the existing EH diagnostic.
        plan.Gate.OpCode = OpCode.Jump; plan.Gate.SetOperands(normal);
        gate.Successors.Remove(handler); handler.Predecessors.Remove(gate); gate.CalculateBlockType();
        cfg.RemoveUnreachableBlocks();
        if (cfg.Instructions.Contains(plan.ExceptionValue))
            throw new InvalidOperationException($"offset: 0x{plan.Proof.HandlerStart:X} => Typed catch entry remains normally reachable after rejection.");
        return null;

        HashSet<Block> Reach(Block start)
        {
            var result = new HashSet<Block>(); var queue = new Queue<Block>(); queue.Enqueue(start);
            while (queue.TryDequeue(out var b))
                if (b != cfg.ExitBlock && result.Add(b)) foreach (var next in b.Successors) queue.Enqueue(next);
            return result;
        }
    }

    private static bool CapturesAreClosed(MethodAnalysisContext method, Plan plan, Block gate, HashSet<Block> handler)
    {
        var cfg = method.ControlFlowGraph!;
        var owners = cfg.Blocks.SelectMany(b => b.Instructions.Select(i => (i, b))).ToDictionary(p => p.i, p => p.b);
        var definitions = cfg.Blocks.SelectMany(b => b.Instructions).Where(i => i.Destination is LocalVariable)
            .GroupBy(i => (LocalVariable)i.Destination!).ToDictionary(g => g.Key, g => g.ToArray());
        var allowedParameters = plan.Proof.Captures.Values.Select(r => r.ToString()).ToHashSet();
        var parameters = method.ParameterLocals.Where(p => allowedParameters.Contains(p.Register.Name)).ToHashSet();
        var addressed = owners.Keys.SelectMany(i => i.Operands).SelectMany(AddressRoots).ToHashSet();
        var dominators = new DominatorInfo(cfg);
        var memo = new Dictionary<LocalVariable, bool>(); var visiting = new HashSet<LocalVariable>();
        bool Capture(LocalVariable local)
        {
            if (memo.TryGetValue(local, out var cached)) return cached;
            if (!ReferenceTypeConstraints.IsReference(local.Type) || addressed.Contains(local)
                || local.ReferenceTypeResolution is { HasConflict: true } or { PendingSource: true }) return memo[local] = false;
            if (parameters.Contains(local)) return memo[local] = !definitions.ContainsKey(local);
            if (!visiting.Add(local)) return false;
            var result = definitions.TryGetValue(local, out var defs) && defs.Length == 1
                && defs[0] is { OpCode: OpCode.Move, Operands: [LocalVariable, LocalVariable source] } move
                && !handler.Contains(owners[move]) && BeforeGate(move) && Capture(source);
            visiting.Remove(local); return memo[local] = result;
        }
        bool BeforeGate(Instruction instruction)
        {
            var block = owners[instruction];
            return block == gate ? block.Instructions.IndexOf(instruction) < block.Instructions.IndexOf(plan.Gate)
                : dominators.Dominates(block, gate);
        }
        // A must-definition analysis rejects use-before-definition and loop-only
        // definitions. External inputs must be immutable captured parameters.
        var external = new HashSet<LocalVariable>();
        foreach (var i in handler.SelectMany(b => b.Instructions))
        {
            if (i.OpCode is OpCode.Invalid or OpCode.NotImplemented or OpCode.Interrupt or OpCode.IndirectCall
                or OpCode.IndirectJump || i.IsCall && (i.Operands[0] is not MethodAnalysisContext
                || i.CallArgumentLayout == CallArgumentLayout.NativeRegisters)) return false;
            foreach (var source in Uses(i))
                if (!definitions.TryGetValue(source, out var defs) || defs.All(d => !handler.Contains(owners[d])))
                { if (!Capture(source)) return false; external.Add(source); }
        }
        var all = handler.SelectMany(b => b.Instructions).Select(i => i.Destination).OfType<LocalVariable>().ToHashSet();
        all.UnionWith(external);
        var outs = handler.ToDictionary(b => b, _ => new HashSet<LocalVariable>(all));
        var entry = owners[plan.ExceptionValue]; bool changed;
        do
        {
            changed = false;
            foreach (var block in handler)
            {
                var input = Inputs(block);
                foreach (var instruction in block.Instructions)
                    if (instruction.Destination is LocalVariable destination) input.Add(destination);
                if (outs[block].SetEquals(input)) continue;
                outs[block] = input; changed = true;
            }
        } while (changed);
        foreach (var block in handler)
        {
            var defined = Inputs(block);
            foreach (var instruction in block.Instructions)
            {
                if (Uses(instruction).Any(l => !defined.Contains(l))) return false;
                if (instruction.Destination is LocalVariable local) defined.Add(local);
            }
        }
        return true;
        HashSet<LocalVariable> Inputs(Block block)
        {
            if (block == entry) return new(external);
            var inputs = block.Predecessors.Where(handler.Contains).Select(p => outs[p]).ToArray();
            var value = inputs.Length == 0 ? new HashSet<LocalVariable>() : new(inputs[0]);
            foreach (var input in inputs.Skip(1)) value.IntersectWith(input);
            return value;
        }
    }

    private static IEnumerable<LocalVariable> Uses(Instruction instruction)
    {
        foreach (var source in instruction.Sources.SelectMany(OperandLocals.Read)) yield return source;
        if (instruction.Destination is { } destination && destination is not LocalVariable)
            foreach (var owner in OperandLocals.Read(destination)) yield return owner;
    }

    private static IEnumerable<LocalVariable> AddressRoots(IOperand operand)
    {
        if (operand is AddressOf address)
            foreach (var root in OperandLocals.Read(address.Target)) yield return root;
        if (operand is MemoryOperand memory)
        {
            if (memory.Base != null) foreach (var root in AddressRoots(memory.Base)) yield return root;
            if (memory.Index != null) foreach (var root in AddressRoots(memory.Index)) yield return root;
        }
        if (operand is ArrayAccess array)
            foreach (var root in AddressRoots(array.Index)) yield return root;
    }
}
