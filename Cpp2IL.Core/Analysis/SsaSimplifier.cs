using System.Collections.Generic;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Copy and constant propagation, performed while the graph is still in SSA form.
/// </summary>
public static class SsaSimplifier
{
    public static void Run(MethodAnalysisContext method)
    {
        FloatBitConstantRecovery.Run(method);
        Run(method.ControlFlowGraph!, method.ParameterLocals, StackSlotAliasing.AddressedSlotOffsets(method.ControlFlowGraph!, method.AppContext));
    }

    public static void Run(ISILControlFlowGraph cfg, List<LocalVariable> parameterLocals) => Run(cfg, parameterLocals, []);

    public static void Run(ISILControlFlowGraph cfg, List<LocalVariable> parameterLocals, HashSet<long> addressedSlots)
    {
        // dest -> value for every forwardable copy/constant. SSA's single-assignment property means a
        // local is defined at most once, so there is never a conflicting entry for the same key.
        var forwarded = new Dictionary<LocalVariable, IOperand>();
        var mutableValues = MutableValueStorage.Collect(cfg);
        var copyBarriers = CopyProvenanceBarriers.Collect(cfg, parameterLocals);

        foreach (var block in cfg.Blocks)
            foreach (var instruction in block.Instructions)
                if (instruction.OpCode == OpCode.Move
                    && !copyBarriers.Contains(instruction)
                    && instruction.Operands[0] is LocalVariable dest
                    && !parameterLocals.Contains(dest)
                    && !mutableValues.Contains(dest)
                    && !(instruction.Operands[1] is LocalVariable valueLocal && mutableValues.Contains(valueLocal))
                    && !StackSlotAliasing.IsAddressedSlot(dest, addressedSlots)
                    && !(instruction.Operands[1] is LocalVariable sourceLocal && StackSlotAliasing.IsAddressedSlot(sourceLocal, addressedSlots))
                    && IsForwardable(instruction.Operands[1]))
                    // A W definition is a truncation followed by zero extension, even if
                    // its decoder represented the immediate as a signed 32-bit number.
                    // Forward the value written to the register, not the unconverted input.
                    forwarded[dest] = instruction is { IntegerMoveWidth: 32, Operands: [_, Immediate bits] }
                        ? new Immediate(unchecked((uint)bits.Value)) : instruction.Operands[1];

        if (forwarded.Count == 0)
            return;

        // Collapse copy chains (t1 := a; t2 := t1; ...) so each local maps straight to its final value.
        var resolved = new Dictionary<LocalVariable, IOperand>();
        foreach (var dest in forwarded.Keys)
            resolved[dest] = Resolve(dest, forwarded);

        // One global substitution of every use.
        foreach (var block in cfg.Blocks)
            foreach (var instruction in block.Instructions)
                if (!copyBarriers.Contains(instruction)) ReplaceUses(instruction, resolved);

        // A forwarded local is dead now - unless a use could not take its value (a constant cannot be
        // a memory base/index, so such a use keeps the original local). Drop the defining Move only
        // once the local truly has no reads left; the leftover nops are cleared by SsaForm.Remove.
        var reads = CollectReadLocals(cfg);
        foreach (var block in cfg.Blocks)
            foreach (var instruction in block.Instructions)
                if (instruction.OpCode == OpCode.Move
                    && instruction.Operands[0] is LocalVariable dest
                    && forwarded.ContainsKey(dest)
                    && !reads.Contains(dest))
                {
                    instruction.OpCode = OpCode.Nop;
                    instruction.SetOperands();
                }
    }

    // Follows local-to-local copies to the end of the chain. The visited set guards against a cycle a
    // malformed graph could present; a well-formed SSA graph (definitions dominate uses) has none.
    private static IOperand Resolve(LocalVariable dest, Dictionary<LocalVariable, IOperand> forwarded)
    {
        var value = forwarded[dest];
        var visited = new HashSet<LocalVariable> { dest };

        while (value is LocalVariable next && forwarded.TryGetValue(next, out var nextValue) && visited.Add(next))
            value = nextValue;

        return value;
    }

    private static void ReplaceUses(Instruction instruction, Dictionary<LocalVariable, IOperand> resolved)
    {
        // The single definition position (a Move/Call destination local) must not be rewritten - only
        // reads are forwarded. In SSA the local being eliminated never appears as a use of itself, so
        // skipping just its own definition operand is sufficient.
        var destination = instruction.Destination;

        for (var i = 0; i < instruction.Operands.Count; i++)
        {
            switch (instruction.Operands[i])
            {
                case LocalVariable local when !ReferenceEquals(local, destination) && resolved.TryGetValue(local, out var value):
                    instruction.SetOperand(i, value);
                    break;

                // A memory base/index must stay an address-holding local, so only a local replacement
                // is substituted there; a constant is left in place (which keeps the source Move alive).
                case MemoryOperand memory:
                    var rewritten = false;
                    if (memory.Base is LocalVariable baseLocal && resolved.TryGetValue(baseLocal, out var baseValue) && baseValue is LocalVariable baseReplacement)
                    {
                        memory.Base = baseReplacement;
                        rewritten = true;
                    }
                    if (memory.Index is LocalVariable indexLocal && resolved.TryGetValue(indexLocal, out var indexValue) && indexValue is LocalVariable indexReplacement)
                    {
                        memory.Index = indexReplacement;
                        rewritten = true;
                    }
                    if (rewritten)
                        instruction.SetOperand(i, memory); // MemoryOperand is a struct, write the copy back
                    break;

                // Same as a memory base: the object a field is read from must stay a local.
                case FieldReference { Local: { } fieldLocal } field when resolved.TryGetValue(fieldLocal, out var fieldValue) && fieldValue is LocalVariable fieldReplacement:
                    field.Local = fieldReplacement;
                    break;
                // the owner of an addressed field (&obj.field) is a read of the owner local like the field itself
                case AddressOf { Target: FieldReference { Local: { } addressedOwner } addressedField } when resolved.TryGetValue(addressedOwner, out var ownerValue) && ownerValue is LocalVariable ownerReplacement:
                    addressedField.Local = ownerReplacement;
                    break;

                // an array access (recovered early by an idiom) reads its array and index locals like a memory operand
                case ArrayAccess access:
                    ForwardArrayAccess(access, resolved);
                    break;
                case AddressOf { Target: ArrayAccess addressedAccess }:
                    ForwardArrayAccess(addressedAccess, resolved);
                    break;
                case ArrayLength length when resolved.TryGetValue(length.Array, out var arrayValue) && arrayValue is LocalVariable arrayReplacement:
                    length.Array = arrayReplacement;
                    break;
            }
        }
    }

    private static void ForwardArrayAccess(ArrayAccess access, Dictionary<LocalVariable, IOperand> resolved)
    {
        if (resolved.TryGetValue(access.Array, out var arrayValue) && arrayValue is LocalVariable arrayReplacement)
            access.Array = arrayReplacement;
        if (access.Index is LocalVariable index && resolved.TryGetValue(index, out var indexValue) && indexValue is LocalVariable indexReplacement)
            access.Index = indexReplacement;
    }

    // Every local read by some instruction. The single write position (a plain local destination) is
    // excluded; memory and field operands always contribute their address/object locals as reads.
    private static HashSet<LocalVariable> CollectReadLocals(ISILControlFlowGraph cfg)
    {
        var reads = new HashSet<LocalVariable>();

        foreach (var block in cfg.Blocks)
            foreach (var instruction in block.Instructions)
            {
                var destination = instruction.Destination;

                foreach (var operand in instruction.Operands)
                {
                    switch (operand)
                    {
                        case LocalVariable local when !ReferenceEquals(local, destination):
                            reads.Add(local);
                            break;
                        case MemoryOperand memory:
                            if (memory.Base is LocalVariable baseLocal)
                                reads.Add(baseLocal);
                            if (memory.Index is LocalVariable indexLocal)
                                reads.Add(indexLocal);
                            break;
                        case FieldReference field when field.Local is { } fieldLocal:
                            reads.Add(fieldLocal);
                            break;
                        case ArrayAccess access:
                            reads.Add(access.Array);
                            if (access.Index is LocalVariable accessIndex) reads.Add(accessIndex);
                            break;
                        case AddressOf { Target: ArrayAccess addressedAccess }:
                            reads.Add(addressedAccess.Array);
                            if (addressedAccess.Index is LocalVariable addressedIndex) reads.Add(addressedIndex);
                            break;
                        case AddressOf { Target: LocalVariable addressed }:
                            reads.Add(addressed);
                            break;
                        case AddressOf { Target: FieldReference { Local: { } addressedOwner } }:
                            reads.Add(addressedOwner);
                            break;
                        case ArrayLength length:
                            reads.Add(length.Array);
                            break;
                    }
                }
            }

        return reads;
    }

    // Pure values that are safe to duplicate across uses: other locals (copies) and constants. Memory
    // and field loads are excluded so a load is never re-executed; they are handled post-SSA instead.
    private static bool IsForwardable(IOperand value) =>
        value switch
        {
            LocalVariable => true,
            MemoryOperand => false,
            FieldReference => false,
            ArrayAccess => false,
            _ => true
        };
}
