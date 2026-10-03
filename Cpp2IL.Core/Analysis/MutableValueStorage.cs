using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// A struct copy has independent storage. Field stores and exposed addresses can change that storage
/// without redefining its SSA local, so neither side of such a copy can be forwarded as an alias.
/// </summary>
internal static class MutableValueStorage
{
    internal static HashSet<LocalVariable> Collect(ISILControlFlowGraph graph)
    {
        var result = LocalStorageAccess.Collect(graph);
        // Receiver inference can still label a register holding '&value' with the receiver's value type.
        // Such a register copies an address, not a struct. Require every definition to prove this distinction.
        var definitions = graph.Blocks.SelectMany(b => b.Instructions).Where(i => i.Destination is LocalVariable)
            .GroupBy(i => (LocalVariable)i.Destination!).ToDictionary(g => g.Key, g => g.ToArray());
        var addressHolders = new HashSet<LocalVariable>();
        bool changed;
        do
        {
            changed = false;
            foreach (var pair in definitions)
                if (!addressHolders.Contains(pair.Key) && pair.Value.All(i => i is { OpCode: OpCode.Move, Operands: [_, var value] }
                    && (value is AddressOf || value is LocalVariable source && addressHolders.Contains(source))))
                    changed |= addressHolders.Add(pair.Key);
        } while (changed);
        foreach (var block in graph.Blocks)
        foreach (var instruction in block.Instructions)
        {
            foreach (var operand in instruction.Operands)
            {
                if (operand is AddressOf { Target: LocalVariable local }) result.Add(local);
                if (operand is AddressOf { Target: FieldReference addressed }) AddOwner(addressed);
            }
            // FieldReference is excluded by Instruction.Destination's register-oriented view.
            if (instruction is { OpCode: OpCode.Move, Operands: [FieldReference written, _] }) AddOwner(written);
            // A receiver type alone is not storage evidence: native register locals can still hold
            // an address typed as the pointee. Protect the actual AddressOf/field-store owner above.
        }
        return result;

        void AddOwner(FieldReference field) => AddValue(field.Local, field.Field.DeclaringType);
        void AddValue(LocalVariable local, TypeAnalysisContext? fallback)
        {
            var type = local.Type ?? fallback;
            if (!addressHolders.Contains(local) && type is not (ByRefTypeAnalysisContext or PointerTypeAnalysisContext) && type?.IsValueType == true)
                result.Add(local);
        }
    }
}
