using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

// Read-only evidence from final ISIL. Never repairs or changes the recovered method.
internal sealed class ManagedAddresses
{
    private readonly Dictionary<LocalVariable, Instruction> definitions;
    private readonly int pointerSize;
    public ManagedAddresses(List<Instruction> instructions, int pointerSize)
    {
        this.pointerSize = pointerSize;
        definitions = instructions.Where(i => i.Destination is LocalVariable)
            .GroupBy(i => (LocalVariable)i.Destination!).Where(g => g.Count() == 1)
            .ToDictionary(g => g.Key, g => g.Single());
    }

    public IEnumerable<object> At(Instruction instruction)
    {
        var first = instruction.OpCode == OpCode.Call ? 2 : 1;
        for (var slot = 0; slot < instruction.Operands.Count; slot++)
        {
            var operand = instruction.Operands[slot];
            if (operand is not AddressOf && !(instruction.HasSignatureArguments && slot >= first)) continue;
            var fields = new List<FieldReference>();
            var seen = new HashSet<LocalVariable>();
            var current = operand;
            ArrayAccess? array = null;
            while (seen.Count + fields.Count < 32)
            {
                if (current is LocalVariable local && seen.Add(local)
                    && definitions.TryGetValue(local, out var definition)
                    && definition is { OpCode: OpCode.Move, Operands: [_, var source] })
                { current = source; continue; }
                if (current is AddressOf { Target: FieldReference { Local: { } owner } field })
                { fields.Add(field); current = owner; continue; }
                if (current is AddressOf { Target: ArrayAccess access }) array = access;
                break;
            }
            if (array?.Array.Type is not SzArrayTypeAnalysisContext type || fields.Count == 0) continue;
            var stride = TypeSizes.SizeAndAlignment(type.ElementType, pointerSize)?.Size;
            var leaf = fields[0].Field;
            var leafSize = TypeSizes.SizeAndAlignment(leaf.FieldType, pointerSize)?.Size;
            if (stride is null or <= 0 || leafSize is null or <= 0) continue;
            yield return new {
                argument_slot = instruction.HasSignatureArguments ? (int?)(slot - first) : null,
                header = 4 * pointerSize, stride, field_offset = fields.Sum(f => (long)f.Offset), leaf_size = leafSize,
                managed_leaf_type = leaf.FieldType.FullName, array_type = type.FullName,
                array = array.Array.Name, index = array.Index.ToString(),
                fields = fields.AsEnumerable().Reverse().Select(f => new { owner = f.Field.DeclaringType.FullName, name = f.Field.Name,
                    type = f.Field.FieldType.FullName, offset = f.Offset }).ToArray()
            };
        }
    }
}
