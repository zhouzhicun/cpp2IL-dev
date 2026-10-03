using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.ISIL;

/// <summary>Exhaustive metadata proof for a native offset-selected static field read.</summary>
public sealed record StaticFieldChoices(TypeAnalysisContext FieldType,
    IReadOnlyList<(long Index, FieldAnalysisContext Field)> Cases) : IOperand
{
    public override string ToString() => string.Join(", ", Cases.Select(c => $"{c.Index:X}: {c.Field.DeclaringType.FullName}.{c.Field.Name}"));
}
