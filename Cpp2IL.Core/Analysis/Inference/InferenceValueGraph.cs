using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis.Inference;

/// <summary>
/// A method-local topology snapshot, rebuilt after graph rewrites. Values are local
/// identities, not register names or types. Edges express a particular dependency;
/// a phi dependency is not a bidirectional value equality or a memory alias.
/// </summary>
internal sealed class InferenceValueGraph
{
    internal readonly record struct Closure(HashSet<LocalVariable> Values, int VisitedValues, int VisitedEdges);
    internal IReadOnlyList<Instruction> Instructions { get; }
    internal HashSet<LocalVariable> Locals { get; }
    internal Dictionary<LocalVariable, List<Instruction>> Definitions { get; } = new();
    private readonly Dictionary<LocalVariable, List<LocalVariable>> _representationUsers = new();
    private readonly Dictionary<LocalVariable, List<LocalVariable>> _phiInputs = new();

    internal InferenceValueGraph(MethodAnalysisContext method)
    {
        Instructions = method.ControlFlowGraph!.Instructions.ToArray();
        Locals = new(method.ParameterLocals);
        foreach (var instruction in Instructions)
        {
            foreach (var operand in instruction.Operands)
                Locals.UnionWith(OperandLocals.Read(operand));
            if (instruction.Destination is LocalVariable destination)
            {
                if (!Definitions.TryGetValue(destination, out var body)) Definitions[destination] = body = [];
                body.Add(instruction);
            }
            if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable to, LocalVariable from] })
            {
                // This relation only excludes managed-reference interpretation.
                // It must NOT be used to equate managed types across a narrow copy.
                Edge(_representationUsers, from, to);
                Edge(_representationUsers, to, from);
            }
            else if (instruction.OpCode == OpCode.Phi && instruction.Destination is LocalVariable joined)
                foreach (var input in instruction.Operands.Skip(1).OfType<LocalVariable>())
                {
                    Edge(_representationUsers, input, joined);
                    Edge(_phiInputs, joined, input);
                }
        }
    }

    internal Closure NonReferenceClosure(IEnumerable<LocalVariable> seeds, HashSet<LocalVariable> referenceBoundaries)
        => Reachable(_representationUsers, seeds, referenceBoundaries);

    internal Closure ReadThroughPhis(IEnumerable<LocalVariable> consumed)
        => Reachable(_phiInputs, consumed, null);

    private static void Edge(Dictionary<LocalVariable, List<LocalVariable>> edges, LocalVariable source, LocalVariable target)
    {
        if (!edges.TryGetValue(source, out var users)) edges[source] = users = [];
        users.Add(target);
    }

    private static Closure Reachable(Dictionary<LocalVariable, List<LocalVariable>> edges,
        IEnumerable<LocalVariable> seeds, HashSet<LocalVariable>? barriers)
    {
        var known = new HashSet<LocalVariable>(seeds);
        var work = new Queue<LocalVariable>(known);
        var visits = 0; var edgeVisits = 0;
        while (work.TryDequeue(out var value))
        {
            visits++;
            if (!edges.TryGetValue(value, out var users)) continue;
            foreach (var user in users)
            {
                edgeVisits++;
                if (barriers?.Contains(user) != true && known.Add(user)) work.Enqueue(user);
            }
        }
        return new(known, visits, edgeVisits);
    }
}
