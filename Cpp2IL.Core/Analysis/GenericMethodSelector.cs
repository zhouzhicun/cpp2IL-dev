using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

internal static class GenericMethodSelector
{
    private sealed class Node
    {
        public IOperand Selector = null!;
        public Instruction? Phi;
        public List<Node> Inputs = [];
    }

    // A MethodInfo phi describes a choice of method instantiations, not one representative handle type.
    // Validate the entire graph before adding matching integer phis on the same incoming edges.
    internal static bool TryCreate(MethodAnalysisContext method, IOperand source,
        Dictionary<LocalVariable, Instruction> definitions, Dictionary<Instruction, Block> homeBlock,
        out IOperand selector, out SortedDictionary<int, MethodAnalysisContext> targets)
    {
        selector = new Immediate(0);
        targets = [];
        if (method.ControlFlowGraph is not { } cfg)
            return false;

        var definitionCounts = new Dictionary<LocalVariable, int>();
        foreach (var block in cfg.Blocks)
            foreach (var instruction in block.Instructions)
                if (instruction.Destination is LocalVariable destination)
                    definitionCounts[destination] = definitionCounts.GetValueOrDefault(destination) + 1;

        var candidates = new List<ConcreteGenericMethodAnalysisContext>();
        var nodes = new Dictionary<LocalVariable, Node>();
        var visiting = new HashSet<LocalVariable>();
        var phis = new List<Node>(); // dependencies precede their users, including shared subgraphs
        if (Read(source, 0) is not { } root || candidates.Count == 0)
            return false;
        // Splitting currently rejoins only the ordinary return local; floating/HFA lane reads still name
        // the old call, and aggregate returns can also require a hidden buffer. Leave those calls intact.
        if (candidates.Count > 1 && candidates.Any(candidate => !CanSplitReturn(candidate)))
            return false;

        for (var i = 0; i < candidates.Count; i++)
            targets[i] = candidates[i];
        if (candidates.Count == 1)
            return true;

        foreach (var node in phis)
        {
            var phi = node.Phi!;
            var block = homeBlock[phi];
            var local = new LocalVariable("genericMethodKey", new Register(null, "GMKEY"), method.AppContext.SystemTypes.SystemInt32Type);
            var operands = new List<IOperand> { local };
            operands.AddRange(node.Inputs.Select(input => input.Selector));
            var mirror = new Instruction(-1, OpCode.Phi, operands);
            block.Instructions.Insert(block.Instructions.IndexOf(phi) + 1, mirror);
            definitions[local] = mirror;
            homeBlock[mirror] = block;
            node.Selector = local;
        }
        selector = root.Selector;
        return true;

        Node? Read(IOperand operand, int depth)
        {
            if (depth > 256)
                return null;
            if (operand is RuntimeMethodInfoAnalysisContext { RepresentedMethod: ConcreteGenericMethodAnalysisContext { MethodGenericParameters.Count: > 0 } candidate })
            {
                if (candidates.Count > 0 && !Compatible(candidates[0], candidate))
                    return null;
                var index = candidates.FindIndex(existing => MethodIdentity.Same(existing, candidate));
                if (index < 0)
                {
                    index = candidates.Count;
                    candidates.Add(candidate);
                }
                return new Node { Selector = new Immediate(index) };
            }
            if (operand is not LocalVariable local || definitionCounts.GetValueOrDefault(local) != 1)
                return null;
            if (nodes.TryGetValue(local, out var known))
                return known;
            if (!visiting.Add(local) || !definitions.TryGetValue(local, out var definition)
                || !ReferenceEquals(definition.Destination, local)
                || !homeBlock.TryGetValue(definition, out var home) || !cfg.Blocks.Contains(home) || !home.Instructions.Contains(definition))
                return null;

            Node? result = null;
            if (definition is { OpCode: OpCode.Move, Operands: [_, var copied] })
                result = Read(copied, depth + 1);
            else if (definition.OpCode == OpCode.Phi && home.Predecessors.Count > 0
                && definition.Operands.Count == home.Predecessors.Count + 1)
            {
                var inputs = new List<Node>();
                foreach (var input in definition.Operands.Skip(1))
                {
                    if (Read(input, depth + 1) is not { } child)
                        return null;
                    inputs.Add(child);
                }
                result = new Node { Phi = definition, Inputs = inputs };
                phis.Add(result);
            }
            visiting.Remove(local);
            if (result != null)
                nodes[local] = result;
            return result;
        }
    }

    private static bool CanSplitReturn(MethodAnalysisContext method)
    {
        var type = method.ReturnType;
        if (method.IsVoid)
            return true;
        if (type is GenericParameterTypeAnalysisContext)
            return false; // its native return convention is not known here
        return !type.IsValueType || type.FullName is "System.Boolean" or "System.Char" or "System.SByte" or "System.Byte"
            or "System.Int16" or "System.UInt16" or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64"
            or "System.IntPtr" or "System.UIntPtr";
    }

    private static bool Compatible(ConcreteGenericMethodAnalysisContext a, ConcreteGenericMethodAnalysisContext b)
    {
        if (!MethodIdentity.Same(a.BaseMethodContext, b.BaseMethodContext)
            || !MethodIdentity.SameType(a.DeclaringType, b.DeclaringType)
            || !MethodIdentity.SameArguments(a.TypeGenericParameters, b.TypeGenericParameters)
            || !MethodIdentity.SameType(a.ReturnType, b.ReturnType)
            || a.Parameters.Count != b.Parameters.Count)
            return false;
        for (var i = 0; i < a.Parameters.Count; i++)
            if (!MethodIdentity.SameType(a.Parameters[i].ParameterType, b.Parameters[i].ParameterType))
                return false;
        return true;
    }
}
