using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Prove integer comparisons from bounded sets of possible SSA values. Conditional selects
/// become phi nodes, so even unknown conditions can establish a finite result domain.
/// This is an over-approximation: no relationship between two operands is assumed.
/// </summary>
internal static class FiniteIntegerBranchRecovery
{
    private const int MaxValues = 16;
    private sealed class Node
    {
        internal Instruction? Definition;
        internal IOperand[] Inputs = [];
        internal readonly List<Node> Users = [];
        // Empty = not yet established; null = unknown. Sets only grow, then become unknown.
        internal HashSet<long>? Values = [];
    }

    internal static bool Run(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var comparisons = cfg.Instructions.Where(i => i.IntegerComparisonWidth is 32 or 64
            && IsComparison(i.OpCode) && i.Operands.Count == 3 && Plain(i)).ToArray();
        if (comparisons.Length == 0) return false;
        if (cfg.Blocks.Any(b => b.Instructions.Any(i => i.OpCode == OpCode.Phi
            && i.Operands.Count != b.Predecessors.Count + 1))) return false;

        var definitions = new Dictionary<LocalVariable, Instruction>();
        var unstable = LocalStorageAccess.Collect(cfg);
        unstable.UnionWith(method.ParameterLocals);
        foreach (var instruction in cfg.Instructions)
        {
            if (instruction.Destination is LocalVariable local && !definitions.TryAdd(local, instruction)) unstable.Add(local);
            foreach (var operand in instruction.Operands) Exposed(operand, unstable);
            if (instruction is { OpCode: OpCode.Move, Operands: [FieldReference field, _] }) unstable.Add(field.Local);
        }

        // Build only the dependency slice used by comparisons, not all locals in a large method.
        var nodes = new Dictionary<LocalVariable, Node>();
        var discover = new Queue<(LocalVariable Local, Node Node)>();
        Node Get(LocalVariable local)
        {
            if (nodes.TryGetValue(local, out var node)) return node;
            node = new(); nodes.Add(local, node); discover.Enqueue((local, node)); return node;
        }
        foreach (var comparison in comparisons)
            foreach (var local in comparison.Operands.Skip(1).OfType<LocalVariable>()) Get(local);
        while (discover.TryDequeue(out var item))
        {
            var (local, node) = item;
            if (unstable.Contains(local) || FrameSlots.OffsetOf(local) != null
                || !definitions.TryGetValue(local, out var definition) || !Plain(definition))
            { node.Values = null; continue; }
            node.Definition = definition;
            node.Inputs = definition.OpCode switch
            {
                OpCode.Phi when definition.Operands.Count > 1 => definition.Operands.Skip(1).ToArray(),
                OpCode.Move when definition.Operands.Count == 2 && definition.IntegerMoveWidth is 0 or 32 or 64
                    => [definition.Operands[1]],
                OpCode.Convert when definition.Operands is [_, TypeAnalysisContext target, var source]
                    && IsNarrowInteger(target) => [source],
                _ => [],
            };
            if (node.Inputs.Length == 0) node.Values = null;
            foreach (var input in node.Inputs)
                if (input is LocalVariable dependency) Get(dependency).Users.Add(node);
                else if (input is not Immediate) node.Values = null;
        }

        var work = new Queue<Node>(nodes.Values);
        var queued = nodes.Values.ToHashSet();
        HashSet<long>? Values(IOperand operand) => operand switch
        {
            Immediate literal => [literal.Value],
            LocalVariable local when nodes.TryGetValue(local, out var node) => node.Values,
            _ => null,
        };
        void EnqueueUsers(Node node)
        {
            foreach (var user in node.Users) if (queued.Add(user)) work.Enqueue(user);
        }
        void Solve()
        {
            while (work.TryDequeue(out var node))
            {
                queued.Remove(node);
                if (node.Values == null) continue;
                var changed = false;
                foreach (var input in node.Inputs)
                {
                    if (Values(input) is not { } values) { node.Values = null; changed = true; break; }
                    // Snapshot handles a phi's self-edge without mutating an active enumerator.
                    foreach (var value in values.ToArray())
                    {
                        changed |= node.Values.Add(Transfer(node.Definition!, value));
                        if (node.Values.Count > MaxValues) { node.Values = null; break; }
                    }
                    if (node.Values == null) break;
                }
                if (changed) EnqueueUsers(node);
            }
        }
        Solve();
        // A cycle with no independent producer is not a proof, including when another phi
        // merges that cycle with a constant. Propagate the uncertainty before rewriting.
        foreach (var node in nodes.Values)
            if (node.Values is { Count: 0 }) { node.Values = null; EnqueueUsers(node); }
        Solve();

        var result = false;
        foreach (var comparison in comparisons)
        {
            if (Values(comparison.Operands[1]) is not { Count: > 0 } left
                || Values(comparison.Operands[2]) is not { Count: > 0 } right) continue;
            bool? answer = null; var consistent = true;
            foreach (var a in left)
            foreach (var b in right)
            {
                var current = Compare(comparison, a, b);
                if (answer.HasValue && answer.Value != current) consistent = false;
                answer = current;
            }
            if (!consistent || !answer.HasValue) continue;
            var destination = comparison.Operands[0];
            comparison.OpCode = OpCode.Move;
            comparison.SetOperands(destination, new Immediate(answer.Value ? 1 : 0));
            result = true;
        }
        if (result)
        {
            SsaSimplifier.Run(method);
            ConstantBranchFolder.RunSsa(method);
        }
        return result;
    }

    private static bool Plain(Instruction i) => i.NativeMemoryAccess == null && i.MemoryAccessSize == 0
        && i.NativeMemoryLane == null && i.NativeSimdOperation == null && i.FloatingMoveWidth == 0
        && i.FloatingArithmeticWidth == 0 && i.SimdMoveWidth == 0 && i.IntegerToFloatBitMoveWidth == 0
        && i.ImplicitDefinition == null && i.AggregateStoreSize == 0 && i.AggregateFrameDefinitions is not { Count: > 0 }
        && i.PreResolvedMethod == null && i.ResolvedCallName == null && i.NativePrototype == null
        && i.NativeHelperSummary == null && i.CallArgumentLayout == CallArgumentLayout.Unspecified;

    private static void Exposed(IOperand? operand, HashSet<LocalVariable> unstable)
    {
        switch (operand)
        {
            case AddressOf { Target: LocalVariable local }: unstable.Add(local); break;
            case AddressOf { Target: FieldReference field }: unstable.Add(field.Local); break;
            case AddressOf address: Exposed(address.Target, unstable); break;
            case MemoryOperand memory: Exposed(memory.Base, unstable); Exposed(memory.Index, unstable); break;
        }
    }

    private static bool IsNarrowInteger(TypeAnalysisContext type) => type.FullName is
        "System.SByte" or "System.Byte" or "System.Int16" or "System.UInt16" or "System.Char" or "System.Int32" or "System.UInt32";

    private static long Transfer(Instruction i, long value) => i.OpCode switch
    {
        OpCode.Move when i.IntegerMoveWidth == 32 => unchecked((uint)value),
        OpCode.Convert => ((TypeAnalysisContext)i.Operands[1]).FullName switch
        {
            "System.SByte" => unchecked((sbyte)value), "System.Byte" => unchecked((byte)value),
            "System.Int16" => unchecked((short)value), "System.UInt16" or "System.Char" => unchecked((ushort)value),
            "System.Int32" => unchecked((int)value), "System.UInt32" => unchecked((uint)value),
            _ => value,
        },
        _ => value,
    };

    private static bool IsComparison(OpCode code) => code is OpCode.CheckEqual or OpCode.CheckNotEqual
        or OpCode.CheckLess or OpCode.CheckLessOrEqual or OpCode.CheckGreater or OpCode.CheckGreaterOrEqual
        or OpCode.CheckLessUnsigned or OpCode.CheckLessOrEqualUnsigned or OpCode.CheckGreaterUnsigned or OpCode.CheckGreaterOrEqualUnsigned;

    private static bool Compare(Instruction i, long a, long b)
    {
        var sa = i.IntegerComparisonWidth == 32 ? unchecked((int)a) : a;
        var sb = i.IntegerComparisonWidth == 32 ? unchecked((int)b) : b;
        var ua = i.IntegerComparisonWidth == 32 ? unchecked((uint)a) : unchecked((ulong)a);
        var ub = i.IntegerComparisonWidth == 32 ? unchecked((uint)b) : unchecked((ulong)b);
        return i.OpCode switch
        {
            OpCode.CheckEqual => ua == ub, OpCode.CheckNotEqual => ua != ub,
            OpCode.CheckLess => sa < sb, OpCode.CheckLessOrEqual => sa <= sb,
            OpCode.CheckGreater => sa > sb, OpCode.CheckGreaterOrEqual => sa >= sb,
            OpCode.CheckLessUnsigned => ua < ub, OpCode.CheckLessOrEqualUnsigned => ua <= ub,
            OpCode.CheckGreaterUnsigned => ua > ub, OpCode.CheckGreaterOrEqualUnsigned => ua >= ub,
            _ => false,
        };
    }
}
