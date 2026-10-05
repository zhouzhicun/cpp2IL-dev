using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis.Inference;

/// <summary>Recover word-valued joins from their constant producers, before a reference consumer can type them.</summary>
internal static class ConstantPhiIntegerRecovery
{
    private sealed class Node(LocalVariable local)
    {
        internal readonly LocalVariable Local = local;
        internal readonly List<Node> Inputs = [], Users = [];
        internal bool Unknown, Nonzero, Phi;
    }

    internal static bool Run(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        if (!cfg.Instructions.Any(i => i is { OpCode: OpCode.Phi, Destination: LocalVariable local }
            && (local.Type == null || local.Type.FullName == "System.Object"))) return false;
        // A pointer/null test or a floating comparison is not an integer demand.
        var roots = cfg.Instructions.Where(i => i.IntegerComparisonWidth == 32
            && i.OpCode is OpCode.CheckEqual or OpCode.CheckNotEqual or OpCode.CheckLess or OpCode.CheckLessUnsigned
                or OpCode.CheckGreater or OpCode.CheckGreaterUnsigned or OpCode.CheckLessOrEqual
                or OpCode.CheckGreaterOrEqual).SelectMany(i => i.Operands.Skip(1).OfType<LocalVariable>()).Distinct().ToArray();
        if (roots.Length == 0) return false;
        var definitions = new Dictionary<LocalVariable, Instruction>();
        var unstable = LocalStorageAccess.Collect(cfg);
        unstable.UnionWith(method.ParameterLocals);
        foreach (var instruction in cfg.Instructions)
        {
            if (instruction.Destination is LocalVariable local && !definitions.TryAdd(local, instruction)) unstable.Add(local);
            // Taking a local's address exposes its storage even when a byref/indirect
            // write has no ISIL destination. One explicit constant definition is then
            // insufficient to prove every value that can reach the join. This direct
            // scan also catches synthetic locals without a stack_* register name.
            foreach (var operand in instruction.Operands)
                if (operand is AddressOf { Target: LocalVariable addressed }) unstable.Add(addressed);
        }
        var nodes = new Dictionary<LocalVariable, Node>();
        var pending = new Queue<Node>();
        Node Get(LocalVariable local)
        {
            if (nodes.TryGetValue(local, out var existing)) return existing;
            var node = new Node(local); nodes.Add(local, node); pending.Enqueue(node); return node;
        }
        foreach (var root in roots) Get(root);
        while (pending.TryDequeue(out var node))
        {
            var local = node.Local;
            if (unstable.Contains(local) || FrameSlots.OffsetOf(local) != null
                || local.Type is { FullName: not ("System.Object" or "System.Int32" or "System.UInt32") }
                || local.ReferenceTypeResolution?.Evidence.Any(e => e.Priority >= 30) == true
                || !definitions.TryGetValue(local, out var definition))
            { node.Unknown = true; continue; }
            node.Phi = definition.OpCode == OpCode.Phi;
            if (!node.Phi && definition is not { OpCode: OpCode.Move, MemoryAccessSize: 0, NativeMemoryAccess: null,
                    NativeMemoryLane: null, IntegerMoveWidth: 0 or 32 or 64, FloatingMoveWidth: 0,
                    SimdMoveWidth: 0, IntegerToFloatBitMoveWidth: 0, Operands.Count: 2 })
            { node.Unknown = true; continue; }
            if (definition.Operands.Count < 2) { node.Unknown = true; continue; }
            foreach (var source in definition.Operands.Skip(1))
                switch (source)
                {
                    case Immediate { Value: >= 0 and <= uint.MaxValue } value:
                        node.Nonzero |= value.Value != 0;
                        break;
                    case LocalVariable input:
                        var dependency = Get(input); node.Inputs.Add(dependency); dependency.Users.Add(node);
                        break;
                    default: node.Unknown = true; break;
                }
        }
        // Unknown leaves and independent nonzero constants flow monotonically through cycles.
        // A cycle itself provides no evidence; in particular all-zero reference joins stay untouched.
        var work = new Queue<Node>(nodes.Values); var queued = nodes.Values.ToHashSet();
        while (work.TryDequeue(out var node))
        {
            queued.Remove(node);
            foreach (var user in node.Users)
            {
                var changed = node.Unknown && !user.Unknown || node.Nonzero && !user.Nonzero;
                user.Unknown |= node.Unknown; user.Nonzero |= node.Nonzero;
                if (changed && queued.Add(user)) work.Enqueue(user);
            }
        }
        var proved = new HashSet<Node>();
        foreach (var root in roots)
            if (nodes[root] is { Unknown: false, Nonzero: true } node && proved.Add(node)) work.Enqueue(node);
        while (work.TryDequeue(out var node))
            foreach (var input in node.Inputs) if (proved.Add(input)) work.Enqueue(input);
        var result = false;
        foreach (var node in proved)
            if (node.Phi && node.Local.Type?.FullName is not ("System.Int32" or "System.UInt32"))
            {
                node.Local.Type = method.AppContext.SystemTypes.SystemUInt32Type;
                node.Local.ReferenceTypeResolution = null;
                result = true;
            }
        return result;
    }
}
