using System;
using System.Collections.Generic;
using System.Linq;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;

namespace Cpp2IL.Core.Utils;

/// <summary>
/// Emit a finally for a separately proven native protected region. Reachability, rather
/// than physical instruction order, determines membership (including cold throw blocks).
/// This does not prove that the original native cleanup is an exception handler.
/// </summary>
internal static class CilRegionFinally
{
    internal static bool TryApply(CilMethodBody body, CilInstruction tryStart,
        CilInstruction cleanupStart, CilInstruction continuation,
        Action<IReadOnlyList<CilInstruction>>? mapAdditional = null,
        Func<IReadOnlyList<CilInstruction>, IReadOnlyList<CilInstruction>, bool>? validateProtected = null, Action<string>? trace = null)
    {
        if (body.ExceptionHandlers.Count != 0) return false;
        var code = body.Instructions.ToArray();
        var indices = new Dictionary<CilInstruction, int>(ReferenceEqualityComparer.Instance);
        for (var n = 0; n < code.Length; n++) if (!indices.TryAdd(code[n], n)) return false;
        if (!indices.TryGetValue(tryStart, out var first) || !indices.ContainsKey(cleanupStart)
            || !indices.ContainsKey(continuation) || ReferenceEquals(tryStart, cleanupStart)
            || ReferenceEquals(tryStart, continuation) || ReferenceEquals(cleanupStart, continuation)) return false;
        if (!TryGraph(code, indices, out var graph, out var fallthrough)
            || !TryHeights(body, code, graph, out var heights)) { trace?.Invoke("CIL graph/stack proof failed"); return false; }
        var clean = indices[cleanupStart]; var next = indices[continuation];
        if (!Collect(first, clean, next, out var protectedSet)
            || !Collect(clean, next, first, out var cleanupSet)
            || protectedSet.Overlaps(cleanupSet)
            || !Empty(first) || !Empty(clean) || !Empty(next)) { trace?.Invoke($"CIL region/entry stack proof failed: {first}, {clean}, {next}"); return false; }
        if (validateProtected != null && !validateProtected(code.Where((_, n) => protectedSet.Contains(n)).ToArray(),
                code.Where((_, n) => heights.ContainsKey(n)).ToArray()))
        { trace?.Invoke("CIL native coverage proof failed"); return false; }

        // Also inspect unreachable incoming edges: a later simplification must not make
        // an entry that bypasses try setup, or an ordinary entry into the handler, legal.
        for (var from = 0; from < code.Length; from++)
        foreach (var to in graph[from])
        {
            var a = Region(from); var b = Region(to);
            if (a == b) continue;
            if (a == 0 && b == 1 && to == first) continue;
            if (a == 1 && b == 2 && to == clean) continue;
            if (a == 2 && b == 0 && to == next) continue;
            trace?.Invoke($"CIL illegal region edge: {from} ({a}) -> {to} ({b}); entry {first}"); return false;
        }
        if (Region(0) != 0 && first != 0) return false;

        // Use a gate outside the try for ordinary branches to its entry. Branching from
        // outside directly into a protected range is not a legal CIL region transition.
        var gate = new CilInstruction(CilOpCodes.Nop);
        var leave = new CilInstruction(CilOpCodes.Leave, new CilInstructionLabel(continuation));
        var endFinally = new CilInstruction(CilOpCodes.Endfinally);
        var handlerEnd = new CilInstruction(CilOpCodes.Br, new CilInstructionLabel(continuation));
        var order = new List<CilInstruction>();
        order.AddRange(code.Where((_, n) => Region(n) == 0 && n < first));
        order.Add(gate);
        order.Add(tryStart);
        order.AddRange(code.Where((_, n) => n != first && protectedSet.Contains(n)));
        order.Add(leave);
        order.Add(cleanupStart);
        order.AddRange(code.Where((_, n) => n != clean && cleanupSet.Contains(n)));
        order.Add(endFinally);
        order.Add(handlerEnd);
        order.AddRange(code.Where((_, n) => Region(n) == 0 && n >= first));

        var result = new List<CilInstruction>();
        var added = new List<CilInstruction> { gate, leave, endFinally, handlerEnd };
        var branches = new Dictionary<CilInstruction, object>(ReferenceEqualityComparer.Instance);
        for (var n = 0; n < order.Count; n++)
        {
            var instruction = order[n]; result.Add(instruction);
            if (!indices.TryGetValue(instruction, out var original)) continue;
            if (instruction.Operand is ICilLabel label)
                branches.Add(instruction, new CilInstructionLabel(Target(original, Index(label))));
            else if (instruction.Operand is IList<ICilLabel> labels)
                branches.Add(instruction, labels.Select(l => (ICilLabel)new CilInstructionLabel(Target(original, Index(l)))).ToArray());
            if (fallthrough[original] is not { } destination) continue;
            var target = Target(original, destination);
            if (n + 1 < order.Count && ReferenceEquals(target, order[n + 1])) continue;
            var jump = new CilInstruction(CilOpCodes.Br, new CilInstructionLabel(target));
            result.Add(jump); added.Add(jump);
        }

        // All rejection checks precede mutation. Existing instructions keep their
        // identity so the caller's CIL-to-native evidence map remains valid.
        foreach (var (instruction, operand) in branches)
        {
            instruction.Operand = operand;
            instruction.OpCode = LongBranch(instruction.OpCode);
        }
        body.Instructions.Clear(); body.Instructions.AddRange(result);
        body.ExceptionHandlers.Add(new CilExceptionHandler
        {
            HandlerType = CilExceptionHandlerType.Finally,
            TryStart = new CilInstructionLabel(tryStart),
            TryEnd = new CilInstructionLabel(cleanupStart),
            HandlerStart = new CilInstructionLabel(cleanupStart),
            HandlerEnd = new CilInstructionLabel(handlerEnd)
        });
        mapAdditional?.Invoke(added);
        return true;

        bool Empty(int i) => heights.TryGetValue(i, out var height) && height == 0;
        int Region(int i) => protectedSet.Contains(i) ? 1 : cleanupSet.Contains(i) ? 2 : 0;
        int Index(ICilLabel label) => indices[((CilInstructionLabel)label).Instruction!];
        CilInstruction Target(int from, int to)
        {
            if (Region(from) == 1 && to == clean) return leave;
            if (Region(from) == 2 && to == next) return endFinally;
            if (Region(from) == 0 && to == first) return gate;
            return code[to];
        }
        bool Collect(int entry, int stop, int forbidden, out HashSet<int> members)
        {
            members = new HashSet<int>(); var pending = new Stack<int>(); pending.Push(entry);
            var reachesStop = false;
            while (pending.TryPop(out var at))
            {
                if (at == stop) { reachesStop = true; continue; }
                if (at == forbidden) return false;
                if (!members.Add(at)) continue;
                if (code[at].OpCode.FlowControl == CilFlowControl.Return) return false;
                foreach (var successor in graph[at]) pending.Push(successor);
            }
            return reachesStop;
        }
    }

    private static bool TryGraph(CilInstruction[] code, Dictionary<CilInstruction, int> indices,
        out int[][] graph, out int?[] fallthrough)
    {
        graph = new int[code.Length][]; fallthrough = new int?[code.Length];
        for (var n = 0; n < code.Length; n++)
        {
            var i = code[n]; var successors = new List<int>();
            if (i.OpCode == CilOpCodes.Jmp || i.OpCode == CilOpCodes.Calli
                || i.OpCode == CilOpCodes.Leave || i.OpCode == CilOpCodes.Leave_S
                || i.OpCode == CilOpCodes.Endfinally || i.OpCode == CilOpCodes.Endfilter
                || i.OpCode == CilOpCodes.Rethrow) return false;
            var flow = i.OpCode.FlowControl;
            if (flow is CilFlowControl.Branch or CilFlowControl.ConditionalBranch)
            {
                var labels = i.OpCode == CilOpCodes.Switch
                    ? i.Operand is IList<ICilLabel> list ? list.ToArray() : null
                    : i.Operand is ICilLabel label ? new[] { label } : null;
                if (labels == null) return false;
                foreach (var target in labels)
                {
                    if (target is not CilInstructionLabel { Instruction: { } instruction }
                        || !indices.TryGetValue(instruction, out var at)) return false;
                    successors.Add(at);
                }
            }
            else if (i.Operand is ICilLabel or IList<ICilLabel>
                || flow is not (CilFlowControl.Return or CilFlowControl.Throw or CilFlowControl.Next
                    or CilFlowControl.Call or CilFlowControl.Break)) return false;
            if (flow is not (CilFlowControl.Branch or CilFlowControl.Return or CilFlowControl.Throw))
            {
                if (n + 1 == code.Length) return false;
                successors.Add(n + 1); fallthrough[n] = n + 1;
            }
            graph[n] = successors.ToArray();
        }
        return code.Length != 0;
    }

    private static bool TryHeights(CilMethodBody body, CilInstruction[] code, int[][] graph,
        out Dictionary<int, int> heights)
    {
        heights = new Dictionary<int, int>();
        var pending = new Queue<(int Index, int Height)>(); pending.Enqueue((0, 0));
        while (pending.TryDequeue(out var state))
        {
            var (index, height) = state;
            if (heights.TryGetValue(index, out var old))
            {
                if (height != old) return false;
                continue;
            }
            heights.Add(index, height); var i = code[index];
            int pop, push;
            try { pop = i.GetStackPopCount(body); push = i.GetStackPushCount(); }
            catch (Exception error) when (error is InvalidOperationException or ArgumentException or NotSupportedException) { return false; }
            if (pop < 0 || push < 0 || height < pop) return false;
            var after = height - pop + push;
            if (i.OpCode.FlowControl is CilFlowControl.Return or CilFlowControl.Throw && after != 0) return false;
            foreach (var successor in graph[index]) pending.Enqueue((successor, after));
        }
        return true;
    }

    private static CilOpCode LongBranch(CilOpCode code) => code.Code switch
    {
        CilCode.Br_S => CilOpCodes.Br, CilCode.Brfalse_S => CilOpCodes.Brfalse,
        CilCode.Brtrue_S => CilOpCodes.Brtrue, CilCode.Beq_S => CilOpCodes.Beq,
        CilCode.Bne_Un_S => CilOpCodes.Bne_Un, CilCode.Bge_S => CilOpCodes.Bge,
        CilCode.Bge_Un_S => CilOpCodes.Bge_Un, CilCode.Bgt_S => CilOpCodes.Bgt,
        CilCode.Bgt_Un_S => CilOpCodes.Bgt_Un, CilCode.Ble_S => CilOpCodes.Ble,
        CilCode.Ble_Un_S => CilOpCodes.Ble_Un, CilCode.Blt_S => CilOpCodes.Blt,
        CilCode.Blt_Un_S => CilOpCodes.Blt_Un, _ => code
    };
}
