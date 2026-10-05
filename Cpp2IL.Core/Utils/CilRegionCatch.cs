using System;
using System.Collections.Generic;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Utils;

/// <summary>
/// Lay out one independently proved typed catch in a void method. The caller proves the
/// native exception type, protected extent and pre-try captures; this layer verifies CIL
/// membership, entry/exit edges and stack heights. It never infers native EH from a pattern.
/// </summary>
internal static class CilRegionCatch
{
    // CilInstruction equality compares contents. Removing a detached handler's
    // ret/ldarg/nop by value can erase the same opcode in the normal path instead.
    // The caller has proved this region has no ordinary incoming edges.
    internal static HashSet<CilInstruction> DiscardDetached(CilMethodBody body, IEnumerable<CilInstruction> region)
    {
        var discarded = new HashSet<CilInstruction>(region, ReferenceEqualityComparer.Instance);
        for (var n = body.Instructions.Count - 1; n >= 0; n--)
            if (discarded.Contains(body.Instructions[n])) body.Instructions.RemoveAt(n);
        return discarded;
    }

    internal static bool TryApply(CilMethodBody body, CilInstruction analysisGate,
        CilInstruction tryStart, CilInstruction handlerStart, ITypeDefOrRef catchType,
        IReadOnlyCollection<CilInstruction> tryInstructions, IReadOnlyCollection<CilInstruction> handlerInstructions,
        Action<IReadOnlyList<CilInstruction>>? mapAdditional = null)
    {
        if (body.ExceptionHandlers.Count != 0 || body.Owner?.Signature?.ReturnType.ElementType != ElementType.Void
            || catchType == null || analysisGate.OpCode != CilOpCodes.Nop || analysisGate.Operand != null) return false;
        var code = body.Instructions.ToArray();
        var indices = new Dictionary<CilInstruction, int>(ReferenceEqualityComparer.Instance);
        for (var n = 0; n < code.Length; n++) if (!indices.TryAdd(code[n], n)) return false;
        if (!indices.TryGetValue(analysisGate, out var gateAt) || !indices.TryGetValue(tryStart, out var first)
            || !indices.TryGetValue(handlerStart, out var handler)
            || !Members(tryInstructions, out var protectedSet) || !Members(handlerInstructions, out var handlerSet)
            || !protectedSet.Contains(first) || !handlerSet.Contains(handler) || protectedSet.Overlaps(handlerSet)
            || protectedSet.Contains(gateAt) || handlerSet.Contains(gateAt) || Region(0) != 0
            || !StoresException(handlerStart, body, catchType)) return false;
        if (!TryGraph(code, indices, handlerSet, out var graph, out var fallthrough)) return false;
        if (!Covers(first, protectedSet) || !Covers(handler, handlerSet)) return false;

        // Even currently unreachable branches must not form illegal ordinary entries into EH.
        for (var from = 0; from < code.Length; from++)
        foreach (var to in graph[from])
        {
            if (Region(from) == Region(to)) continue;
            if (Region(from) == 0 && Region(to) == 1 && to == first) continue;
            return false; // no handler entry, region fallthrough, cross-region jump or shared exit
        }
        // A valid analysis gate has only an inert normal-entry bridge. It must be encountered
        // on every normal route to the protected entry, rather than be a disconnected marker.
        var bridge = new HashSet<int>(); var cursor = gateAt;
        while (cursor != first)
        {
            if (!bridge.Add(cursor) || Region(cursor) != 0 || graph[cursor].Length != 1
                || code[cursor].OpCode != CilOpCodes.Nop && code[cursor].OpCode != CilOpCodes.Br
                    && code[cursor].OpCode != CilOpCodes.Br_S) return false;
            cursor = graph[cursor][0];
        }
        if (!Reach(0).Contains(first) || Reach(0, gateAt).Contains(first)
            || !TryHeights(body, code, graph, handler, out var heights)
            || !heights.TryGetValue(gateAt, out var gateHeight) || gateHeight != 0
            || !heights.TryGetValue(first, out var firstHeight) || firstHeight != 0
            || !heights.TryGetValue(handler, out var handlerHeight) || handlerHeight != 1) return false;

        // Ordinary branches land just outside the try and enter it by fallthrough. Retaining
        // all old instruction identities preserves the caller's native instruction mapping.
        var entryGate = new CilInstruction(CilOpCodes.Nop);
        var continuation = new CilInstruction(CilOpCodes.Ret);
        var order = code.Where((_, n) => Region(n) == 0).ToList();
        order.Add(entryGate); order.Add(tryStart);
        order.AddRange(code.Where((_, n) => n != first && protectedSet.Contains(n)));
        order.Add(handlerStart);
        order.AddRange(code.Where((_, n) => n != handler && handlerSet.Contains(n)));
        order.Add(continuation);
        var added = new List<CilInstruction> { entryGate, continuation };
        var result = new List<CilInstruction>();
        var changes = new Dictionary<CilInstruction, (CilOpCode Code, object? Operand)>(ReferenceEqualityComparer.Instance);
        for (var n = 0; n < order.Count; n++)
        {
            var instruction = order[n]; result.Add(instruction);
            if (!indices.TryGetValue(instruction, out var original)) continue;
            if (Region(original) != 0 && instruction.OpCode == CilOpCodes.Ret)
                changes[instruction] = (CilOpCodes.Leave, new CilInstructionLabel(continuation));
            else if (instruction.Operand is ICilLabel label)
                changes[instruction] = (LongBranch(instruction.OpCode), new CilInstructionLabel(Target(original, Index(label))));
            else if (instruction.Operand is IList<ICilLabel> labels)
                changes[instruction] = (instruction.OpCode, labels.Select(l => (ICilLabel)new CilInstructionLabel(Target(original, Index(l)))).ToArray());
            if (fallthrough[original] is not { } destination) continue;
            var target = Target(original, destination);
            if (n + 1 < order.Count && ReferenceEquals(target, order[n + 1])) continue;
            var jump = new CilInstruction(CilOpCodes.Br, new CilInstructionLabel(target));
            result.Add(jump); added.Add(jump);
        }

        // Everything above is read-only. A rejected candidate must leave even operands unchanged.
        foreach (var (instruction, change) in changes)
        { instruction.OpCode = change.Code; instruction.Operand = change.Operand; }
        body.Instructions.Clear(); body.Instructions.AddRange(result);
        body.ExceptionHandlers.Add(new CilExceptionHandler
        {
            HandlerType = CilExceptionHandlerType.Exception,
            ExceptionType = catchType,
            TryStart = new CilInstructionLabel(tryStart), TryEnd = new CilInstructionLabel(handlerStart),
            HandlerStart = new CilInstructionLabel(handlerStart), HandlerEnd = new CilInstructionLabel(continuation)
        });
        mapAdditional?.Invoke(added);
        return true;

        bool Members(IReadOnlyCollection<CilInstruction> source, out HashSet<int> members)
        {
            members = [];
            foreach (var i in source)
                if (!indices.TryGetValue(i, out var at) || !members.Add(at)) return false;
            return members.Count != 0;
        }
        int Region(int n) => protectedSet.Contains(n) ? 1 : handlerSet.Contains(n) ? 2 : 0;
        bool Covers(int entry, HashSet<int> members)
        {
            var reached = Reach(entry);
            if (!reached.IsSubsetOf(members)) return false;
            // The lifter retains a void return after a native no-return throw.
            // It is structural padding, not another executable region entry.
            // Preserve its identity, but only admit it when no branch can enter it.
            return members.Except(reached).All(n => n > 0 && code[n].OpCode == CilOpCodes.Ret
                && Region(n - 1) == Region(n) && graph[n - 1].Length == 0
                && (code[n - 1].OpCode == CilOpCodes.Throw || code[n - 1].OpCode == CilOpCodes.Ret)
                && graph.All(successors => !successors.Contains(n)));
        }
        int Index(ICilLabel label) => indices[((CilInstructionLabel)label).Instruction!];
        CilInstruction Target(int from, int to) => Region(from) == 0 && to == first ? entryGate : code[to];
        HashSet<int> Reach(int at, int stop = -1)
        {
            var seen = new HashSet<int>(); var pending = new Stack<int>(); pending.Push(at);
            while (pending.TryPop(out var next))
                if (next != stop && seen.Add(next))
                    foreach (var successor in graph[next]) pending.Push(successor);
            return seen;
        }
    }

    private static bool StoresException(CilInstruction first, CilMethodBody body, ITypeDefOrRef type)
    {
        CilLocalVariable? local = first.OpCode.Code switch
        {
            CilCode.Stloc or CilCode.Stloc_S => first.Operand as CilLocalVariable,
            CilCode.Stloc_0 => body.LocalVariables.ElementAtOrDefault(0),
            CilCode.Stloc_1 => body.LocalVariables.ElementAtOrDefault(1),
            CilCode.Stloc_2 => body.LocalVariables.ElementAtOrDefault(2),
            CilCode.Stloc_3 => body.LocalVariables.ElementAtOrDefault(3),
            _ => null
        };
        // The caller already proved this is a managed exception class. The capture must
        // store that same reference (object is also a lossless exception-stack sink).
        return local != null && body.LocalVariables.Contains(local)
            && local.VariableType.ElementType is ElementType.Class or ElementType.Object
            && (SignatureComparer.Default.Equals(local.VariableType, type.ToTypeSignature(false))
                || local.VariableType.ElementType == ElementType.Object);
    }

    private static bool TryGraph(CilInstruction[] code, Dictionary<CilInstruction, int> indices, HashSet<int> handlers,
        out int[][] graph, out int?[] fallthrough)
    {
        graph = new int[code.Length][]; fallthrough = new int?[code.Length];
        for (var n = 0; n < code.Length; n++)
        {
            var i = code[n]; var successors = new List<int>();
            // Prefix groups (especially tail./constrained.) require indivisible layout and
            // separate exit semantics. This first region form deliberately does not move them.
            if (i.OpCode.OpCodeType == CilOpCodeType.Prefix
                || i.OpCode == CilOpCodes.Jmp || i.OpCode == CilOpCodes.Calli
                || i.OpCode == CilOpCodes.Leave || i.OpCode == CilOpCodes.Leave_S
                || i.OpCode == CilOpCodes.Endfinally || i.OpCode == CilOpCodes.Endfilter
                || i.OpCode == CilOpCodes.Rethrow && !handlers.Contains(n)) return false;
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

    private static bool TryHeights(CilMethodBody body, CilInstruction[] code, int[][] graph, int handler,
        out Dictionary<int, int> heights)
    {
        heights = [];
        var pending = new Queue<(int Index, int Height)>(); pending.Enqueue((0, 0)); pending.Enqueue((handler, 1));
        while (pending.TryDequeue(out var state))
        {
            var (index, height) = state;
            if (heights.TryGetValue(index, out var old))
            { if (height != old) return false; continue; }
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
