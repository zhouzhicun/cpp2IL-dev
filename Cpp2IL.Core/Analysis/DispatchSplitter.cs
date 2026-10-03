using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Splits one indirect call whose target is a phi tree of several resolvable targets (a tail-merged dispatch) into
/// one direct call per target: a key is threaded beside the tree's leaves and through mirror phis, the call block is
/// cut at the call into <c>if (key == k0) M0(..) else if (key == k1) M1(..) ...</c>, and the results rejoin in a phi.
/// </summary>
internal static class DispatchSplitter
{
    /// <param name="phis">the phi tree from the top (the call target's phi) down, depth first</param>
    /// <param name="passThrough">tree nodes that only add a constant over an inner phi</param>
    /// <param name="leafKeys">for every leaf definition, the operand holding its key: a constant, or a local already
    /// holding it</param>
    /// <param name="targets">the method each key selects</param>
    /// <param name="matchFor">the match describing the dispatch for the per-target call rewrite</param>
    public static bool Split(MethodAnalysisContext method, Instruction dispatch, Block dispatchBlock, Instruction topPhi,
        List<Instruction> phis, Dictionary<Instruction, Instruction> passThrough, Dictionary<Instruction, IOperand> leafKeys,
        SortedDictionary<int, MethodAnalysisContext> targets, Func<MethodAnalysisContext, InterfaceDispatchRecovery.Match> matchFor,
        Dictionary<LocalVariable, Instruction> definitions, Dictionary<Instruction, Block> homeBlock)
    {
        var dispatchIndex = dispatchBlock.Instructions.IndexOf(dispatch);
        if (dispatchIndex < 0)
            return false;

        var cfg = method.ControlFlowGraph!;
        var int32 = method.AppContext.SystemTypes.SystemInt32Type;

        // thread the key through the phi tree: a local beside each leaf holding its key, and a mirror phi beside
        // every phi of the tree
        var slotOf = new Dictionary<Instruction, IOperand>();
        foreach (var (definition, keyOperand) in leafKeys)
        {
            if (!homeBlock.TryGetValue(definition, out var leafBlock))
                return false;

            if (keyOperand is LocalVariable keyLocal)
            {
                slotOf[definition] = keyLocal;
                continue;
            }

            var constant = new LocalVariable("dispatchKey", new Register(null, "DKEY"), int32);
            var move = new Instruction(-1, OpCode.Move, constant, keyOperand);
            // after the leaf when it defines a value, before it when it is the helper call whose operand is the key
            var at = leafBlock.Instructions.IndexOf(definition) + (definition.IsCall ? 0 : 1);
            leafBlock.Instructions.Insert(at, move);
            definitions[constant] = move;
            homeBlock[move] = leafBlock;
            slotOf[definition] = constant;
        }

        // phis in dependency order: a phi's inputs are leaves or phis collected after it (depth first), so walk backwards
        for (var i = phis.Count - 1; i >= 0; i--)
        {
            var phi = phis[i];
            if (!homeBlock.TryGetValue(phi, out var phiBlock))
                return false;

            var operands = new List<IOperand> { new LocalVariable("dispatchKey", new Register(null, "DKEY"), int32) };
            foreach (var input in phi.Operands.Skip(1))
            {
                if (input is not LocalVariable inputLocal || InterfaceDispatchRecovery.ChaseCopies(definitions, inputLocal) is not { } inputDefinition)
                    return false;
                while (passThrough.TryGetValue(inputDefinition, out var inner))
                    inputDefinition = inner; // a constant added on top of a phi of sums carries that phi's slot
                if (!slotOf.TryGetValue(inputDefinition, out var inputSlot))
                    return false;
                operands.Add(inputSlot);
            }

            var mirror = new Instruction(-1, OpCode.Phi, operands);
            var lastPhi = phiBlock.Instructions.FindLastIndex(x => x.OpCode == OpCode.Phi);
            phiBlock.Instructions.Insert(lastPhi + 1, mirror);
            definitions[(LocalVariable)operands[0]] = mirror;
            homeBlock[mirror] = phiBlock;
            slotOf[phi] = operands[0];
        }

        var selector = (LocalVariable)slotOf[topPhi];

        return SplitWithSelector(method, dispatch, dispatchBlock, selector, targets, matchFor, definitions, homeBlock);
    }

    internal static bool SplitWithSelector(MethodAnalysisContext method, Instruction dispatch, Block dispatchBlock,
        IOperand selector, SortedDictionary<int, MethodAnalysisContext> targets,
        Func<MethodAnalysisContext, InterfaceDispatchRecovery.Match> matchFor,
        Dictionary<LocalVariable, Instruction> definitions, Dictionary<Instruction, Block> homeBlock,
        Action<Instruction, MethodAnalysisContext>? prepareCall = null)
    {
        var dispatchIndex = dispatchBlock.Instructions.IndexOf(dispatch);
        if (dispatchIndex < 0 || targets.Count < 2)
            return false;
        var cfg = method.ControlFlowGraph!;

        // split the call block: everything after the call moves to a new block that the per-slot calls rejoin
        // The mirror phis above may have been inserted before the dispatch in this same block.
        dispatchIndex = dispatchBlock.Instructions.IndexOf(dispatch);
        var nextId = cfg.Blocks.Max(b => b.ID) + 1;
        var post = new Block { ID = nextId++ };
        // (the same instruction object can sit in the block twice after earlier rewrites: drop every occurrence)
        post.Instructions.AddRange(dispatchBlock.Instructions.Skip(dispatchIndex + 1).Where(i => !ReferenceEquals(i, dispatch)));
        foreach (var moved in post.Instructions)
            homeBlock[moved] = post;
        dispatchBlock.Instructions.RemoveRange(dispatchIndex, dispatchBlock.Instructions.Count - dispatchIndex);
        homeBlock.Remove(dispatch);

        post.Successors.AddRange(dispatchBlock.Successors);
        foreach (var successor in post.Successors)
            for (var i = 0; i < successor.Predecessors.Count; i++)
                if (ReferenceEquals(successor.Predecessors[i], dispatchBlock))
                    successor.Predecessors[i] = post;
        dispatchBlock.Successors.Clear();

        var insertAt = cfg.Blocks.IndexOf(dispatchBlock) + 1;
        var newBlocks = new List<Block>();
        var callsToRewrite = new List<(Instruction Call, Block Block, MethodAnalysisContext Target)>();
        var results = new List<LocalVariable>();
        var originalResult = targets.Values.All(t => t.IsVoid) ? null
            : dispatch.Operands.Count > 1 ? dispatch.Operands[1] as LocalVariable : null;
        var boolean = method.AppContext.SystemTypes.SystemBooleanType;

        var current = dispatchBlock;
        var ordered = targets.Keys.ToList();
        for (var i = 0; i < ordered.Count; i++)
        {
            var slot = ordered[i];
            var callBlock = new Block { ID = nextId++ };
            newBlocks.Add(callBlock);

            var operands = new List<IOperand>(dispatch.Operands);
            LocalVariable? result = null;
            if (originalResult != null)
            {
                result = new LocalVariable("interfaceResult", originalResult.Register, originalResult.Type);
                operands[1] = result;
                results.Add(result);
            }

            var call = new Instruction(-1, OpCode.IndirectCall, operands)
                { Address = dispatch.Address, CallArgumentLayout = dispatch.CallArgumentLayout,
                    NativeStackPointerOffset = dispatch.NativeStackPointerOffset, NativeStackArguments = dispatch.NativeStackArguments };
            callBlock.Instructions.Add(call);
            homeBlock[call] = callBlock;
            if (result != null)
                definitions[result] = call;
            callsToRewrite.Add((call, callBlock, targets[slot]));

            callBlock.Instructions.Add(new Instruction(-1, OpCode.Jump, post));
            callBlock.Successors.Add(post);
            post.Predecessors.Add(callBlock);

            if (i < ordered.Count - 1)
            {
                // select this slot, else fall through to the next test (or the last slot's call)
                var test = new LocalVariable("dispatchKeyIs", new Register(null, "DTEST"), boolean);
                var compare = new Instruction(-1, OpCode.CheckEqual, test, selector, new Immediate(slot));
                var jump = new Instruction(-1, OpCode.ConditionalJump, callBlock, test);
                current.Instructions.Add(compare);
                current.Instructions.Add(jump);
                definitions[test] = compare;
                homeBlock[compare] = current;
                homeBlock[jump] = current;

                Block fallthrough;
                if (i < ordered.Count - 2)
                {
                    fallthrough = new Block { ID = nextId++ };
                    newBlocks.Add(fallthrough);
                }
                else
                    fallthrough = null!; // the last slot's call block, created next iteration

                current.Successors.Add(callBlock);
                callBlock.Predecessors.Add(current);
                if (fallthrough != null)
                {
                    current.Successors.Insert(0, fallthrough);
                    fallthrough.Predecessors.Add(current);
                    current.CalculateBlockType();
                    current = fallthrough;
                }
            }
            else
            {
                // last slot: reached by falling through the previous test
                current.Successors.Insert(0, callBlock);
                callBlock.Predecessors.Add(current);
                current.CalculateBlockType();
            }

            callBlock.CalculateBlockType();
        }

        if (originalResult != null && results.Count == post.Predecessors.Count)
        {
            // the call blocks were appended to the join's predecessors in slot order, as were their results
            var operands = new List<IOperand> { originalResult };
            operands.AddRange(results);
            var resultPhi = new Instruction(-1, OpCode.Phi, operands);
            post.Instructions.Insert(0, resultPhi);
            definitions[originalResult] = resultPhi;
            homeBlock[resultPhi] = post;
        }

        post.CalculateBlockType();
        newBlocks.Add(post);
        cfg.Blocks.InsertRange(insertAt, newBlocks);

        // Aggregate argument recovery needs the complete CFG to locate the call and its reaching lane values.
        foreach (var (call, block, target) in callsToRewrite)
        {
            prepareCall?.Invoke(call, target);
            InterfaceDispatchRecovery.RewriteDispatch(method, call, block, matchFor(target), definitions);
        }


        var stale = cfg.Blocks.FirstOrDefault(b => b.Instructions.Contains(dispatch));
        Logging.Logger.VerboseNewline($"multi-slot dispatch in {method.FullName}: split block {dispatchBlock.ID} at {dispatchIndex}, original still in {(stale?.ID.ToString() ?? "none")}, post {post.ID} preds [{string.Join(",", post.Predecessors.Select(p => p.ID))}]", "IfaceDispatch");

        return true;
    }
}
