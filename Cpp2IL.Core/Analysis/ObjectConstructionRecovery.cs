using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>Prove one allocation/initialization pair before emission, retaining the allocation's original position.</summary>
internal static class ObjectConstructionRecovery
{
    internal static bool Run(MethodAnalysisContext method) => Run(method, null);

    internal static bool Run(MethodAnalysisContext method,
        System.Func<MethodAnalysisContext, ConstructorInitializationSummary?>? summaries)
    {
        var cfg = method.ControlFlowGraph!;
        var changed = SplitMergedConstructors(method);
        var typeDefinitions = cfg.Instructions.Where(i => i.Destination is LocalVariable)
            .GroupBy(i => (LocalVariable)i.Destination!).ToDictionary(g => g.Key, g => g.ToArray());
        var mutable = MutableValueStorage.Collect(cfg);
        foreach (var allocation in cfg.Instructions.Where(i => i.OpCode == OpCode.Newobj).ToArray())
        {
            if (allocation.Operands is not [LocalVariable receiver, var classValue]
                || ExactAllocationType(classValue, typeDefinitions, mutable) is not { } type
                || !UsableAllocationType(type, method)) continue;
            // Aggregate reconstruction introduces an adjacent new-value/ctor pair on each incoming
            // edge. After SSA removal those independent pairs may write the same joined local. Prove
            // adjacency inside one basic block instead of requiring a globally unique definition.
            if (type.IsValueType && cfg.FindBlockByInstruction(allocation) is { } valueBlock)
            {
                var next = valueBlock.Instructions.Skip(valueBlock.Instructions.IndexOf(allocation) + 1)
                    .FirstOrDefault(i => i.OpCode != OpCode.Nop);
                if (next is { OpCode: OpCode.CallVoid, Operands: [MethodAnalysisContext { Name: ".ctor", IsStatic: false, IsVoid: true } valueCtor, LocalVariable valueReceiver, ..] }
                    && ReferenceEquals(valueReceiver, receiver) && ConstructorInitializationSummary.SameType(valueCtor.DeclaringType, type)
                    && next.Operands.Count >= 2 + valueCtor.Parameters.Count && next.Operands.Count <= 3 + valueCtor.Parameters.Count)
                {
                    var args = next.Operands.Skip(2).Take(valueCtor.Parameters.Count).ToArray();
                    // Field/address arguments that read the value being initialized are not independent inputs.
                    var argumentReads = new Instruction(-1, OpCode.CallVoid, new List<IOperand> { valueCtor }.Concat(args).ToList());
                    if (!Patterns.MatchContext.ReadLocals(argumentReads).Any(l => ReferenceEquals(l, receiver)))
                    {
                        allocation.OpCode = OpCode.ConstructObject;
                        allocation.SetOperands(new List<IOperand> { receiver, valueCtor }.Concat(args).ToList());
                        next.OpCode = OpCode.Nop; next.SetOperands(); changed = true;
                        continue;
                    }
                }
            }
            var all = cfg.Blocks.SelectMany(b => b.Instructions).ToArray();
            var sites = cfg.Blocks.SelectMany(b => b.Instructions.Select(i => (i, b))).ToDictionary(x => x.i, x => x.b);
            var definitions = all.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
                .ToDictionary(g => g.Key, g => g.ToArray());
            Instruction? Root(IOperand operand)
            {
                var seen = new HashSet<LocalVariable>();
                while (operand is LocalVariable local && seen.Add(local) && definitions.TryGetValue(local, out var ds) && ds.Length == 1)
                {
                    var d = ds[0];
                    if (d is { OpCode: OpCode.Move, MemoryAccessSize: 0, NativeMemoryAccess: null,
                        IntegerMoveWidth: 0 or 64, Operands: [_, LocalVariable source] }) { operand = source; continue; }
                    return d;
                }
                return null;
            }
            if (!ReferenceEquals(Root(receiver), allocation)) continue;
            var calls = all.Where(i => i.OpCode == OpCode.CallVoid && i.Operands.Count > 1
                && i.Operands[0] is MethodAnalysisContext { Name: ".ctor" } && ReferenceEquals(Root(i.Operands[1]), allocation)).ToArray();
            if (calls.Length != 1 || calls[0].Operands[0] is not MethodAnalysisContext { IsStatic: false, IsVoid: true } constructor) continue;
            if (constructor.DeclaringType == null || !UsableAllocationType(constructor.DeclaringType, method)) continue;
            var call = calls[0];
            if (call.Operands.Count < 2 + constructor.Parameters.Count || call.Operands.Count > 3 + constructor.Parameters.Count) continue;
            if (type.IsDelegate && call.Operands.Count >= 4 && call.Operands[3] is RuntimeMethodInfoAnalysisContext { RequiresVirtualDispatch: true } virtualPointer
                && !(ReferenceEquals(virtualPointer.VirtualDispatchReceiver, call.Operands[2])
                    || virtualPointer.VirtualDispatchReceiver != null && Root(virtualPointer.VirtualDispatchReceiver) is { } pointerRoot
                        && ReferenceEquals(pointerRoot, Root(call.Operands[2])))) continue;
            InlinedConstructorRecovery.Match? inlined = null;
            if (!ConstructorInitializationSummary.SameType(constructor.DeclaringType, type))
            {
                inlined = InlinedConstructorRecovery.Find(method, type, call, summaries);
                if (inlined == null) continue;
                if (inlined.Calls.Length != 0)
                {
                    // Fusing observable calls at newobj must not move an exception
                    // from one native protected region to another.
                    if (method.NativeUnwindIssue != null) continue;
                    if (method.NativeUnwindInfo is { } frame)
                    {
                        if (frame.ExceptionDataIssue != null || frame.ActionDataIssue != null
                            || allocation.Address < frame.Start || allocation.Address >= frame.End) continue;
                        var sitesAtAllocation = frame.CallSites.Where(s => allocation.Address >= s.Start && allocation.Address < s.End).ToArray();
                        if (sitesAtAllocation.Length > 1 || inlined.Calls.Append(call).Any(c =>
                            c.Address < frame.Start || c.Address >= frame.End
                            || !frame.CallSites.Where(s => c.Address >= s.Start && c.Address < s.End)
                                .Select(s => (s.LandingPad, s.Action)).SequenceEqual(sitesAtAllocation.Select(s => (s.LandingPad, s.Action))))) continue;
                    }
                }
                constructor = inlined.Constructor;
            }
            var dominance = new DominatorInfo(cfg);
            var start = sites[allocation]; var block = start;
            var region = new List<Instruction>(); var seenBlocks = new HashSet<Block>();
            var nonnull = new Dictionary<LocalVariable, bool>();
            var cursor = block.Instructions.IndexOf(allocation) + 1;
            var valid = false;
            while (seenBlocks.Add(block) && seenBlocks.Count <= 32)
            {
                if (block != start && !dominance.Dominates(start, block)) break;
                Block? next = null;
                for (; cursor < block.Instructions.Count; cursor++)
                {
                    var current = block.Instructions[cursor];
                    if (ReferenceEquals(current, call)) { valid = true; break; }
                    if (current.OpCode == OpCode.Nop) continue;
                    // The constructor summary proves these exact pre-base writes,
                    // including their order and values. They are replayed by newobj.
                    if (inlined?.Stores.Contains(current) == true) continue;
                    if (current.OpCode == OpCode.Jump) { next = Target(current.Operands[0]); break; }
                    if (current.OpCode == OpCode.ConditionalJump)
                    {
                        if (current.Operands[1] is not LocalVariable condition || !nonnull.TryGetValue(condition, out var taken)) break;
                        var yes = Target(current.Operands[0]);
                        var alternatives = block.Successors.Where(b => b != yes && b != cfg.ExitBlock).Distinct().ToArray();
                        if (yes == null || alternatives.Length != 1) break;
                        var no = alternatives[0];
                        if (!ThrowsOnly(taken ? no : yes, [])) break;
                        next = taken ? yes : no; break;
                    }
                    if (!Pure(current) || current.Destination is not LocalVariable destination) break;
                    if (current is { OpCode: OpCode.Move, Operands: [_, LocalVariable aliasSource] }
                        && ReferenceEquals(Root(destination), allocation) && ReferenceEquals(Root(aliasSource), allocation))
                    { region.Add(current); continue; }
                    if (ReferenceEquals(Root(destination), allocation)) break;
                    // Reading the uninitialized receiver is allowed only to prove its allocation null guard.
                    var objectRead = current.SourcesAndConstants.Any(s => ReferenceEquals(Root(s), allocation));
                    if (objectRead)
                    {
                        if (current.OpCode is not (OpCode.CheckEqual or OpCode.CheckNotEqual)
                            || !(ReferenceEquals(Root(current.Operands[1]), allocation) && current.Operands[2] is Immediate { Value: 0 }
                                || ReferenceEquals(Root(current.Operands[2]), allocation) && current.Operands[1] is Immediate { Value: 0 })) break;
                        nonnull[destination] = current.OpCode == OpCode.CheckNotEqual;
                    }
                    else if (current.OpCode is OpCode.Move or OpCode.Not && current.Operands[1] is LocalVariable from && nonnull.TryGetValue(from, out var fact))
                        nonnull[destination] = current.OpCode == OpCode.Not ? !fact : fact;
                    else nonnull.Remove(destination);
                    region.Add(current);
                }
                if (valid) break;
                if (next == null && cursor == block.Instructions.Count && block.Successors.Count == 1) next = block.Successors[0];
                if (next == null || next == cfg.ExitBlock) break;
                block = next; cursor = 0;
            }
            if (!valid)
            {
                // Native allocation can precede evaluation of managed constructor arguments. If the
                // receiver remains private along an acyclic region whose paths all reach the call, emit construction there,
                // after those values exist. Never let the emitter read a later definition early.
                if (inlined == null && (TryConstructAtCall() || TryConstructGuardedVirtualDelegate())) changed = true;
                continue;
            }
            // Only clone nonthrowing scalar computations. Values already present at allocation keep their identity;
            // later assignments in the region are resolved at each original use, even after SSA was removed.
            var clones = new List<Instruction>();
            var computed = new Dictionary<Instruction, LocalVariable>();
            IOperand? Capture(IOperand value, int before, int depth)
            {
                if (depth > 64) return null;
                if (value is Immediate or FloatLiteral or DoubleLiteral or StringLiteral or MethodAnalysisContext) return value;
                // A resolved metadata method pointer is an immutable ldftn operand, just like
                // MethodAnalysisContext above. It needs no later local definition. A vtable
                // pointer is different: retain target evaluation/null checks at the call site.
                if (value is RuntimeMethodInfoAnalysisContext { RequiresVirtualDispatch: false }) return value;
                if (value is not LocalVariable local || local.Type == null || local.Type is ByRefTypeAnalysisContext or PointerTypeAnalysisContext
                    || local.Type.FullName is "System.IntPtr" or "System.UIntPtr" || ReferenceEquals(Root(local), allocation)) return null;
                for (var index = before - 1; index >= 0; index--)
                {
                    var definition = region[index];
                    if (!ReferenceEquals(definition.Destination, local)) continue;
                    if (nonnull.ContainsKey(local)) return null;
                    if (computed.TryGetValue(definition, out var ready)) return ready;
                    var inputs = new List<IOperand>();
                    foreach (var source in definition.Operands.Skip(1))
                    {
                        if (source is TypeAnalysisContext target && definition.OpCode is OpCode.Convert or OpCode.IntegerToFloat)
                        { inputs.Add(target); continue; }
                        if (Capture(source, index, depth + 1) is not { } captured) return null;
                        inputs.Add(captured);
                    }
                    var copy = new LocalVariable("constructorArgument", new Register(null, $"CONSTRUCTOR_ARG_{method.Locals.Count + computed.Count}"), local.Type);
                    computed[definition] = copy;
                    clones.Add(new Instruction(-1, definition.OpCode, new List<IOperand> { copy }.Concat(inputs).ToList())
                    {
                        Address = definition.Address, IntegerArithmeticWidth = definition.IntegerArithmeticWidth,
                        IntegerComparisonWidth = definition.IntegerComparisonWidth, IntegerShiftWidth = definition.IntegerShiftWidth,
                        IntegerMoveWidth = definition.IntegerMoveWidth
                    });
                    return copy;
                }
                return local;
            }
            var inputs = inlined?.Arguments ?? call.Operands.Skip(2).Take(constructor.Parameters.Count).ToArray();
            var arguments = inputs.Select(a => Capture(a, region.Count, 0)).ToArray();
            if (arguments.Any(a => a == null))
            {
                if (inlined == null && (TryConstructAtCall() || TryConstructGuardedVirtualDelegate())) changed = true;
                continue;
            }
            var first = clones.FirstOrDefault();
            if (first != null)
            {
                start.Instructions.InsertRange(start.Instructions.IndexOf(allocation), clones);
                foreach (var i in all.Where(i => i.OpCode is OpCode.Jump or OpCode.ConditionalJump))
                    if (ReferenceEquals(i.Operands[0], allocation)) i.SetOperand(0, first);
                method.Locals.AddRange(computed.Values);
            }
            allocation.OpCode = OpCode.ConstructObject;
            allocation.SetOperands(new List<IOperand> { receiver, constructor }.Concat(arguments.Select(a => a!)).ToList());
            call.OpCode = OpCode.Nop; call.SetOperands(); changed = true;
            if (inlined != null)
                foreach (var effect in inlined.Stores.Concat(inlined.Calls)) { effect.OpCode = OpCode.Nop; effect.SetOperands(); }

            bool TryConstructAtCall()
            {
                var path = new List<Instruction>();
                var origin = sites[allocation];
                var visiting = new HashSet<Block>(); var complete = new HashSet<Block>();
                bool ReachesCall(Block home, int offset)
                {
                    if (complete.Contains(home)) return true;
                    if (!dominance.Dominates(origin, home) || !visiting.Add(home) || visiting.Count + complete.Count > 32) return false;
                    for (; offset < home.Instructions.Count; offset++)
                    {
                        var i = home.Instructions[offset];
                        if (ReferenceEquals(i, call)) { visiting.Remove(home); complete.Add(home); return true; }
                        if (i.OpCode is OpCode.Jump or OpCode.ConditionalJump
                            && (Target(i.Operands[0]) is not { } target || !home.Successors.Contains(target)
                                || home.Successors.Count != (i.OpCode == OpCode.Jump ? 1 : 2))) return false;
                        path.Add(i);
                    }
                    if (home.Successors.Count == 0 || home.Successors.Any(next => next == cfg.ExitBlock || !ReachesCall(next, 0))) return false;
                    visiting.Remove(home); complete.Add(home); return true;
                }
                // Acyclic argument-selection diamonds are allowed only when every path reaches
                // this constructor. No allocation may disappear on an early return/throw path.
                if (!ReachesCall(origin, origin.Instructions.IndexOf(allocation) + 1)) return false;
                foreach (var i in path)
                {
                    if (i.OpCode == OpCode.Nop) continue;
                    if (i.OpCode is OpCode.Return or OpCode.Throw
                        || i.Destination is not null && ReferenceEquals(Root(i.Destination), allocation)
                        || Cpp2IL.Core.Analysis.Patterns.MatchContext.ReadLocals(i).Any(l => ReferenceEquals(Root(l), allocation))) return false;
                }
                // The source receiver must not occur as one of its own constructor arguments.
                var args = call.Operands.Skip(2).Take(constructor.Parameters.Count).ToArray();
                if (args.Any(a => ReferenceEquals(Root(a), allocation))) return false;
                call.OpCode = OpCode.ConstructObject;
                call.SetOperands(new List<IOperand> { receiver, constructor }.Concat(args).ToList());
                allocation.OpCode = OpCode.Nop; allocation.SetOperands();
                return true;
            }

            bool TryConstructGuardedVirtualDelegate()
            {
                // IL2CPP allocates a delegate before evaluating ldvirtftn's target null check.
                // CIL newobj combines allocation and initialization: retain that check and its
                // exception path, and bind the delegate only at the original constructor call.
                // This is not permission to move arbitrary constructors across early exits.
                if (!type.IsDelegate || constructor.Parameters.Count != 2
                    || constructor.Parameters[0].ParameterType.FullName != "System.Object"
                    || constructor.Parameters[1].ParameterType.FullName != "System.IntPtr"
                    || call.Operands.Count < 4 || call.Operands[2] is not LocalVariable targetObject
                    || call.Operands[3] is not RuntimeMethodInfoAnalysisContext
                        { RequiresVirtualDispatch: true, RepresentedMethod: { IsStatic: false, IsVirtual: true } }) return false;
                var targetRoot = Root(targetObject);
                bool SameTarget(IOperand value) => ReferenceEquals(value, targetObject)
                    || targetRoot != null && ReferenceEquals(Root(value), targetRoot);
                var origin = sites[allocation]; var currentBlock = origin;
                var offset = origin.Instructions.IndexOf(allocation) + 1;
                var visited = new HashSet<Block>();
                // A prior target check can cover several delegate creations. Reuse it only
                // for an unchanged, unexposed parameter with a dominating non-null edge.
                var guarded = method.ParameterLocals.Contains(targetObject) && !definitions.ContainsKey(targetObject)
                    && !mutable.Contains(targetObject) && cfg.Blocks.Any(b =>
                        CastScopeTypePropagation.NonNullSuccessor(b, -1, targetObject) is { } nonNull
                        && nonNull.Predecessors.Count == 1 && dominance.Dominates(b, origin)
                        && dominance.Dominates(nonNull, origin));
                var tests = new Dictionary<LocalVariable, (bool NullWhenTaken, bool Allocation)>();
                var allocationTests = new List<(Instruction Instruction, bool NonNullResult)>();
                while (visited.Add(currentBlock) && visited.Count <= 32)
                {
                    if (!dominance.Dominates(origin, currentBlock)) return false;
                    Block? next = null;
                    for (; offset < currentBlock.Instructions.Count; offset++)
                    {
                        var i = currentBlock.Instructions[offset];
                        if (ReferenceEquals(i, call))
                        {
                            if (!guarded) return false;
                            call.OpCode = OpCode.ConstructObject;
                            call.SetOperands(receiver, constructor, targetObject, call.Operands[3]);
                            // Managed newobj either returns a non-null object or throws. Its
                            // native allocation-null guards cannot read a retired allocation.
                            // Keep their instructions and addresses, recording the proven result.
                            foreach (var (test, nonNullResult) in allocationTests)
                            {
                                var result = test.Operands[0];
                                test.OpCode = OpCode.Move; test.SetOperands(result, new Immediate(nonNullResult ? 1 : 0));
                            }
                            allocation.OpCode = OpCode.Nop; allocation.SetOperands();
                            return true;
                        }
                        if (i.OpCode == OpCode.Nop) continue;
                        if (i.OpCode == OpCode.Jump)
                        {
                            next = Target(i.Operands[0]);
                            if (next == null || currentBlock.Successors.Count != 1 || currentBlock.Successors[0] != next) return false;
                            break;
                        }
                        if (i.OpCode == OpCode.ConditionalJump)
                        {
                            if (i.Operands[1] is not LocalVariable test || !tests.TryGetValue(test, out var fact)
                                || currentBlock.Successors.Count != 2 || Target(i.Operands[0]) is not { } yes
                                || !currentBlock.Successors.Contains(yes)) return false;
                            var no = currentBlock.Successors.Single(b => b != yes);
                            if (!ThrowsOnly(fact.NullWhenTaken ? yes : no, [])) return false;
                            next = fact.NullWhenTaken ? no : yes;
                            guarded |= !fact.Allocation;
                            break;
                        }
                        if (!Pure(i) || i.Destination is not LocalVariable output
                            || ReferenceEquals(Root(output), allocation) || SameTarget(output)) return false;
                        (bool NullWhenTaken, bool Allocation)? copiedTest = null;
                        if (i.OpCode is OpCode.Move or OpCode.Not && i.Operands[1] is LocalVariable copiedSource
                            && tests.TryGetValue(copiedSource, out var sourceTest)) copiedTest = sourceTest;
                        tests.Remove(output);
                        var allocationRead = Patterns.MatchContext.ReadLocals(i).Any(l => ReferenceEquals(Root(l), allocation));
                        if (allocationRead)
                        {
                            if (i.OpCode is not (OpCode.CheckEqual or OpCode.CheckNotEqual) || i.Operands.Count != 3
                                || !(ReferenceEquals(Root(i.Operands[1]), allocation) && i.Operands[2] is Immediate { Value: 0 }
                                    || ReferenceEquals(Root(i.Operands[2]), allocation) && i.Operands[1] is Immediate { Value: 0 })) return false;
                            tests[output] = (i.OpCode == OpCode.CheckEqual, true);
                            allocationTests.Add((i, i.OpCode == OpCode.CheckNotEqual));
                        }
                        else if (i.OpCode is OpCode.CheckEqual or OpCode.CheckNotEqual && i.Operands.Count == 3
                            && (SameTarget(i.Operands[1]) && i.Operands[2] is Immediate { Value: 0 }
                                || SameTarget(i.Operands[2]) && i.Operands[1] is Immediate { Value: 0 }))
                            tests[output] = (i.OpCode == OpCode.CheckEqual, false);
                        else if (copiedTest is { } copied)
                            tests[output] = (i.OpCode == OpCode.Not ? !copied.NullWhenTaken : copied.NullWhenTaken, copied.Allocation);
                    }
                    if (next == null && offset == currentBlock.Instructions.Count && currentBlock.Successors.Count == 1)
                        next = currentBlock.Successors[0];
                    if (next == null || next == cfg.ExitBlock) return false;
                    currentBlock = next; offset = 0;
                }
                return false;
            }

            Block? Target(IOperand operand) => operand is Block b ? b
                : operand is Instruction i && sites.TryGetValue(i, out var home) && ReferenceEquals(home.Instructions.FirstOrDefault(), i) ? home : null;
            bool ThrowsOnly(Block failure, HashSet<Block> visited)
            {
                if (!visited.Add(failure) || visited.Count > 8) return false;
                foreach (var i in failure.Instructions)
                {
                    if (i.OpCode == OpCode.Nop) continue;
                    if (i.OpCode == OpCode.Throw) return true;
                    if (i.OpCode == OpCode.Jump && Target(i.Operands[0]) is { } target) return ThrowsOnly(target, visited);
                    return false;
                }
                return failure.Successors.Count == 1 && ThrowsOnly(failure.Successors[0], visited);
            }
        }
        return changed;
    }

    // Clang tail-merges constructors after branch-specific allocations. Distribute only
    // across a phi-only prefix and unconditional incoming edges: each invocation still
    // occurs on exactly the same execution path, with that edge's receiver and arguments.
    private static bool SplitMergedConstructors(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var changed = false;
        var definitions = cfg.Instructions.Where(i => i.Destination is LocalVariable)
            .GroupBy(i => (LocalVariable)i.Destination!).ToDictionary(g => g.Key, g => g.ToArray());
        var mutable = MutableValueStorage.Collect(cfg);
        bool Allocation(IOperand value, TypeAnalysisContext type, HashSet<LocalVariable> seen)
        {
            if (value is not LocalVariable local || mutable.Contains(local) || !seen.Add(local) || seen.Count > 64
                || !definitions.TryGetValue(local, out var ds) || ds.Length != 1) return false;
            var d = ds[0];
            if (d is { OpCode: OpCode.Newobj, Operands: [_, var klass] })
                return ExactAllocationType(klass, definitions, mutable) is { } actual
                    && ConstructorInitializationSummary.SameType(actual, type);
            if (d is { OpCode: OpCode.Move, MemoryAccessSize: 0, NativeMemoryAccess: null,
                IntegerMoveWidth: 0 or 64, FloatingMoveWidth: 0, IntegerToFloatBitMoveWidth: 0,
                Operands: [_, LocalVariable source] }) return Allocation(source, type, seen);
            return d.OpCode == OpCode.Phi && d.Operands.Count > 1
                && d.Operands.Skip(1).All(v => Allocation(v, type, new(seen)));
        }
        foreach (var block in cfg.Blocks.ToArray())
        {
            if (block.Predecessors.Count < 2 || block.Predecessors.Any(p => p == block
                || p.Successors.Count != 1 || p.Successors[0] != block)) continue;
            var call = block.Instructions.FirstOrDefault(i => i.OpCode is not (OpCode.Nop or OpCode.Phi));
            if (call is not { OpCode: OpCode.CallVoid, Operands: [MethodAnalysisContext
                { Name: ".ctor", IsStatic: false, IsVoid: true, DeclaringType: { IsValueType: false } type } ctor,
                LocalVariable receiver, ..] }
                || call.Operands.Count < 2 + ctor.Parameters.Count || call.Operands.Count > 3 + ctor.Parameters.Count
                || !definitions.TryGetValue(receiver, out var roots) || roots.Length != 1
                || roots[0].OpCode != OpCode.Phi || !block.Instructions.Contains(roots[0])
                || !Allocation(receiver, type, [])) continue;
            var phis = block.Instructions.TakeWhile(i => i != call).Where(i => i.OpCode == OpCode.Phi).ToArray();
            if (phis.Any(p => p.Operands.Count != block.Predecessors.Count + 1
                || p.Destination is not LocalVariable)) continue;
            var joined = phis.ToDictionary(p => (LocalVariable)p.Destination!);
            var copies = new List<(Block Block, Instruction Call)>();
            for (var edge = 0; edge < block.Predecessors.Count; edge++)
            {
                var inputs = call.Operands.Select(o => o is LocalVariable l && joined.TryGetValue(l, out var phi)
                    ? phi.Operands[edge + 1] : o).ToList();
                // A phi input must be available before the join; reject malformed/self-dependent phis.
                var copy = new Instruction(-1, OpCode.CallVoid, inputs)
                { Address = call.Address, CallArgumentLayout = call.CallArgumentLayout };
                if (Patterns.MatchContext.ReadLocals(copy).Any(joined.ContainsKey)) break;
                copies.Add((block.Predecessors[edge], copy));
            }
            if (copies.Count != block.Predecessors.Count) continue;
            foreach (var (predecessor, copy) in copies)
            {
                var end = predecessor.Instructions.Count;
                if (end > 0 && predecessor.Instructions[end - 1].OpCode == OpCode.Jump) end--;
                predecessor.Instructions.Insert(end, copy);
            }
            call.OpCode = OpCode.Nop; call.SetOperands(); changed = true;
        }
        return changed;
    }

    // A merged runtime-class handle is concrete only when every incoming value is
    // the same metadata type. Its inferred RuntimeClass<T> alone is not such proof:
    // a class loaded from an object can describe a derived runtime type.
    private static TypeAnalysisContext? ExactAllocationType(IOperand value,
        Dictionary<LocalVariable, Instruction[]> definitions, HashSet<LocalVariable> mutable)
    {
        TypeAnalysisContext? result = null;
        var seen = new HashSet<LocalVariable>();
        bool Visit(IOperand operand)
        {
            // A literal runtime-class descriptor is metadata evidence. The inferred type
            // of an arbitrary pointer local is not: its definitions still need proving below.
            if (operand is RuntimeClassTypeAnalysisContext literal) operand = literal.RepresentedType;
            if (operand is TypeAnalysisContext type && type is not RuntimeClassTypeAnalysisContext)
            {
                if (result != null && !ConstructorInitializationSummary.SameType(result, type)) return false;
                result = type; return true;
            }
            if (operand is not LocalVariable local || mutable.Contains(local) || seen.Count > 64
                || !definitions.TryGetValue(local, out var ds) || ds.Length != 1) return false;
            if (!seen.Add(local)) return true;
            var definition = ds[0];
            if (definition is { OpCode: OpCode.Move, MemoryAccessSize: 0, NativeMemoryAccess: null,
                IntegerMoveWidth: 0 or 64, FloatingMoveWidth: 0, IntegerToFloatBitMoveWidth: 0,
                NativeMemoryLane: null, NativeSimdOperation: null,
                Operands: [_, var source] }) return Visit(source);
            return definition.OpCode == OpCode.Phi && definition.Operands.Count > 1
                && definition.Operands.Skip(1).All(Visit);
        }
        return Visit(value) ? result : null;
    }

    private static bool UsableAllocationType(TypeAnalysisContext type, MethodAnalysisContext caller)
    {
        if (!type.HasAnyGenericParameters()) return true;
        // Named reference instantiations such as List<T> have a known constructor even
        // when T is supplied by the caller's generic context. No value-layout inference
        // or construction of a bare generic parameter is justified by this rule.
        if (type is not GenericInstanceTypeAnalysisContext { IsValueType: false } named) return false;
        bool InScope(TypeAnalysisContext argument, int depth)
        {
            if (depth > 32) return false;
            if (argument is GenericParameterTypeAnalysisContext parameter)
            {
                if (caller.GenericParameters.Contains(parameter)) return true;
                for (var owner = caller.DeclaringType; owner != null; owner = owner.DeclaringType)
                {
                    if (owner.GenericParameters.Contains(parameter)) return true;
                    if (owner is GenericInstanceTypeAnalysisContext instance && instance.GenericType.GenericParameters.Contains(parameter)) return true;
                }
                return false;
            }
            if (argument is GenericInstanceTypeAnalysisContext generic)
                return generic.GenericArguments.Count == generic.GenericType.GenericParameters.Count
                    && generic.GenericArguments.All(a => InScope(a, depth + 1));
            if (argument is WrappedTypeAnalysisContext wrapped) return InScope(wrapped.ElementType, depth + 1);
            return !argument.HasAnyGenericParameters();
        }
        return named.GenericArguments.Count == named.GenericType.GenericParameters.Count
            && named.GenericArguments.All(a => InScope(a, 0));
    }

    private static bool Pure(Instruction i)
    {
        if (i.Destination is not LocalVariable || i.NativeMemoryAccess != null || i.MemoryAccessSize != 0) return false;
        if (i.OpCode == OpCode.IntegerToFloat)
        {
            // SCVTF/UCVTF (including fixed-point scaling) are nonthrowing scalar
            // expressions. Keep their explicit source signedness, width and scale;
            // never substitute a generic Convert or accept a raw memory operand.
            return i.NativeMemoryLane == null && i.NativeSimdOperation == null && i.AggregateStoreSize == 0
                && i.AggregateFrameDefinitions is not { Count: > 0 } && i.IntegerAggregateLowLaneType == null
                && i.IntegerAggregateReturnCall == null && i.CallArgumentLayout == CallArgumentLayout.Unspecified
                && i.Operands is [_, TypeAnalysisContext target, LocalVariable or Immediate,
                    TypeAnalysisContext source, Immediate scale]
                && target.FullName is "System.Single" or "System.Double"
                && source.FullName is "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64"
                && scale.Value >= 0 && scale.Value <= (source.FullName is "System.Int64" or "System.UInt64" ? 64 : 32);
        }
        if (i.Operands.Skip(1).Any(o => o is not (LocalVariable or Immediate or FloatLiteral or DoubleLiteral or StringLiteral or TypeAnalysisContext))) return false;
        return i.OpCode is OpCode.Move or OpCode.Convert or OpCode.Not or OpCode.Negate
            or OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.And or OpCode.Or or OpCode.Xor
            or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned
            or >= OpCode.CheckEqual and <= OpCode.CheckLessOrEqual;
    }
}
