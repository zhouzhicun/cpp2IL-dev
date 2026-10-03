using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// IL2CPP inlines <c>obj is SomeClass</c> for non-sealed classes as a walk of the class hierarchy table:
/// <code>
/// k = obj->klass
/// if (k->typeHierarchyDepth >= T->typeHierarchyDepth)        // block 1
///     if (k->typeHierarchy[T->typeHierarchyDepth - 1] == T)   // block 2
///         ... is an instance ...
/// </code>
/// The two checks are folded back into a single <see cref="OpCode.IsInst"/> on the object, with the first block
/// falling straight into the second and the second deciding.
/// </summary>
public static class TypeHierarchyCheckRecovery
{
    private const long TypeHierarchyOffset = 0xC8;

    public static void Run(MethodAnalysisContext method)
    {
        if (method.AppContext.Binary.PointerSizeBytes != 8)
            return;

        var cfg = method.ControlFlowGraph!;
        var definitions = new Dictionary<LocalVariable, Instruction>();
        foreach (var instruction in cfg.Instructions)
            if (instruction.Destination is LocalVariable destination)
                definitions[destination] = instruction;

        var changed = false;

        foreach (var entryBlock in cfg.Blocks.ToList())
        {
            if (entryBlock.BlockType != BlockType.TwoWay || entryBlock.Instructions.Count == 0
                || entryBlock.Instructions[^1] is not { OpCode: OpCode.ConditionalJump, Operands: [Block entryTaken, LocalVariable entryCondition] } entryTerminator)
                { Logging.Logger.VerboseNewline($"hierarchy check in {method.Name}: bail 1 at block {entryBlock.ID}", "TypeHier"); continue; }

            // block 2: hierarchy[depth-1] == T
            if (Chase(definitions, entryCondition) is not { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, var entryLoad, var targetOperand] } entryCheck
                || TargetType(definitions, targetOperand) is not { } target || target.IsValueType || target.IsInterface)
                { Logging.Logger.VerboseNewline($"hierarchy check in {method.Name}: bail 2 at block {entryBlock.ID}: cond={entryCondition} := {Chase(definitions, entryCondition)}", "TypeHier"); continue; }

            if (!HierarchyAccess(method.AppContext, definitions, entryLoad, out var klass, out var targetKlass, out var depthOffset))
                continue;

            if (targetKlass.Type is not RuntimeClassTypeAnalysisContext { RepresentedType: { } representedTarget } || representedTarget.FullName != target.FullName)
                { Logging.Logger.VerboseNewline($"hierarchy check in {method.Name}: bail 7 at block {entryBlock.ID}", "TypeHier"); continue; }

            // the object whose class was loaded (in a cascade of checks the klass reaches later checks through a phi
            // of the loads off the object and off its earlier cast results, all the same reference)
            if (SubjectOf(definitions, klass, []) is not { } subject)
                { Logging.Logger.VerboseNewline($"hierarchy check in {method.Name}: bail 8 at block {entryBlock.ID}: klass {klass} := {Chase(definitions, klass)}", "TypeHier"); continue; }

            // block 1: the depth comparison that guards block 2
            var depthBlock = entryBlock.Predecessors.FirstOrDefault(p => p.BlockType == BlockType.TwoWay && p.Instructions.Count > 0
                && p.Instructions[^1] is { OpCode: OpCode.ConditionalJump, Operands: [Block, LocalVariable depthCondition] }
                && IsDepthComparison(ChaseCondition(definitions, depthCondition), definitions, klass, targetKlass, depthOffset));
            if (depthBlock == null) continue;

            // One native comparison can feed both flags and a separately materialized
            // branch/select predicate. Preserve every SSA result, not just the one
            // consumed by the block terminator. Capture before their first use.
            var comparisons = entryBlock.Instructions.Where(i => i is
                { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, var left, var right] }
                && (Equals(left, entryLoad) && Equals(right, targetOperand)
                    || Equals(left, targetOperand) && Equals(right, entryLoad))).ToArray();
            if (comparisons.Length == 0) continue;
            var instance = new LocalVariable("isInstance", new Register(null, "ISINST"), Inference.TypeTestResultInferrer.ResultType(target));
            var isInstance = new Instruction(-1, OpCode.IsInst, instance, target, subject) { Address = entryCheck.Address };
            var checkIndex = entryBlock.Instructions.IndexOf(comparisons[0]);
            entryBlock.Instructions.Insert(checkIndex, isInstance);
            definitions[instance] = isInstance;
            foreach (var comparison in comparisons)
            {
                // entry == T corresponds to isinst != null; the inverse stays inverse.
                comparison.OpCode = comparison.OpCode == OpCode.CheckEqual ? OpCode.CheckNotEqual : OpCode.CheckEqual;
                comparison.SetOperands(comparison.Operands[0], instance, new Immediate(0));
            }

            // and the depth guard just flows into it
            if (depthBlock != null)
            {
                var depthTerminator = depthBlock.Instructions[^1];
                var other = depthBlock.Successors.FirstOrDefault(s => !ReferenceEquals(s, entryBlock));
                if (other != null && !ReferenceEquals(other, entryBlock))
                {
                    depthBlock.Successors.Remove(other);
                    other.Predecessors.Remove(depthBlock);
                }

                depthTerminator.OpCode = OpCode.Jump;
                depthTerminator.SetOperands(entryBlock);
                depthBlock.CalculateBlockType();
            }

            changed = true;
        }

        // the exact check the compiler emits for a sealed target: obj->klass == T's klass. Rendered as isinst too (no
        // subclass can exist), which lets the guarded block use the object as a T
        foreach (var block in cfg.Blocks)
        {
            if (block.BlockType != BlockType.TwoWay || block.Instructions.Count == 0
                || block.Instructions[^1] is not { OpCode: OpCode.ConditionalJump, Operands: [Block, LocalVariable exactCondition] } exactTerminator
                || Chase(definitions, exactCondition) is not { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, var exactLeft, var exactRight] } exactCheck)
                continue;

            var (klassLoad, typeOperand) = AsMemory(definitions, exactLeft) is { Index: null, Scale: 0, Addend: 0 } ? (AsMemory(definitions, exactLeft), exactRight) : (AsMemory(definitions, exactRight), exactLeft);
            if (klassLoad is not { Index: null, Scale: 0, Addend: 0, Base: LocalVariable exactSubject } || exactSubject.Type is RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext)
                continue;
            // a value type is exact by nature: obj->klass == typeof(bool) is "obj is bool", and it is what guards the unbox
            if (TargetType(definitions, typeOperand) is not { IsInterface: false } exactTarget || exactTarget is GenericParameterTypeAnalysisContext)
                continue;
            if (!ReferenceEquals(exactCheck.Operands[0], exactCondition))
                continue; // the condition is derived (negated/combined): keep to the plain shape

            var exactInstance = new LocalVariable("isInstance", new Register(null, "ISINST"), Inference.TypeTestResultInferrer.ResultType(exactTarget));
            var exactIsInst = new Instruction(-1, OpCode.IsInst, exactInstance, exactTarget, exactSubject);
            var at = block.Instructions.IndexOf(exactCheck);
            if (at < 0)
                continue;
            block.Instructions.Insert(at, exactIsInst);
            exactCheck.SetOperands(exactCondition, exactInstance, new Immediate(0));
            exactCheck.OpCode = exactCheck.OpCode == OpCode.CheckEqual ? OpCode.CheckNotEqual : OpCode.CheckEqual;
            definitions[exactInstance] = exactIsInst;
            Logging.Logger.VerboseNewline($"exact type check in {method.Name}: {exactSubject} is {exactTarget.FullName}", "TypeHier");
            changed = true;
        }

        if (changed)
        {
            cfg.RemoveUnreachableBlocks();
            DeadCodeEliminator.Run(cfg);
        }
    }

    private static LocalVariable? SubjectOf(Dictionary<LocalVariable, Instruction> definitions, LocalVariable klass, HashSet<LocalVariable> visited)
    {
        switch (Chase(definitions, klass))
        {
            case { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Index: null, Scale: 0, Addend: 0, Base: LocalVariable subject }] }:
                return subject;
            case { OpCode: OpCode.Phi } phi:
            {
                if (!visited.Add(klass))
                    return null; // a loop-carried klass
                LocalVariable? found = null;
                foreach (var input in phi.Operands.Skip(1))
                {
                    if (input is not LocalVariable inputLocal || SubjectOf(definitions, inputLocal, visited) is not { } candidate)
                        return null;
                    // prefer the original object over an earlier cast's result local
                    if (found == null || found.Register.Name.StartsWith("ISINST", System.StringComparison.Ordinal))
                        found = candidate;
                }
                return found;
            }
            default:
                return null;
        }
    }

    // Two equivalent compiler encodings: hierarchy + (depth << 3) - 8, or hierarchy[(depth - 1) * 8].
    // The offset alone is not evidence: require the same runtime-class depth in the guard and table index.
    private static bool HierarchyAccess(ApplicationAnalysisContext app, Dictionary<LocalVariable, Instruction> definitions, IOperand operand,
        out LocalVariable klass, out LocalVariable targetKlass, out long depthOffset)
    {
        klass = targetKlass = null!; depthOffset = 0;
        IOperand hierarchy, depth;
        var memory = AsMemory(definitions, operand);
        if (memory is { Index: null, Scale: 0, Addend: -8, Base: LocalVariable address }
            && Chase(definitions, address) is { OpCode: OpCode.Add, Operands: [_, var table, LocalVariable shifted] }
            && Chase(definitions, shifted) is { OpCode: OpCode.ShiftLeft, Operands: [_, var selectedDepth, Immediate { Value: 3 }] })
        { hierarchy = table; depth = selectedDepth; }
        else if (memory is { Base: { } tableBase, Index: LocalVariable index, Scale: 8, Addend: 0 }
            && Chase(definitions, index) is { OpCode: OpCode.Subtract, IntegerArithmeticWidth: 0 or 64,
                Operands: [_, var selectedDepth2, Immediate { Value: 1 }] })
        { hierarchy = tableBase; depth = selectedDepth2; }
        else return false;
        if (AsMemory(definitions, hierarchy) is not { Index: null, Scale: 0, Addend: var tableOffset, Base: LocalVariable owner }
            || AsMemory(definitions, depth) is not { Index: null, Scale: 0, Addend: var depthBytes, Base: LocalVariable target } depthMemory
            || !(RuntimeLayoutContract.Get(app) is { } layout
                ? tableOffset == layout.Offsets["Il2CppClass.typeHierarchy"] && depthBytes == layout.Offsets["Il2CppClass.typeHierarchyDepth"]
                : RuntimeClassLayout.For(app).Allows(tableOffset, depthBytes)))
            return false;
        klass = owner; targetKlass = target; depthOffset = depthMemory.Addend; return true;
    }

    private static bool IsDepthComparison(Instruction? comparison, Dictionary<LocalVariable, Instruction> definitions, LocalVariable klass, LocalVariable targetKlass, long depthOffset)
    {
        while (comparison is { OpCode: OpCode.Not, Operands: [_, LocalVariable inner] })
            comparison = Chase(definitions, inner);

        if (comparison is not { OpCode: >= OpCode.CheckEqual and <= OpCode.CheckLessOrEqual, Operands: [_, var left, var right] })
            return false;

        return IsDepthLoad(definitions, left, klass, depthOffset) && IsDepthLoad(definitions, right, targetKlass, depthOffset) || IsDepthLoad(definitions, left, targetKlass, depthOffset) && IsDepthLoad(definitions, right, klass, depthOffset);
    }

    private static bool IsDepthLoad(Dictionary<LocalVariable, Instruction> definitions, IOperand operand, LocalVariable owner, long depthOffset) =>
        IsDepthLoad(definitions, operand, owner, depthOffset, []);

    // [owner + depth], where the owner may be the klass phi of a check cascade (the load off any of its inputs, or a
    // phi of such loads, is the same object's depth)
    private static bool IsDepthLoad(Dictionary<LocalVariable, Instruction> definitions, IOperand operand, LocalVariable owner, long depthOffset, HashSet<LocalVariable> visited)
    {
        if (AsMemory(definitions, operand) is { Index: null, Scale: 0, Addend: var actualDepthOffset, Base: LocalVariable loadOwner } && actualDepthOffset == depthOffset)
            return ReferenceEquals(loadOwner, owner) || IsInputOf(definitions, owner, loadOwner, []);

        if (operand is LocalVariable local && visited.Add(local) && Chase(definitions, local) is { OpCode: OpCode.Phi } phi)
            return phi.Operands.Skip(1).All(input => IsDepthLoad(definitions, input, owner, depthOffset, visited));

        return false;
    }

    private static bool IsInputOf(Dictionary<LocalVariable, Instruction> definitions, LocalVariable phiLocal, LocalVariable candidate, HashSet<LocalVariable> visited)
    {
        if (!visited.Add(phiLocal) || Chase(definitions, phiLocal) is not { OpCode: OpCode.Phi } phi)
            return false;
        foreach (var input in phi.Operands.Skip(1))
        {
            if (input is not LocalVariable inputLocal)
                continue;
            if (ReferenceEquals(inputLocal, candidate) || IsInputOf(definitions, inputLocal, candidate, visited))
                return true;
        }
        return false;
    }

    // The class a comparison tests against: the usage itself, or the local that holds the loaded Il2CppClass*
    internal static TypeAnalysisContext? TargetType(Dictionary<LocalVariable, Instruction> definitions, IOperand operand) =>
        operand switch
        {
            RuntimeClassTypeAnalysisContext runtimeClass => runtimeClass.RepresentedType,
            TypeAnalysisContext type => type,
            LocalVariable { Type: RuntimeClassTypeAnalysisContext { RepresentedType: { } represented } } => represented,
            LocalVariable local when Chase(definitions, local) is { OpCode: OpCode.Move, Operands: [_, TypeAnalysisContext loaded] } => loaded is RuntimeClassTypeAnalysisContext rc ? rc.RepresentedType : loaded,
            _ => null
        };

    // A memory operand, directly or through the local a load defined
    internal static MemoryOperand? AsMemory(Dictionary<LocalVariable, Instruction> definitions, IOperand operand) =>
        operand switch
        {
            MemoryOperand memory => memory,
            LocalVariable local when Chase(definitions, local) is { OpCode: OpCode.Move, Operands: [_, MemoryOperand loaded] } => loaded,
            _ => null
        };

    // a condition through the copies and negations the flag recovery leaves on it (the sense does not matter here)
    private static Instruction? ChaseCondition(Dictionary<LocalVariable, Instruction> definitions, LocalVariable local)
    {
        var visited = new HashSet<LocalVariable>();
        while (visited.Add(local) && definitions.TryGetValue(local, out var definition))
        {
            if (definition is { OpCode: OpCode.Move or OpCode.Not, Operands: [_, LocalVariable source] })
            {
                local = source;
                continue;
            }

            return definition;
        }

        return null;
    }

    internal static Instruction? Chase(Dictionary<LocalVariable, Instruction> definitions, LocalVariable local)
    {
        var visited = new HashSet<LocalVariable>();
        while (visited.Add(local) && definitions.TryGetValue(local, out var definition))
        {
            if (definition is { OpCode: OpCode.Move, Operands: [_, LocalVariable source] })
            {
                local = source;
                continue;
            }

            return definition;
        }

        return null;
    }
}
