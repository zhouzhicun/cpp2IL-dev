using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Carries the type an <c>isinst</c> establishes into the code it guards. The compiler keeps using the original
/// register after <c>obj as T</c> / <c>obj is T</c> succeeded, so the object stays typed as what it was before the
/// test (usually <c>object</c>) and every field access and virtual call on it afterwards is unresolvable. In the
/// blocks the non-null branch dominates, the original object is the cast result, so its uses are retargeted to the
/// typed local.
/// </summary>
public static class CastScopeTypePropagation
{
    public static bool Run(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var changed = NullableCastScopeRecovery.Run(method);
        DominatorInfo? dominators = null;

        foreach (var block in cfg.Blocks.ToList())
        {
            for (var i = 0; i < block.Instructions.Count; i++)
            {
                if (block.Instructions[i] is not { OpCode: OpCode.IsInst, Operands: [LocalVariable instance, TypeAnalysisContext target, LocalVariable subject] })
                    continue;

                if (subject.Type != null && subject.Type.FullName == target.FullName)
                    continue;

                // "obj is bool" leaves obj a boxed object; the value only comes out of the unbox that follows
                if (target.IsValueType)
                    continue;

                if (NonNullSuccessor(block, i, instance) is not { } scope)
                {
                    Logging.Logger.VerboseNewline($"cast scope in {method.FullName}: no non-null successor for {block.Instructions[i]}", "TypeHier");
                    continue;
                }

                Logging.Logger.VerboseNewline($"cast scope in {method.FullName}: {block.Instructions[i]} -> block {scope.ID}", "TypeHier");


                dominators ??= new DominatorInfo(cfg);
                // The successful edge does not prove the value on other incoming edges of a join.
                // NullableCastScopeRecovery handles joins proved null-or-T with an always-defined local.
                if (scope.Predecessors.Count != 1 || !ReferenceEquals(scope.Predecessors[0], block)
                    || !dominators.Dominates(block, scope)) continue;

                // the compiler keeps the object in a copy (mov x19, x0) as often as in the tested register itself
                var aliases = Aliases(cfg, subject);
                foreach (var dominated in cfg.Blocks)
                {
                    if (!ReferenceEquals(dominated, scope) && !dominators.Dominates(scope, dominated))
                        continue;

                    foreach (var instruction in dominated.Instructions)
                        foreach (var alias in aliases)
                            changed |= Retarget(instruction, alias, instance);
                }
            }
        }

        return changed;
    }

    // the subject and every local that is a plain copy of it (transitively)
    private static List<LocalVariable> Aliases(ISILControlFlowGraph cfg, LocalVariable subject)
    {
        var aliases = new List<LocalVariable> { subject };
        var grew = true;
        while (grew)
        {
            grew = false;
            foreach (var instruction in cfg.Instructions)
            {
                if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable copy, LocalVariable source] }
                    && aliases.Contains(source) && !aliases.Contains(copy) && (copy.Type == null || copy.Type.FullName == "System.Object" || ReferenceEquals(copy.Type, source.Type)))
                {
                    aliases.Add(copy);
                    grew = true;
                }
            }
        }

        return aliases;
    }

    // The successor taken when the isinst result is non-null: the block's terminator tests it, possibly through a Not
    internal static Block? NonNullSuccessor(Block block, int isInstIndex, LocalVariable instance)
    {
        if (block.BlockType != BlockType.TwoWay || block.Instructions.Count == 0
            || block.Instructions[^1] is not { OpCode: OpCode.ConditionalJump, Operands: [Block jumpTarget, LocalVariable condition] })
            return null;

        var fallthrough = block.Successors.FirstOrDefault(s => !ReferenceEquals(s, jumpTarget));
        if (fallthrough == null)
            return null;

        // trace the condition back to the null test of the isinst result
        var jumpWhenNonNull = default(bool?);
        var current = condition;
        for (var i = block.Instructions.Count - 2; i > isInstIndex; i--)
        {
            var instruction = block.Instructions[i];
            if (instruction.Operands.Count == 0 || !ReferenceEquals(instruction.Operands[0], current))
                continue;

            switch (instruction)
            {
                case { OpCode: OpCode.Not, Operands: [_, LocalVariable inner] }:
                    jumpWhenNonNull = !(jumpWhenNonNull ?? true); // each Not flips the sense of the jump
                    current = inner;
                    continue;
                case { OpCode: OpCode.CheckNotEqual, Operands: [_, LocalVariable tested, Immediate { Value: 0 }] } when ReferenceEquals(tested, instance):
                    return Flip(jumpWhenNonNull, true) ? jumpTarget : fallthrough;
                case { OpCode: OpCode.CheckEqual, Operands: [_, LocalVariable tested, Immediate { Value: 0 }] } when ReferenceEquals(tested, instance):
                    return Flip(jumpWhenNonNull, false) ? jumpTarget : fallthrough;
                default:
                    return null;
            }
        }

        return null;
    }

    // whether the jump is taken on non-null: the raw test's sense, flipped once per Not seen (null = none seen)
    private static bool Flip(bool? nots, bool jumpsOnNonNull) => nots is { } sense ? sense == jumpsOnNonNull : jumpsOnNonNull;

    internal static bool Retarget(Instruction instruction, LocalVariable from, LocalVariable to)
    {
        var changed = false;
        for (var i = 0; i < instruction.Operands.Count; i++)
        {
            switch (instruction.Operands[i])
            {
                case LocalVariable local when ReferenceEquals(local, from)
                    && !(ReferenceEquals(instruction.Destination, local) && i == (instruction.OpCode is OpCode.Call or OpCode.IndirectCall ? 1 : 0)):
                    instruction.SetOperand(i, to);
                    changed = true;
                    break;
                case MemoryOperand { Base: LocalVariable baseLocal } memory when ReferenceEquals(baseLocal, from):
                    instruction.SetOperand(i, new MemoryOperand(to, memory.Index, memory.Addend, memory.Scale));

                    // [obj] is the klass pointer: a local already typed as the erased class becomes the precise class
                    if (memory is { Index: null, Addend: 0 } && i == 1 && instruction is { OpCode: OpCode.Move, Operands: [LocalVariable { Type: RuntimeClassTypeAnalysisContext } klass, _] }
                        && to.Type is { } precise)
                        klass.Type = new RuntimeClassTypeAnalysisContext(precise, precise.DeclaringAssembly);

                    changed = true;
                    break;

                // a field already resolved on the pre-cast type (delegate.invoke_impl on a Delegate-typed local) still
                // belongs to the object: reading it through the cast result is what lets the invoke resolve
                case FieldReference { Local: { } fieldLocal } field when ReferenceEquals(fieldLocal, from):
                    field.Local = to;
                    changed = true;
                    break;
            }
        }

        return changed;
    }
}
