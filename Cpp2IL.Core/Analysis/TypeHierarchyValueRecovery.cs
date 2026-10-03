using System;
using System.Collections.Generic;
using System.Linq;
using System.Buffers.Binary;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

internal static class TypeHierarchyValueRecovery
{
    // A hierarchy test may produce data instead of terminating a block. Match its complete selection diamond,
    // including the depth-failure value, before changing the predicate. The CFG/phi edge order stays unchanged.
    internal static bool Run(MethodAnalysisContext method, Func<ulong, uint?>? readConstant = null)
    {
        if (method.AppContext.Binary.PointerSizeBytes != 8) return false;
        readConstant ??= address => ReadConstant(method, address);
        var changed = false;
        foreach (var arm in method.ControlFlowGraph!.Blocks.ToArray())
        {
            var context = new MatchContext(method);
            foreach (var load in arm.Instructions.ToArray())
            {
                var proof = Match(context, arm, load, readConstant);
                if (proof == null) continue;
                var (guard, branch, target, subject, value) = proof;
                var instance = new LocalVariable("typeSelection", new Register(null, "ISINST_VALUE"), target);
                var predicate = new LocalVariable("typeSelectionCondition", new Register(null, "ISINST_VALUE_CONDITION"), method.AppContext.SystemTypes.SystemBooleanType);
                var at = guard.Instructions.IndexOf(branch);
                guard.Instructions.Insert(at, new Instruction(-1, OpCode.IsInst, instance, target, subject) { Address = branch.Address });
                guard.Instructions.Insert(at + 1, new Instruction(-1,
                    ReferenceEquals(branch.Operands[0], arm) ? OpCode.CheckNotEqual : OpCode.CheckEqual,
                    predicate, instance, new Immediate(0)) { Address = branch.Address });
                branch.SetOperand(1, predicate);
                load.OpCode = OpCode.Move;
                load.SetOperand(1, new FloatLiteral(BitConverter.Int32BitsToSingle(unchecked((int)value))));
                changed = true;
                // Rebuild readers/definitions after a successful transaction; never reuse a stale proof snapshot.
                break;
            }
        }
        if (changed) DeadCodeEliminator.Run(method);
        return changed;
    }

    private sealed record Proof(Block Guard, Instruction Branch, TypeAnalysisContext Target, LocalVariable Subject, uint Value);

    private static Proof? Match(MatchContext context, Block arm, Instruction load, Func<ulong, uint?> read)
    {
        if (load is not { OpCode: OpCode.Move, Operands: [LocalVariable output, MemoryOperand { Base: { } tableBase, Index: { } index, Scale: 4, Addend: 0 }],
                NativeMemoryAccess: { ByteCount: 4, RegisterWidth: 32, Floating: true, Ordered: false } }
            || arm.Predecessors.Count != 1 || arm.Successors.Count != 1 || context.MultiplyDefined.Contains(output)) return null;
        var evidence = new HashSet<Instruction> { load };
        IOperand? Resolve(IOperand operand)
        {
            var seen = new HashSet<LocalVariable>();
            while (operand is LocalVariable local)
            {
                if (context.MultiplyDefined.Contains(local) || !seen.Add(local)) return null;
                if (!context.Definitions.TryGetValue(local, out var definition)) return operand;
                evidence.Add(definition);
                if (definition is not { OpCode: OpCode.Move, Operands: [_, var source] }) return operand;
                operand = source;
            }
            return operand;
        }
        Instruction? Definition(IOperand operand)
        {
            var root = Resolve(operand);
            return root is LocalVariable local && context.Definitions.TryGetValue(local, out var definition) ? definition : null;
        }
        MemoryOperand? Memory(IOperand operand, int width)
        {
            // Folded memory operands have lost their native transfer evidence. Wait for a proved load instead.
            var definition = context.Definition(operand);
            if (definition is not { OpCode: OpCode.Move, NativeMemoryAccess: { Signed: false, Floating: false, Ordered: false } access }
                || access.ByteCount != width || access.RegisterWidth != (width == 1 ? 32 : 64) || definition.MemoryAccessSize != width) return null;
            return Resolve(operand) is MemoryOperand memory ? memory : null;
        }

        if (Resolve(tableBase) is not Immediate table || table.UnsignedValue > ulong.MaxValue - 7
            || Definition(index) is not { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, var entryValue, var targetOperand] } equal
            || Resolve(targetOperand) is not TypeAnalysisContext target || target is RuntimeClassTypeAnalysisContext or GenericParameterTypeAnalysisContext
            || target.IsValueType || target.IsInterface
            || Memory(entryValue, 8) is not { Base: { } address, Index: null, Scale: 0, Addend: -8 }
            || Definition(address) is not { OpCode: OpCode.Add, Operands: [_, var hierarchy, var shifted] }
            || Memory(hierarchy, 8) is not { Base: LocalVariable klass, Index: null, Scale: 0, Addend: var hierarchyOffset }
            || hierarchyOffset != RuntimeLayoutContract.Offset(context.Method.AppContext, "Il2CppClass.typeHierarchy", 0xC8)
            || Definition(shifted) is not { OpCode: OpCode.ShiftLeft, Operands: [_, var targetDepth, Immediate { Value: 3 }] }
            || Memory(targetDepth, 1) is not { Base: LocalVariable targetKlass, Index: null, Scale: 0, Addend: var depthOffset }
            || depthOffset != RuntimeLayoutContract.Offset(context.Method.AppContext, "Il2CppClass.typeHierarchyDepth", 0x12C)
            || !ReferenceEquals(Resolve(targetKlass), target)
            || Memory(klass, 8) is not { Base: LocalVariable subject, Index: null, Scale: 0, Addend: 0 }
            || subject.Type is RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext
            || context.MultiplyDefined.Contains(subject)
            || context.Method.ParameterLocals.Contains(subject) && context.Definitions.ContainsKey(subject)
            || context.Cfg.Instructions.Any(i => i.Operands.OfType<AddressOf>().Any(a => ReferenceEquals(a.Target, subject)))) return null;

        var guard = arm.Predecessors[0];
        if (guard.Successors.Count != 2 || guard.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump, Operands: [Block taken, var condition] } branch
            || Definition(condition) is not { Operands: [_, var left, var right] } depthCheck) return null;
        bool IsDepth(IOperand operand, LocalVariable owner) => Memory(operand, 1) is { Base: LocalVariable b, Index: null, Scale: 0, Addend: var candidateDepth } && candidateDepth == RuntimeLayoutContract.Offset(context.Method.AppContext, "Il2CppClass.typeHierarchyDepth", 0x12C) && ReferenceEquals(b, owner);
        bool? trueMeansEnough = IsDepth(left, klass) && IsDepth(right, targetKlass) ? depthCheck.OpCode switch
        {
            OpCode.CheckGreaterOrEqualUnsigned => true, OpCode.CheckLessUnsigned => false, _ => null
        } : IsDepth(left, targetKlass) && IsDepth(right, klass) ? depthCheck.OpCode switch
        {
            OpCode.CheckLessOrEqualUnsigned => true, OpCode.CheckGreaterUnsigned => false, _ => null
        } : null;
        if (trueMeansEnough == null || ReferenceEquals(taken, arm) != trueMeansEnough) return null;
        var failure = guard.Successors.Single(b => b != arm);
        var join = arm.Successors[0];
        if (failure == arm || failure.Predecessors.Count != 1 || failure.Predecessors[0] != guard
            || failure.Successors.Count != 1 || failure.Successors[0] != join || join.Predecessors.Count != 2) return null;
        var armIndex = join.Predecessors.IndexOf(arm) + 1;
        var failureIndex = join.Predecessors.IndexOf(failure) + 1;
        if (armIndex == 0 || failureIndex == 0) return null;
        var phis = join.Instructions.Where(i => i.OpCode == OpCode.Phi).ToArray();
        var candidates = phis.Where(i => i.Operands.Count == 3 && ReferenceEquals(i.Operands[armIndex], output)).ToArray();
        if (candidates.Length != 1) return null;
        var phi = candidates[0];
        if (Resolve(phi.Operands[failureIndex]) is not FloatLiteral fallback
            || phis.Any(i => i != phi && (i.Operands.Count != 3 || !Equals(i.Operands[armIndex], i.Operands[failureIndex])))) return null;

        var falseBits = read(table.UnsignedValue + (equal.OpCode == OpCode.CheckEqual ? 0UL : 4UL));
        var trueBits = read(table.UnsignedValue + (equal.OpCode == OpCode.CheckEqual ? 4UL : 0UL));
        if (falseBits == null || trueBits == null || unchecked((uint)BitConverter.SingleToInt32Bits(fallback.Value)) != falseBits) return null;

        // Null must retain its existing path/exception behavior, rather than becoming isinst(null) == null.
        var dominators = new DominatorInfo(context.Cfg);
        context.Definitions.TryGetValue(subject, out var subjectDefinition);
        if (!context.Cfg.Blocks.Any(b => CastScopeTypePropagation.NonNullSuccessor(b, -1, subject) is { } nonNull
            && nonNull.Predecessors.Count == 1 && dominators.Dominates(b, guard) && dominators.Dominates(nonNull, guard)
            && (subjectDefinition == null ? context.Method.ParameterLocals.Contains(subject) : context.Dominates(subjectDefinition, b.Instructions[^1])))) return null;

        // The predicate moves to the guard. Its subject and target evidence must already be available there.
        foreach (var i in evidence)
            if (context.HomeBlock[i] != arm && context.HomeBlock[i] != failure
                && (!dominators.Dominates(context.HomeBlock[i], guard)
                    || context.HomeBlock[i] == guard && guard.Instructions.IndexOf(i) >= guard.Instructions.IndexOf(branch))) return null;
        foreach (var b in new[] { arm, failure })
        foreach (var i in b.Instructions)
        {
            if (i.OpCode == OpCode.Nop || i is { OpCode: OpCode.Jump, Operands: [Block destination] } && destination == join) continue;
            if (!evidence.Contains(i) || i.Destination is not LocalVariable local || context.MultiplyDefined.Contains(local)) return null;
            if (context.Readers.TryGetValue(local, out var readers)
                && readers.Any(reader => context.HomeBlock[reader] != b && reader != phi)) return null;
        }
        // No dependency of the guard's new test may originate in one of its arms.
        if (subjectDefinition != null && !context.Dominates(subjectDefinition, context.Definition(klass)!)) return null;
        return new(guard, branch, target, subject, trueBits.Value);
    }

    private static uint? ReadConstant(MethodAnalysisContext method, ulong address)
    {
        var binary = method.AppContext.Binary;
        if (address == 0 || address > ulong.MaxValue - 3 || !binary.TryMapVirtualAddressToRaw(address, out var raw) || raw < 0
            || raw > binary.RawLength - 4) return null;
        for (var i = 0; i < 4; i++)
            if (!binary.IsReadOnlyVirtualAddress(address + (ulong)i) || !binary.TryMapVirtualAddressToRaw(address + (ulong)i, out var at) || at != raw + i) return null;
        return DecodeConstant(binary.GetRawBinaryContent().Slice((int)raw, 4), binary.IsBigEndian);
    }

    internal static uint DecodeConstant(ReadOnlySpan<byte> bytes, bool bigEndian) => bigEndian
        ? BinaryPrimitives.ReadUInt32BigEndian(bytes) : BinaryPrimitives.ReadUInt32LittleEndian(bytes);
}
