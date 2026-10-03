using System;
using System.Collections.Generic;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// Normalize only the byte index of an already typed struct array. The result is useful only when
// its multiplier exactly matches the metadata element size; it never guesses an array's type.
internal sealed class StructFieldIndexNormalizer
{
    private readonly ISILControlFlowGraph _cfg;
    private readonly Dictionary<LocalVariable, Instruction?> _definitions = [];
    private readonly Dictionary<Instruction, (Block Block, int Position)> _sites = [];
    private readonly HashSet<LocalVariable> _storage;
    private DominatorInfo? _dominators;
    private readonly record struct Affine(LocalVariable? Root, long Scale, long Offset);

    internal StructFieldIndexNormalizer(ISILControlFlowGraph cfg)
    {
        _cfg = cfg;
        _storage = MutableValueStorage.Collect(cfg);
        foreach (var block in cfg.Blocks)
        for (var n = 0; n < block.Instructions.Count; n++)
        {
            var instruction = block.Instructions[n];
            _sites[instruction] = (block,n);
            if (instruction.Destination is LocalVariable local)
                _definitions[local] = _definitions.ContainsKey(local) ? null : instruction;
        }
    }

    // A hoisted pointer is a snapshot. The older array folding tables name its source locals;
    // only reuse those names if neither the array nor the index expression can have changed.
    internal bool CanReuseHoistedBase(LocalVariable pointer, Instruction access)
        => Stable(pointer,access,access,0);

    // Follow an address snapshot, not just an adjacent ADD. Paired loads often save
    // their base because their first destination overwrites the original register.
    internal MemoryOperand? ResolveArrayBase(MemoryOperand memory, Instruction access, int pointerSize)
    {
        if (pointerSize != 8 || memory.Base is not LocalVariable start
            || !CanReuseHoistedBase(start, access)) return null;
        // The header and scaled index can be added in either order, with saved
        // intermediate addresses. Resolve the array-bearing subtree first; an
        // integer subtree remains an index snapshot for Normalize to inspect.
        if (Address(start, access, 0) is not { } result
            || result.Index != null && memory.Index != null) return null;
        try { result.Addend = checked(result.Addend + memory.Addend); }
        catch (OverflowException) { return null; }
        if (memory.Index != null) { result.Index = memory.Index; result.Scale = memory.Scale; }
        return result;

        MemoryOperand? Address(IOperand operand, Instruction consumer, int depth)
        {
            if (depth > 12 || operand is not LocalVariable local) return null;
            if (local.Type is SzArrayTypeAnalysisContext) return new MemoryOperand(local);
            if (!_definitions.TryGetValue(local, out var definition) || definition == null || !Before(definition, consumer)) return null;
            if (definition is { OpCode: OpCode.Move, MemoryAccessSize: 0, NativeMemoryAccess: null,
                    NativeMemoryLane: null, FloatingMoveWidth: 0, IntegerMoveWidth: 0 or 64,
                    Operands: [_, LocalVariable source] })
                return Address(source, definition, depth + 1);
            if (definition is not { OpCode: OpCode.Add, IntegerArithmeticWidth: 64, Operands: [_, var left, var right] }) return null;
            var fromLeft = Address(left, definition, depth + 1);
            var fromRight = Address(right, definition, depth + 1);
            if ((fromLeft == null) == (fromRight == null)) return null;
            var address = fromLeft ?? fromRight!.Value;
            var displacement = fromLeft != null ? right : left;
            if (displacement is Immediate constant)
            {
                try { address.Addend = checked(address.Addend + constant.Value); }
                catch (OverflowException) { return null; }
                return address;
            }
            if (address.Index != null || displacement is not LocalVariable) return null;
            address.Index = displacement; address.Scale = 1;
            return address;
        }
    }

    // Keep each independent index snapshot. A hoisted row offset and a live
    // column index cannot be represented by MemoryOperand's single index slot.
    internal (LocalVariable Array, List<(LocalVariable Value, long Factor)> Terms, long Delta)? Composite(
        MemoryOperand memory, Instruction access, int pointerSize)
    {
        if (pointerSize != 8 || memory.Base is not LocalVariable start) return null;
        var pieces = new List<(IOperand Value, long Scale, Instruction Snapshot)>();
        if (memory.Index != null) pieces.Add((memory.Index, Math.Max(1, memory.Scale), access));
        IOperand current = start;
        var consumer = access;
        var seen = new HashSet<LocalVariable>();
        while (current is LocalVariable local && local.Type is not SzArrayTypeAnalysisContext && seen.Add(local))
        {
            if (_storage.Contains(local) || !Unchanged(local, consumer, access)
                || !_definitions.TryGetValue(local, out var definition) || definition == null || !Before(definition, consumer)) return null;
            if (definition is { OpCode: OpCode.Move, IntegerMoveWidth: 0 or 64, MemoryAccessSize: 0,
                    NativeMemoryAccess: null, NativeMemoryLane: null, FloatingMoveWidth: 0, Operands: [_, LocalVariable source] })
            { current = source; consumer = definition; continue; }
            if (definition is not { OpCode: OpCode.Add, IntegerArithmeticWidth: 64, Operands: [_, var left, var right] }) return null;
            if (right is LocalVariable { Type: SzArrayTypeAnalysisContext } || left is Immediate) (left, right) = (right, left);
            pieces.Add((right, 1, definition)); current = left; consumer = definition;
        }
        if (current is not LocalVariable { Type: SzArrayTypeAnalysisContext arrayType } array
            || _storage.Contains(array) || !Unchanged(array, consumer, access)
            || arrayType.ElementType.HasAnyGenericParameters()) return null;
        var size = arrayType.ElementType.IsValueType ? Utils.TypeSizes.UnboxedSize(arrayType.ElementType, pointerSize) : pointerSize;
        if (size <= 0 || size > int.MaxValue) return null;
        try
        {
            var offset = checked(memory.Addend - 4L * pointerSize);
            var terms = new List<(LocalVariable Value, long Factor)>();
            foreach (var (value, scale, snapshot) in pieces)
            {
                var evaluated = Evaluate(value, snapshot, access, 0);
                // A native X-register result is itself a usable snapshot. Its inputs
                // may have changed since it was computed: keep the result rather than
                // substituting those inputs. Check the snapshot at its actual address
                // consumer, so a later overwrite of the result still rejects the proof.
                if (evaluated == null && value is LocalVariable captured
                    && captured.Type?.FullName is "System.Int64" or "System.UInt64"
                    && !_storage.Contains(captured) && Unchanged(captured, snapshot, access)
                    && _definitions.TryGetValue(captured, out var capturedDefinition)
                    && capturedDefinition is { OpCode: OpCode.Add or OpCode.Subtract, IntegerArithmeticWidth: 64 }
                    && Before(capturedDefinition, snapshot))
                    evaluated = new Affine(captured, 1, 0);
                if (evaluated is not { } part) return null;
                part = Scale(part, scale); offset = checked(offset + part.Offset);
                if (part.Root == null) continue;
                if (part.Scale % size != 0 || part.Scale == 0 || ReferenceEquals(part.Root, array)
                    || part.Root.Type?.FullName is not ("System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64")) return null;
                terms.Add((part.Root, part.Scale / size));
            }
            if (terms.Count < 2 || terms.Count > 8 || offset % size != 0) return null;
            return (array, terms, offset / size);
        }
        catch (OverflowException) { return null; }
    }

    private bool Stable(IOperand operand, Instruction consumer, Instruction access, int depth)
    {
        if (depth > 12) return false;
        if (operand is Immediate) return true;
        if (operand is not LocalVariable local || _storage.Contains(local)) return false;
        if (!Unchanged(local, consumer, access)) return false;
        if (!_definitions.TryGetValue(local,out var definition)) return true;
        if (definition == null)
        {
            if (!ReferenceEquals(consumer,access)) return true;
            definition = ReachingLocalDefinition(local,consumer);
        }
        if (definition == null || !Before(definition,consumer)) return local.ParameterIndex >= 0;
        // Reading an array reference from an address-exposed slot captures its value.
        // The detector keeps this register as the array base, so later writes through
        // ref/out to the source slot cannot alter that captured reference. Never forward
        // the slot itself, a truncated pointer, or an address-exposed destination.
        if (local.Type is SzArrayTypeAnalysisContext && definition is
            { OpCode: OpCode.Move, Operands: [_, LocalVariable storage] } && _storage.Contains(storage))
            return storage.Type is SzArrayTypeAnalysisContext && Inference.ReferenceTypeConstraints.Same(local.Type, storage.Type)
            && definition is { IntegerMoveWidth: 0 or 64, FloatingMoveWidth: 0,
                MemoryAccessSize: 0 or 8, NativeMemoryLane: null,
                NativeMemoryAccess: null or { ByteCount: 8, RegisterWidth: 64, Signed: false, Floating: false, Ordered: false } };
        // The legacy hoist table can remove a shift before Normalize sees it. A narrow shift
        // is a truncating snapshot, even when its source is a stable, wide scaled index.
        if (definition.OpCode == OpCode.ShiftLeft && !Wide(definition.IntegerShiftWidth,local)) return false;
        if (definition.OpCode is OpCode.Add or OpCode.Subtract or OpCode.Multiply && definition.IntegerArithmeticWidth is not (0 or 64)) return !ReferenceEquals(consumer,access);
        if (definition.OpCode == OpCode.Move && definition.IntegerMoveWidth is not (0 or 64)) return !ReferenceEquals(consumer,access);
        if (definition.OpCode is OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.ShiftLeft
            || definition is { OpCode: OpCode.Move, Operands: [_, LocalVariable or Immediate] })
        {
            for (var i=1;i<definition.Operands.Count;i++)
                if (!Stable(definition.Operands[i],definition,access,depth+1)) return false;
        }
        return true;
    }

    internal MemoryOperand? Normalize(MemoryOperand memory, Instruction access, long elementSize, int pointerSize)
    {
        // This rule currently proves 64-bit address arithmetic only. Narrow arithmetic is kept as
        // an atom, preserving its truncation instead of distributing it into a wide expression.
        if (pointerSize != 8 || elementSize <= 0 || elementSize > int.MaxValue || memory.Index == null)
            return null;
        try
        {
            if (Evaluate(memory.Index, access, access, 0) is not { } index) return null;
            index = Scale(index, Math.Max(memory.Scale,1));
            if (index.Root == null)
                return new MemoryOperand(memory.Base, null, checked(memory.Addend + index.Offset), 0);
            if (index.Root == null || index.Scale != elementSize || ReferenceEquals(index.Root,memory.Base)) return null;
            return new MemoryOperand(memory.Base,index.Root,checked(memory.Addend+index.Offset),(int)elementSize);
        }
        catch (OverflowException) { return null; }
    }

    private bool Before(Instruction definition, Instruction consumer)
    {
        if (!_sites.TryGetValue(definition,out var d) || !_sites.TryGetValue(consumer,out var u)) return false;
        return d.Block == u.Block ? d.Position < u.Position
            : (_dominators ??= new DominatorInfo(_cfg)).Dominates(d.Block,u.Block);
    }

    private Affine? Evaluate(IOperand operand, Instruction consumer, Instruction access, int depth)
    {
        if (depth > 12) return null;
        if (operand is Immediate value) return new(null,0,value.Value);
        if (operand is not LocalVariable local || _storage.Contains(local)) return null;
        if (!Unchanged(local, consumer, access)) return null;
        var atom = new Affine(local,1,0);
        if (!_definitions.TryGetValue(local,out var definition)) return atom;
        // Do not substitute a snapshot with a later value of its source after leaving SSA.
        if (definition == null) return atom;
        if (!Before(definition,consumer)) return local.ParameterIndex >= 0 ? atom : null;
        Affine? Left(IOperand source) => Evaluate(source,definition,access,depth+1);
        switch (definition.OpCode)
        {
            case OpCode.Move when definition.IntegerMoveWidth == 0
                                  && definition.Operands[1] is Immediate { Value: >= 0 and <= int.MaxValue } constant:
                // An ISIL literal in this range is identical at both W and X width.
                return new(null, 0, constant.Value);
            case OpCode.Move when definition.IntegerMoveWidth == 32
                                  && definition.Operands[1] is Immediate word:
                return new(null, 0, unchecked((uint)word.Value));
            case OpCode.Move when Wide(definition.IntegerMoveWidth,local)
                                  && definition.Operands[1] is LocalVariable or Immediate:
                return Left(definition.Operands[1]);
            case OpCode.ShiftLeft when Wide(definition.IntegerShiftWidth,local)
                                      && definition.Operands[2] is Immediate { Value: >= 0 and < 63 } shift:
                return Left(definition.Operands[1]) is { } shifted ? Scale(shifted,1L << (int)shift.Value) : null;
            case OpCode.Multiply when Wide(definition.IntegerArithmeticWidth,local):
                if (definition.Operands[2] is Immediate factor && Left(definition.Operands[1]) is { } product)
                    return Scale(product,factor.Value);
                if (definition.Operands[1] is Immediate otherFactor && Left(definition.Operands[2]) is { } otherProduct)
                    return Scale(otherProduct,otherFactor.Value);
                return null;
            case OpCode.Add or OpCode.Subtract when Wide(definition.IntegerArithmeticWidth,local):
                if (Left(definition.Operands[1]) is not { } left || Left(definition.Operands[2]) is not { } right) return null;
                if (definition.OpCode == OpCode.Subtract) right = Scale(right,-1);
                if (left.Root != null && right.Root != null && !ReferenceEquals(left.Root,right.Root)) return null;
                return new(left.Root ?? right.Root,checked(left.Scale+right.Scale),checked(left.Offset+right.Offset));
            default:
                return atom;
        }
    }

    private static bool Wide(int nativeWidth, LocalVariable result)
        => nativeWidth == 64 || nativeWidth == 0 && result.Type?.FullName is "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr";

    private Instruction? ReachingLocalDefinition(LocalVariable local, Instruction consumer)
    {
        if (!_sites.TryGetValue(consumer, out var site)) return null;
        for (var n = site.Position - 1; n >= 0; n--)
            if (ReferenceEquals(site.Block.Instructions[n].Destination,local)) return site.Block.Instructions[n];
        return null;
    }

    // Check all paths from the snapshot to this use; later loop updates do not invalidate it.
    private bool Unchanged(LocalVariable local, Instruction snapshot, Instruction use)
    {
        if (ReferenceEquals(snapshot,use)) return true;
        // A read-modify-write consumes the old value. The local now names the result, so
        // substituting it for that input would apply the operation a second time.
        if (ReferenceEquals(snapshot.Destination,local)) return false;
        if (!Before(snapshot,use) || !_sites.TryGetValue(use,out var site)) return false;
        var visited = new HashSet<Block>();
        bool Scan(Block block, int end)
        {
            for (var n=end-1;n>=0;n--)
            {
                var instruction=block.Instructions[n];
                if (ReferenceEquals(instruction,snapshot)) return true;
                if (ReferenceEquals(instruction.Destination,local)) return false;
            }
            if (!visited.Add(block)) return true;
            if (block.Predecessors.Count==0) return false;
            foreach(var predecessor in block.Predecessors)
                if (!Scan(predecessor,predecessor.Instructions.Count)) return false;
            return true;
        }
        return Scan(site.Block,site.Position);
    }

    private static Affine Scale(Affine value,long scale)
        => new(value.Root,checked(value.Scale*scale),checked(value.Offset*scale));
}
