using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>Recover complete frame copies and exact scalar selections from incoming integer ABI lanes.</summary>
internal static class IntegerAggregateParameterRecovery
{
    private sealed record Lane(int Offset, int Available);

    internal static bool Run(MethodAnalysisContext method)
    {
        return method.AppContext.InstructionSet.CallingConventionResolver is Arm64CallingConventionResolver convention && Run(method, convention);
    }

    internal static bool Run(MethodAnalysisContext method, Arm64CallingConventionResolver convention)
    {
        if (method.AppContext.Binary.PointerSizeBytes != 8 || !method.AppContext.Binary.IsLittleEndian) return false;
        var changed = false;
        var prelude = new List<Instruction>();
        var context = new MatchContext(method);
        var first = method.IsStatic ? 0 : 1;
        var sharedBody = Arm64FullySharedBody.Find(method);
        for (var p = 0; p < method.Parameters.Count && first + p < method.ParameterOperands.Count; p++)
        {
            if (sharedBody != null && Arm64FullySharedBody.VariableSize(sharedBody.Parameters[p].ParameterType)) continue;
            var parameter = method.Parameters[p]; var type = parameter.ParameterType;
            var size = TypeSizes.UnboxedSize(type, 8);
            var lanes = size <= 8 ? 1 : 2;
            if (!type.IsValueType || ScalarMemoryRecovery.IsScalar(type) || type is WrappedTypeAnalysisContext || type.HasAnyGenericParameters()
                || size is <= 0 or > 16 || convention.IntegerLanes(parameter) != lanes
                || !ValidLayout(type, 0)
                || method.ParameterOperands[first + p] is not Register { Name: var name }
                || !name.StartsWith("X") || !int.TryParse(name[1..], out var register) || register < 0 || register > 8 - lanes) continue;
            var low = method.Locals.FirstOrDefault(l => l.Register.Name == name && l.Register.Version == -1);
            low ??= method.ParameterLocals.FirstOrDefault(l => l.ParameterIndex == p && l.Register.Name == $"INTEGER_PARAM_{p}");
            var high = lanes == 2 ? method.Locals.FirstOrDefault(l => l.Register.Name == $"X{register + 1}" && l.Register.Version == -1) : null;
            if (low != null && !method.ParameterLocals.Contains(low) || low == null && high == null) continue;
            LocalVariable? snapshot = null;
            LocalVariable Capture()
            {
                if (snapshot != null) return snapshot;
                if (low == null)
                {
                    low = new LocalVariable(parameter.ParameterName, new Register(null, $"INTEGER_PARAM_{p}"), type);
                    method.Locals.Add(low); method.ParameterLocals.Add(low);
                }
                low.Type = type;
                low.ParameterIndex = p;
                snapshot = new LocalVariable("incomingValue", new Register(null, $"INCOMING_VALUE_{p}_{method.Locals.Count}"), type);
                method.Locals.Add(snapshot);
                prelude.Add(new Instruction(-1, OpCode.Move, snapshot, low) { AggregateStoreSize = size });
                return snapshot;
            }
            Lane? Source(IOperand source, Instruction use, HashSet<LocalVariable> seen, bool allowSelection = false)
            {
                if (source is not LocalVariable local || !seen.Add(local) || context.MultiplyDefined.Contains(local)) return null;
                if (!context.Definitions.ContainsKey(local))
                    return local == low ? new(0, (int)System.Math.Min(size, 8)) : local == high ? new(8, (int)size - 8) : null;
                if (!context.Definitions.TryGetValue(local, out var definition) || !context.Dominates(definition, use)
                    || FrameSlots.OffsetOf(local) != null) return null;
                if (definition is { OpCode: OpCode.Move, MemoryAccessSize: 0, NativeMemoryAccess: null, IntegerMoveWidth: 32 or 64, Operands: [_, var value] }
                    && Source(value, definition, seen, allowSelection) is { } lane)
                    return lane with { Available = System.Math.Min(lane.Available, definition.IntegerMoveWidth / 8) };
                if (!allowSelection) return null;
                // The shift lifter emits a same-address output Move after its width-normalized shift.
                if (definition is { OpCode: OpCode.Move, MemoryAccessSize: 0, NativeMemoryAccess: null, IntegerMoveWidth: 0,
                        Address: > 0, Operands: [_, LocalVariable moved] }
                    && context.Definitions.TryGetValue(moved, out var shiftResult) && shiftResult.Address == definition.Address
                    && shiftResult.OpCode is OpCode.ShiftRight or OpCode.ShiftRightUnsigned)
                    return Source(moved, definition, seen, true);
                return Selection(definition, seen);
            }
            Lane? Selection(Instruction definition, HashSet<LocalVariable> seen)
            {
                if (definition is not { OpCode: OpCode.ShiftRight or OpCode.ShiftRightUnsigned,
                        IntegerShiftWidth: 32 or 64, MemoryAccessSize: 0, NativeMemoryAccess: null,
                        Operands: [_, var selected, Immediate { Value: >= 0 and < 64 } shift] }
                    || shift.Value % 8 != 0 || shift.Value >= definition.IntegerShiftWidth) return null;
                var selectionUse = definition;
                if (selected is LocalVariable converted && context.Definitions.TryGetValue(converted, out var conversion)
                    && !context.MultiplyDefined.Contains(converted) && context.Dominates(conversion, definition)
                    && conversion is { OpCode: OpCode.Convert, MemoryAccessSize: 0, NativeMemoryAccess: null, Address: > 0,
                        Operands: [_, TypeAnalysisContext target, var original] }
                    && conversion.Address == definition.Address
                    && target.FullName == (definition.IntegerShiftWidth == 64
                        ? definition.OpCode == OpCode.ShiftRightUnsigned ? "System.UInt64" : "System.Int64"
                        : definition.OpCode == OpCode.ShiftRightUnsigned ? "System.UInt32" : "System.Int32"))
                { selected = original;selectionUse = conversion; }
                if (Source(selected, selectionUse, seen, true) is not { } input) return null;
                var offset = (int)shift.Value / 8;
                var available = System.Math.Min(input.Available, definition.IntegerShiftWidth / 8) - offset;
                return available > 0 ? new(input.Offset + offset, available) : null;
            }
            FieldReference? WordField(Lane lane, Instruction at)
            {
                if (lane.Available < 4 || Leaf(type, lane.Offset, 4, []) is not { } path
                    || path[^1].Field.FieldType.FullName is not ("System.Int32" or "System.UInt32")) return null;
                var holder = Capture();
                foreach (var part in path.Take(path.Count - 1))
                {
                    var address = new LocalVariable("incomingMember", new Register(null, $"INCOMING_MEMBER_{method.Locals.Count}"), new ByRefTypeAnalysisContext(part.Field.FieldType));
                    method.Locals.Add(address);
                    context.InsertBefore(at, new Instruction(-1, OpCode.Move, address, new AddressOf(new FieldReference(part.Field, holder, (int)part.Offset))) { Address = at.Address });
                    holder = address;
                }
                return new FieldReference(path[^1].Field, holder, (int)path[^1].Offset);
            }
            foreach (var block in context.Cfg.Blocks)
            foreach (var instruction in block.Instructions.ToArray())
            {
                // Both untouched ABI lanes still describe the same incoming managed
                // value. Keep that snapshot instead of rebuilding it through fields
                // that may be private to a different declaring type.
                if (lanes == 2 && instruction is { OpCode: OpCode.PackIntegerPair,
                        Operands: [LocalVariable packed, TypeAnalysisContext packedType, var packedLow, var packedHigh] }
                    && Inference.ReferenceTypeConstraints.Same(type, packedType)
                    && Source(packedLow, instruction, []) is { Offset: 0, Available: 8 }
                    && Source(packedHigh, instruction, []) is { Offset: 8 } highLane && highLane.Available >= size - 8)
                {
                    packed.Type = type; instruction.OpCode = OpCode.Move;
                    instruction.SetOperands(packed, Capture()); instruction.AggregateStoreSize = size;
                    context.Rewrote(instruction); changed = true; continue;
                }
                // Shifting an X lane left by at least 32 discards its upper word,
                // including any padding. Recover only the proven low metadata word;
                // a smaller shift still observes the rest of the lane.
                if (instruction is { OpCode: OpCode.ShiftLeft, IntegerShiftWidth: 64,
                        Operands: [_, var shiftedLane, Immediate { Value: >= 32 and < 64 }] }
                    && Source(shiftedLane, instruction, [], true) is { } leftLane
                    && WordField(leftLane, instruction) is { } leftField)
                {
                    var word = new LocalVariable("incomingWord", new Register(null, $"INCOMING_WORD_{method.Locals.Count}"), method.AppContext.SystemTypes.SystemUInt32Type);
                    method.Locals.Add(word);
                    var bits = new LocalVariable("incomingBits", new Register(null, $"INCOMING_BITS_{method.Locals.Count}"), method.AppContext.SystemTypes.SystemUInt64Type);
                    method.Locals.Add(bits);
                    context.InsertBefore(instruction, new Instruction(-1, OpCode.Convert, word, word.Type!, leftField) { Address = instruction.Address });
                    context.InsertBefore(instruction, new Instruction(-1, OpCode.Convert, bits, bits.Type!, word) { Address = instruction.Address });
                    instruction.SetOperand(1, bits); context.Rewrote(instruction); changed = true; continue;
                }
                // The low W word of each incoming ABI register is an independent
                // member. For a 16-byte rectangle in X1/X2, ADD W9,W2,W1 means
                // rect.width + rect.x, not two reads of rect.x.
                if (instruction is { IntegerArithmeticWidth: 32, Operands.Count: 3,
                        OpCode: OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.Divide
                            or OpCode.DivideUnsigned or OpCode.Or or OpCode.Xor })
                {
                    for (var operand = 1; operand < 3; operand++)
                        if (Source(instruction.Operands[operand], instruction, [], true) is { } arithmeticLane
                            && WordField(arithmeticLane, instruction) is { } arithmeticField)
                        {
                            instruction.SetOperand(operand, arithmeticField);
                            context.Rewrote(instruction); changed = true;
                        }
                    continue;
                }
                // A W-register comparison observes one word of an incoming aggregate, not
                // the whole managed value. The native width and metadata leaf prove which
                // member participates; a 64-bit or widthless comparison keeps its full lane.
                if (instruction is { IntegerComparisonWidth: 32, Operands.Count: 3,
                        OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual or OpCode.CheckLess or OpCode.CheckLessUnsigned
                            or OpCode.CheckLessOrEqual or OpCode.CheckLessOrEqualUnsigned or OpCode.CheckGreater
                            or OpCode.CheckGreaterUnsigned or OpCode.CheckGreaterOrEqual or OpCode.CheckGreaterOrEqualUnsigned })
                {
                    for (var operand = 1; operand < 3; operand++)
                        if (Source(instruction.Operands[operand], instruction, [], true) is { } comparedLane
                            && WordField(comparedLane, instruction) is { } comparedField)
                        {
                            instruction.SetOperand(operand, comparedField);
                            context.Rewrote(instruction); changed = true;
                        }
                    continue;
                }
                // A native SXTW starts with an explicit low-word conversion. Preserve its signedness
                // while replacing packed aggregate bits with the exact four-byte metadata member.
                if (instruction is { OpCode: OpCode.Convert, Address: > 0,
                        Operands: [LocalVariable narrowed, TypeAnalysisContext { FullName: "System.Int32" or "System.UInt32" } wordType, var rawWord] }
                    && Source(rawWord, instruction, [], true) is { } wordLane && WordField(wordLane, instruction) is { } wordField)
                {
                    narrowed.Type = wordType; instruction.SetOperand(2, wordField);
                    context.Rewrote(instruction); changed = true; continue;
                }
                // An exact remaining word after a 64-bit shift is a member, with either sign or zero
                // extension. Do not substitute a field for partial shifts or for a wider bit range.
                if (instruction is { OpCode: OpCode.ShiftRight or OpCode.ShiftRightUnsigned, IntegerShiftWidth: 64,
                        Operands: [LocalVariable selectedWord, _, Immediate { Value: 32 }] }
                    && Selection(instruction, []) is { Available: 4 } selectedWordLane
                    && WordField(selectedWordLane, instruction) is { } selectedWordField)
                {
                    var signed = instruction.OpCode == OpCode.ShiftRight;
                    var narrowType = signed ? method.AppContext.SystemTypes.SystemInt32Type : method.AppContext.SystemTypes.SystemUInt32Type;
                    var resultType = signed ? method.AppContext.SystemTypes.SystemInt64Type : method.AppContext.SystemTypes.SystemUInt64Type;
                    var wordComponent = new LocalVariable("incomingWord", new Register(null, $"INCOMING_WORD_{method.Locals.Count}"), narrowType);
                    method.Locals.Add(wordComponent);
                    context.InsertBefore(instruction, new Instruction(-1, OpCode.Convert, wordComponent, narrowType, selectedWordField) { Address = instruction.Address });
                    selectedWord.Type = resultType; instruction.OpCode = OpCode.Convert;
                    instruction.SetOperands(selectedWord, resultType, wordComponent);
                    context.Rewrote(instruction); changed = true; continue;
                }
                if (lanes == 2 && instruction is { OpCode: OpCode.Move, Operands: [LocalVariable slot, var source], MemoryAccessSize: 8 }
                    && FrameSlots.OffsetOf(slot) is { } offset && Ordinary(instruction, 8)
                    && Source(source, instruction, []) is { Offset: 0, Available: 8 })
                {
                    var next = block.Instructions.Skip(block.Instructions.IndexOf(instruction) + 1).FirstOrDefault(i => i.OpCode != OpCode.Nop);
                    if (next is { OpCode: OpCode.Move, Operands: [LocalVariable second, var secondSource] }
                        && FrameSlots.OffsetOf(second) == offset + 8 && next.MemoryAccessSize == size - 8
                        && Ordinary(next, (int)size - 8) && Source(secondSource, next, []) is { Offset: 8 } other && other.Available >= size - 8)
                    {
                        instruction.SetOperands(slot, Capture()); instruction.MemoryAccessSize = 0;
                        instruction.NativeMemoryAccess = null; instruction.AggregateStoreSize = size; slot.Type = type;
                        next.OpCode = OpCode.Nop; next.SetOperands(); changed = true;
                        context.Rewrote(instruction); context.Rewrote(next);
                    }
                }
                if (instruction is { OpCode: OpCode.Move, IntegerToFloatBitMoveWidth: 32 or 64, MemoryAccessSize: 0, NativeMemoryAccess: null,
                        Operands: [LocalVariable floating, var raw] }
                    && Source(raw, instruction, [], true) is { } selectedLane
                    && instruction.IntegerToFloatBitMoveWidth / 8 is var floatSize && floatSize <= selectedLane.Available
                    && Leaf(type, selectedLane.Offset, floatSize, []) is { } floatPath
                    && floatPath[^1].Field.FieldType.FullName == (floatSize == 4 ? "System.Single" : "System.Double"))
                {
                    var floatHolder = Capture();
                    foreach (var part in floatPath.Take(floatPath.Count - 1))
                    {
                        var address = new LocalVariable("incomingMember", new Register(null, $"INCOMING_MEMBER_{method.Locals.Count}"), new ByRefTypeAnalysisContext(part.Field.FieldType));
                        method.Locals.Add(address);
                        context.InsertBefore(instruction, new Instruction(-1, OpCode.Move, address, new AddressOf(new FieldReference(part.Field, floatHolder, (int)part.Offset))));
                        floatHolder = address;
                    }
                    floating.Type = floatPath[^1].Field.FieldType;
                    instruction.SetOperands(floating, new FieldReference(floatPath[^1].Field, floatHolder, (int)floatPath[^1].Offset));
                    instruction.IntegerToFloatBitMoveWidth = 0;instruction.IntegerMoveWidth = 0;
                    context.Rewrote(instruction);changed = true;continue;
                }
                if (instruction is not { OpCode: OpCode.And, IntegerArithmeticWidth: 32 or 64,
                        Operands: [LocalVariable destination, var selected, Immediate { Value: 255 or 65535 or 4294967295 } mask] }) continue;
                var width = mask.Value == 255 ? 1 : mask.Value == 65535 ? 2 : 4;
                var shift = 0; var available = instruction.IntegerArithmeticWidth / 8; var use = instruction;
                if (selected is LocalVariable shifted && !context.MultiplyDefined.Contains(shifted)
                    && context.Definitions.TryGetValue(shifted, out var selection) && context.Dominates(selection, instruction)
                    && selection is { OpCode: OpCode.ShiftRight or OpCode.ShiftRightUnsigned, IntegerShiftWidth: 32 or 64,
                        Operands: [_, var unshifted, Immediate { Value: >= 0 and < 64 } amount] })
                {
                    if (amount.Value % 8 != 0 || amount.Value >= selection.IntegerShiftWidth) continue;
                    shift = (int)amount.Value / 8; available = System.Math.Min(available, selection.IntegerShiftWidth / 8 - shift);
                    selected = unshifted; use = selection;
                }
                if (Source(selected, use, []) is not { } lane || width > available || width > lane.Available - shift
                    || Leaf(type, lane.Offset + shift, width, []) is not { } path) continue;
                var leaf = path[^1].Field.FieldType;
                if (leaf.FullName is not ("System.Boolean" or "System.Byte" or "System.SByte" or "System.Char"
                    or "System.Int16" or "System.UInt16" or "System.Int32" or "System.UInt32")) continue;
                var holder = Capture();
                foreach (var part in path.Take(path.Count - 1))
                {
                    var address = new LocalVariable("incomingMember", new Register(null, $"INCOMING_MEMBER_{method.Locals.Count}"), new ByRefTypeAnalysisContext(part.Field.FieldType));
                    method.Locals.Add(address);
                    context.InsertBefore(instruction, new Instruction(-1, OpCode.Move, address, new AddressOf(new FieldReference(part.Field, holder, (int)part.Offset))));
                    holder = address;
                }
                var unsigned = width == 1 ? method.AppContext.SystemTypes.SystemByteType
                    : width == 2 ? method.AppContext.SystemTypes.SystemUInt16Type : method.AppContext.SystemTypes.SystemUInt32Type;
                var component = new LocalVariable("incomingBits", new Register(null, $"INCOMING_BITS_{method.Locals.Count}"), unsigned);
                method.Locals.Add(component);
                context.InsertBefore(instruction, new Instruction(-1, OpCode.Convert, component, unsigned,
                    new FieldReference(path[^1].Field, holder, (int)path[^1].Offset)));
                var result = instruction.IntegerArithmeticWidth == 64 ? method.AppContext.SystemTypes.SystemUInt64Type : method.AppContext.SystemTypes.SystemUInt32Type;
                destination.Type = result; instruction.OpCode = OpCode.Convert; instruction.SetOperands(destination, result, component);
                context.Rewrote(instruction); changed = true;
            }
            // Finish whole-frame copy recognition before exposing individual reference
            // lanes. A native MOV Xd, Xn of a by-value aggregate lane captures its
            // reference field, not a second copy of the complete managed struct.
            var referenceLanes = new Dictionary<int, LocalVariable>();
            LocalVariable? ReferenceLane(int offset, bool allowIntegral = false)
            {
                if (referenceLanes.TryGetValue(offset, out var known)) return known;
                if (Leaf(type, offset, 8, []) is not { } path
                    || !(ManagedReference(path[^1].Field.FieldType)
                        || allowIntegral && path[^1].Field.FieldType.FullName is "System.Int64" or "System.UInt64")) return null;
                var holder = Capture();
                foreach (var part in path)
                {
                    var fieldType = part.Field.FieldType;
                    var member = new LocalVariable("incomingReference", new Register(null, $"INCOMING_REFERENCE_{method.Locals.Count}"), fieldType);
                    method.Locals.Add(member);
                    prelude.Add(new Instruction(-1, OpCode.Move, member, new FieldReference(part.Field, holder, (int)part.Offset))
                        { Address = method.UnderlyingPointer, AggregateStoreSize = fieldType.IsValueType ? TypeSizes.UnboxedSize(fieldType, 8) : 0 });
                    holder = member;
                }
                referenceLanes[offset] = holder;
                return holder;
            }
            // Collect origins first: rewriting one alias must not invalidate the
            // source proof of a later alias in the same chain.
            var referenceCopies = context.Cfg.Instructions.Where(i => i is
                    { OpCode: OpCode.Move, IntegerMoveWidth: 64, MemoryAccessSize: 0, NativeMemoryAccess: null,
                        Operands: [LocalVariable, _] })
                .Select(i => (Instruction: i, Lane: Source(i.Operands[1], i, [])))
                .Where(x => x.Lane is { Available: 8 }).ToList();
            foreach (var (copy, lane) in referenceCopies)
                if (ReferenceLane(lane!.Offset) is { } reference)
                {
                    ((LocalVariable)copy.Destination!).Type = reference.Type;
                    copy.SetOperand(1, reference); context.Rewrote(copy); changed = true;
                }
            if (high != null && !context.Definitions.ContainsKey(high) && !context.MultiplyDefined.Contains(high)
                && context.Cfg.Instructions.Any(i => MatchContext.ReadLocals(i).Contains(high))
                && ReferenceLane(8, allowIntegral: true) is { } upperReference)
            {
                high.Type = upperReference.Type;
                prelude.Add(new(-1, OpCode.Move, high, upperReference) { Address = method.UnderlyingPointer });
                changed = true;
            }
            // The second incoming X register is not a separate managed parameter.
            // Preserve all its integral fields, including values used without a
            // scalar selection (copying or forwarding a complete eight-byte lane).
            if (size == 16 && high != null && !context.Definitions.ContainsKey(high)
                && !context.MultiplyDefined.Contains(high)
                && context.Cfg.Instructions.Any(i => MatchContext.ReadLocals(i).Contains(high))
                && IntegerPairArgumentRecovery.Layout(type) is { } integralLayout
                && integralLayout.Count(f => f.Offset >= 8) > 1
                && PackedIntegralLoadRecovery.TryCapture(method, Capture(), 8, 8, method.UnderlyingPointer,
                    out var upperBits, out var upperSteps))
            {
                high.Type = method.AppContext.SystemTypes.SystemUInt64Type;
                prelude.AddRange(upperSteps);
                prelude.Add(new(-1, OpCode.Move, high, upperBits!) { Address = method.UnderlyingPointer });
                changed = true;
            }
        }
        if (prelude.Count != 0)
        {
            var graph = context.Cfg;
            var block = new Block { ID = graph.Blocks.Max(b => b.ID) + 1, BlockType = BlockType.Fall,
                Instructions = prelude, Predecessors = [graph.EntryBlock], Successors = [.. graph.EntryBlock.Successors] };
            foreach (var next in block.Successors) next.Predecessors[next.Predecessors.IndexOf(graph.EntryBlock)] = block;
            graph.EntryBlock.Successors = [block];
            graph.Blocks.Insert(graph.Blocks.FindIndex(b => b != graph.EntryBlock && b != graph.ExitBlock), block);
            method.DominatorInfo = new DominatorInfo(graph);
        }
        return changed;
    }

    private static bool Ordinary(Instruction instruction, int size) => instruction.NativeMemoryAccess is { Ordered: false, Floating: false } native
        && native.ByteCount == size;

    private static bool ValidLayout(TypeAnalysisContext type, int depth)
    {
        if (depth >= 8 || (type.Attributes & TypeAttributes.LayoutMask) == TypeAttributes.ExplicitLayout
            || type.HasAnyGenericParameters() || type is GenericInstanceTypeAnalysisContext { GenericType.Definition.SpecifiedPackingSize: > 0 }) return false;
        if (ScalarMemoryRecovery.IsScalar(type) || !type.IsValueType) return true;
        var fields = GenericInstanceFieldLayout.Layout(type, 8).OrderBy(f => f.Offset).ToArray();
        var definition = type is GenericInstanceTypeAnalysisContext generic ? generic.GenericType : type;
        if (fields.Length == 0 || fields.Length != definition.Fields.Count(f => !f.IsStatic)) return false;
        long end = 0; var total = TypeSizes.UnboxedSize(type, 8);
        foreach (var field in fields)
        {
            var size = TypeSizes.SizeAndAlignment(field.Type, 8)?.Size ?? 0;
            if (field.Offset < end || size <= 0 || field.Offset + size > total || !ValidLayout(field.Type, depth + 1)) return false;
            end = field.Offset + size;
        }
        return true;
    }

    private static List<(FieldAnalysisContext Field, long Offset)>? Leaf(TypeAnalysisContext type, long offset, int width,
        List<(FieldAnalysisContext Field, long Offset)> path)
    {
        foreach (var field in GenericInstanceFieldLayout.Layout(type, 8))
        {
            var size = TypeSizes.SizeAndAlignment(field.Type, 8)?.Size ?? 0;
            if (offset < field.Offset || width > size - (offset - field.Offset)) continue;
            var next = new List<(FieldAnalysisContext, long)>(path) { (field.Field, field.Offset) };
            if (offset == field.Offset && width == size && (ScalarMemoryRecovery.IsScalar(field.Type) || ManagedReference(field.Type))) return next;
            if (field.Type.IsValueType && !ScalarMemoryRecovery.IsScalar(field.Type)) return Leaf(field.Type, offset - field.Offset, width, next);
        }
        return null;
    }

    private static bool ManagedReference(TypeAnalysisContext type) => !type.IsValueType
        && type is not (ByRefTypeAnalysisContext or PointerTypeAnalysisContext or GenericParameterTypeAnalysisContext
            or RuntimeClassTypeAnalysisContext or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext or StaticFieldStorageTypeAnalysisContext);
}
