using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Utils;

/// <summary>A reference captured before a protected operation, and reloaded through private frame addresses.</summary>
internal sealed record PrivateFrameReferenceCapture(LocalVariable Storage, Instruction Capture);
/// <summary>An externally proved bounded frame-address consumer, such as Monitor.Enter's one-byte lockTaken.</summary>
internal sealed record PrivateFrameAddressUse(Instruction Consumer, LocalVariable Storage, int Width);

/// <summary>
/// Prove a saved object-cell identity without propagating frame memory optimistically across calls.
/// Only exact managed byrefs, full-width copies and zero-offset reference loads are admitted.
/// This does not rewrite instructions, prove an EH region, or make native pointers GC-safe.
/// </summary>
internal static class PrivateFrameReferenceProof
{
    internal static PrivateFrameReferenceCapture? Find(MethodAnalysisContext method, Instruction enter,
        Instruction cleanup, Instruction consumer, LocalVariable value, PrivateFrameAddressUse? boundedUse = null)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary.PointerSizeBytes != 8)
            return null;
        var instructions = graph.Blocks.SelectMany(b => b.Instructions).ToArray();
        // The native EH matcher already bounds a candidate's body. Keep this helper bounded when used independently too.
        if (instructions.Length > 4096 || instructions.Distinct().Count() != instructions.Length) return null;
        if (instructions.SelectMany(i => i.Operands.SelectMany(OperandLocals.Read))
            .Any(l => l.ReferenceTypeResolution is { HasConflict: true } or { PendingSource: true })) return null;
        var context = new MatchContext(method);
        if (!context.HomeBlock.ContainsKey(enter) || !context.HomeBlock.ContainsKey(cleanup)
            || !context.HomeBlock.ContainsKey(consumer) || !context.Dominates(cleanup, consumer)) return null;
        var definitions = new Dictionary<LocalVariable, Instruction>();
        var multiple = new HashSet<LocalVariable>();
        foreach (var instruction in instructions)
            if (instruction.Destination is LocalVariable local && !definitions.TryAdd(local, instruction)) multiple.Add(local);

        var chain = new HashSet<LocalVariable>();
        var read = Definition(value);
        // The final object may itself be copied, but every cleanup dependency must already
        // exist before Enter or be definitely assigned from the cleanup entry itself.
        var at = consumer;
        while (read is { OpCode: OpCode.Move, Operands: [LocalVariable destination, LocalVariable source] })
        {
            if (!chain.Add(destination) || chain.Count > 64 || !Reference(destination.Type)
                || !Reference(source.Type) || !AssignableReference(source.Type!, destination.Type!)
                || !FullCopy(read) || !Available(read, at)) return null;
            at = read; read = Definition(source);
        }
        if (read is not { OpCode: OpCode.Move, Operands: [LocalVariable result, MemoryOperand memory] }
            || !Reference(result.Type) || !FullRead(read) || !Available(read, at)
            || memory is not { Base: LocalVariable pointer, Index: null, Addend: 0, Scale: 0 }) return null;
        at = read;
        var aliases = new HashSet<LocalVariable>();
        LocalVariable? storage = null;
        while (aliases.Count < 64 && aliases.Add(pointer))
        {
            if (pointer.Type is not ByRefTypeAnalysisContext byref || !Reference(byref.ElementType)
                || Definition(pointer) is not { OpCode: OpCode.Move, Operands: [_, var source] } definition
                || !FullCopy(definition) || !Available(definition, at)) return null;
            if (source is AddressOf { Target: LocalVariable root })
            {
                if (!Reference(root.Type) || !MethodIdentity.SameType(root.Type, byref.ElementType)
                    || root.IsThis || root.IsReturn || method.ParameterLocals.Contains(root)
                    || FrameSlots.OffsetOf(root) == null) return null;
                storage = root;
                break;
            }
            if (source is not LocalVariable previous || previous.Type is not ByRefTypeAnalysisContext previousType
                || !MethodIdentity.SameType(byref.ElementType, previousType.ElementType)) return null;
            pointer = previous; at = definition;
        }
        if (storage == null || !AssignableReference(storage.Type!, result.Type!)
            || Definition(storage) is not { OpCode: OpCode.Move, Operands.Count: 2 } capture
            || !FullCopy(capture) || !BeforeEnter(capture)
            || SourceType(capture.Operands[1]) is not { } capturedType || !Reference(capturedType)
            || !AssignableReference(capturedType, storage.Type!)) return null;

        // Close the entire address-use web, including copies not needed by this consumer.
        // A pointer saved in another frame local is not an escape. Passing that pointer,
        // storing it in external memory, taking its address, arithmetic or phi use is.
        var pending = new Queue<LocalVariable>(aliases);
        var checkedAliases = new HashSet<LocalVariable>();
        foreach (var instruction in instructions)
        {
            if (!instruction.Operands.Any(o => Addresses(o, storage))) continue;
            if (instruction is not { OpCode: OpCode.Move, Operands: [LocalVariable alias, AddressOf { Target: LocalVariable target }] }
                || !ReferenceEquals(target, storage) || !AdmitAlias(alias, instruction)) return null;
        }
        while (pending.TryDequeue(out var alias))
        {
            if (!checkedAliases.Add(alias)) continue;
            if (checkedAliases.Count > 64) return null;
            foreach (var instruction in instructions)
            {
                if (ReferenceEquals(Definition(alias), instruction)) continue;
                if (!instruction.Operands.Any(o => OperandLocals.Read(o).Contains(alias))) continue;
                if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable copied, LocalVariable source] }
                    && ReferenceEquals(source, alias) && AdmitAlias(copied, instruction)) continue;
                if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable loaded, MemoryOperand access] }
                    && access is { Index: null, Addend: 0, Scale: 0 } && ReferenceEquals(access.Base, alias)
                    && Reference(loaded.Type) && AssignableReference(storage.Type!, loaded.Type!)
                    && FullRead(instruction) && context.Dominates(Definition(alias)!, instruction)
                    && context.Dominates(capture, instruction)) continue;
                return null;
            }
        }

        var owned = aliases.Append(storage).ToHashSet();
        var ranges = owned.Where(l => FrameSlots.OffsetOf(l) != null)
            .Select(l => (Local: l, Start: FrameSlots.OffsetOf(l)!.Value)).ToArray();
        if (ranges.Any(r => r.Start > long.MaxValue - 8)) return null;
        for (var i = 0; i < ranges.Length; i++)
        for (var j = i + 1; j < ranges.Length; j++)
            if (Overlap(ranges[i].Start, 8, ranges[j].Start, 8)) return null;
        if (boundedUse != null && (boundedUse.Width <= 0 || boundedUse.Storage.Type is not { } boundedType
            || FrameSlots.OffsetOf(boundedUse.Storage) is not { } boundedStart
            || boundedStart > long.MaxValue - boundedUse.Width
            || TypeSizes.SizeAndAlignment(boundedType, 8)?.Size != boundedUse.Width
            || ranges.Any(r => Overlap(boundedStart, boundedUse.Width, r.Start, 8)))) return null;

        foreach (var instruction in instructions)
        {
            // Another frame cell's address can be advanced into this cell or passed to an
            // unbounded consumer. Disjoint declared types do not prove those accesses safe.
            foreach (var operand in instruction.Operands)
            foreach (var address in FrameAddresses(operand))
            {
                if (address.Target is LocalVariable root && ReferenceEquals(root, storage)) continue;
                if (boundedUse != null && ReferenceEquals(instruction, boundedUse.Consumer)
                    && ReferenceEquals(operand, address) && ReferenceEquals(address.Target, boundedUse.Storage)) continue;
                return null;
            }
            // A resolved managed call cannot reach private stack cells without an escaped
            // byref. Unknown raw effects do not have that contract and are not ignored.
            if (instruction.OpCode is OpCode.Invalid or OpCode.NotImplemented or OpCode.Interrupt
                or OpCode.IndirectCall or OpCode.IndirectJump or OpCode.WriteMemory or OpCode.WriteLocal
                || instruction.OpCode == OpCode.Move && instruction.Operands[0] is MemoryOperand or StackOffset
                || instruction.IsCall && (!instruction.HasSignatureArguments
                    || instruction.Operands[0] is not MethodAnalysisContext target
                    || target.DeclaringType?.FullName == IlGenerator.HelpersFullName)) return null;
            foreach (var local in instruction.Operands.SelectMany(OperandLocals.Read).Distinct())
            {
                if (owned.Contains(local) || FrameSlots.OffsetOf(local) is not { } start) continue;
                // Same physical offset is not the same SSA storage lifetime. Never merge it
                // with the captured slot; reject a competing view, including partial writes.
                var width = local.Type == null ? null : TypeSizes.SizeAndAlignment(local.Type, 8)?.Size;
                // Native access size wins over the local's inferred view for a write.
                // A Byte-typed destination can still represent an eight-byte store.
                if (ReferenceEquals(instruction.Destination, local))
                    width = Math.Max(width ?? 0, Math.Max(instruction.MemoryAccessSize,
                        Math.Max(instruction.NativeMemoryAccess?.ByteCount ?? 0, instruction.AggregateStoreSize)));
                if (width is not > 0 || start > long.MaxValue - width.Value
                    || ranges.Any(r => Overlap(start, width.Value, r.Start, 8))) return null;
            }
            if (instruction.ImplicitDefinition is { } implicitDefinition)
            {
                if (owned.Any(l => l.Register.Name == implicitDefinition.Name && l.Register.Number == implicitDefinition.Number)) return null;
                if (FrameSlots.OffsetOf(implicitDefinition) is { } implicitStart
                    && ranges.Any(r => implicitStart > long.MaxValue - 8 || Overlap(implicitStart, 8, r.Start, 8))) return null;
            }
            if (instruction.AggregateFrameDefinitions != null)
                foreach (var definition in instruction.AggregateFrameDefinitions)
                {
                    if (owned.Any(l => l.Register.Name == definition.Name && l.Register.Number == definition.Number)) return null;
                    if (FrameSlots.OffsetOf(definition) is { } start)
                    {
                        var width = instruction.AggregateStoreSize > 0 ? instruction.AggregateStoreSize : 8;
                        if (start > long.MaxValue - width || ranges.Any(r => Overlap(start, width, r.Start, 8))) return null;
                    }
                }
        }
        return new(storage, capture);

        Instruction? Definition(LocalVariable local) => !multiple.Contains(local) && definitions.TryGetValue(local, out var definition)
            ? definition : null;
        bool BeforeEnter(Instruction instruction) => context.HomeBlock[instruction] == context.HomeBlock[enter]
            && context.HomeBlock[enter].Instructions.IndexOf(instruction) < context.HomeBlock[enter].Instructions.IndexOf(enter);
        bool Available(Instruction definition, Instruction use) => context.Dominates(definition, use)
            && (BeforeEnter(definition) || context.Dominates(cleanup, definition));
        bool AdmitAlias(LocalVariable alias, Instruction definition)
        {
            if (alias.Type is not ByRefTypeAnalysisContext byref || !MethodIdentity.SameType(byref.ElementType, storage.Type)
                || alias.IsThis || method.ParameterLocals.Contains(alias) || !ReferenceEquals(Definition(alias), definition)
                || !FullCopy(definition)) return false;
            if (definition.Operands[1] is LocalVariable source
                && (Definition(source) is not { } previous || !context.Dominates(previous, definition))) return false;
            if (aliases.Add(alias)) pending.Enqueue(alias);
            return true;
        }
    }

    private static bool Reference(TypeAnalysisContext? type) => ReferenceTypeConstraints.IsReference(type);
    private static bool AssignableReference(TypeAnalysisContext from, TypeAnalysisContext to)
        => MethodIdentity.SameType(from, to) || to.FullName == "System.Object";
    private static TypeAnalysisContext? SourceType(IOperand operand) => operand switch
    {
        LocalVariable local => local.Type,
        FieldReference field => field.Field.FieldType,
        _ => null
    };
    private static bool FullCopy(Instruction instruction) => FrameAddressCanonicalization.FullWidthMove(instruction, 8)
        && instruction.IntegerArithmeticWidth == 0 && instruction.IntegerShiftWidth == 0
        && instruction.IntegerComparisonWidth == 0 && instruction.FloatingArithmeticWidth == 0
        && !instruction.PreserveAggregateLanes && instruction.AggregateFrameDefinitions is not { Count: > 0 }
        && instruction.IntegerAggregateLowLaneType == null && instruction.IntegerAggregateReturnCall == null;
    private static bool FullRead(Instruction instruction) => FullCopy(instruction)
        && instruction.MemoryAccessSize == 8
        && instruction.NativeMemoryAccess is { ByteCount: 8, RegisterWidth: 64, Signed: false, Floating: false, Ordered: false };
    private static bool Overlap(long a, long aw, long b, long bw) => a < b + bw && b < a + aw;
    private static IEnumerable<AddressOf> FrameAddresses(IOperand operand)
    {
        switch (operand)
        {
            case AddressOf address:
                if (address.Target is Register register && FrameSlots.OffsetOf(register) != null
                    || OperandLocals.Read(address.Target).Any(l => FrameSlots.OffsetOf(l) != null)) yield return address;
                foreach (var nested in FrameAddresses(address.Target)) yield return nested;
                break;
            case MemoryOperand memory:
                if (memory.Base != null) foreach (var nested in FrameAddresses(memory.Base)) yield return nested;
                if (memory.Index != null) foreach (var nested in FrameAddresses(memory.Index)) yield return nested;
                break;
            case ArrayAccess array:
                foreach (var nested in FrameAddresses(array.Index)) yield return nested;
                break;
        }
    }
    private static bool Addresses(IOperand operand, LocalVariable storage) => operand switch
    {
        AddressOf address => OperandLocals.Read(address.Target).Contains(storage),
        MemoryOperand memory => memory.Base != null && Addresses(memory.Base, storage)
            || memory.Index != null && Addresses(memory.Index, storage),
        ArrayAccess array => Addresses(array.Index, storage),
        _ => false
    };
}
