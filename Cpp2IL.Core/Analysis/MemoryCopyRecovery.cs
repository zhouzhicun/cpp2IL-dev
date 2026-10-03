using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// A struct assignment that the compiler could not do in registers becomes <c>memcpy(&amp;dst, &amp;src, n)</c>.
/// Both sides are addresses of things the analysis already names (a local, a field, a struct field of a local
/// reached through <c>&amp;local + offset</c>), so the call is the plain assignment <c>dst = src</c> - which is what
/// IL wants and what types the destination. A side that is only a raw pointer becomes a dereference of it, and a
/// destination whose stale slot type does not match the copied size takes the source's type.
/// </summary>
public static class MemoryCopyRecovery
{
    private static readonly HashSet<string> CopyImports = ["memcpy", "memmove", "__memcpy_chk"];

    // CPP2IL_LEGACY_MEMCPY=1 keeps only the original both-sides-named form, for A/B comparison
    private static readonly bool Legacy = System.Environment.GetEnvironmentVariable("CPP2IL_LEGACY_MEMCPY") == "1";

    // Coalescing can finally identify a byref-written frame cell after the SSA copy passes
    // have finished. This final review deliberately does not replay their pointer or
    // reaching-definition fallbacks on a graph whose locals now have multiple definitions.
    internal static bool RunFinalTypedCopies(MethodAnalysisContext method)
    {
        if (Legacy) return false;
        var cfg = method.ControlFlowGraph!;
        var calls = cfg.Instructions.Where(i => StructRegionCopyRecovery.IsCopy(i, method)).ToArray();
        if (calls.Length == 0) return false;
        var changed = false;
        var pointerSize = method.AppContext.Binary.PointerSizeBytes;
        var detector = new ArrayAddressDetector(cfg, pointerSize);
        MatchContext? context = null;
        foreach (var call in calls)
        {
            if (call.OpCode == OpCode.Call && call.Operands.ElementAtOrDefault(1) is not LocalVariable
                || call.ImplicitDefinition != null || call.AggregateStoreSize != 0
                || call.AggregateFrameDefinitions is { Count: > 0 } || call.NativeMemoryLane != null
                || call.NativeMemoryAccess != null || call.MemoryAccessSize != 0) continue;
            var first = call.OpCode == OpCode.CallVoid ? 1 : 2;
            if (call.Operands.Count <= first + 2 || call.Operands[first + 2] is not Immediate { Value: > 0 and <= 4096 } count)
                continue;
            var size = checked((int)count.Value);
            var import = call.NativePrototype?.Name ?? (call.Operands[0] is Immediate target
                ? Arm64ImportResolver.GetImportName(method.AppContext, target.UnsignedValue) : null);
            if (!StructRegionCopyRecovery.CapacityAllows(call, import!, size, o => o)) continue;
            context ??= new MatchContext(method);
            // A live returned native pointer needs its own address/ABI proof. Keep that
            // call intact rather than manufacture an untyped managed pointer here.
            if (call.Destination is LocalVariable returned && context.DistinctReaders(returned).Any()) continue;
            var source = NamedTarget(call.Operands[first + 1], call, size);
            var destination = NamedTarget(call.Operands[first], call, size);
            if (source == null || destination == null || TypeOf(source) is not { } type
                || !Complete(type, size) || !UnifiedFrame(source, type, size)) continue;
            var destinationType = TypeOf(destination);
            if (destinationType == null || destinationType.FullName == "System.Object")
            {
                if (destination is not LocalVariable slot || FrameSlots.OffsetOf(slot) == null
                    || !UnifiedFrame(slot, type, size) || !ClosedFrameUses(slot, type, size)) continue;
                // The whole copy and every surviving storage consumer agree on this
                // one complete value. No smaller write or escaped alias was accepted.
                slot.Type = type;
            }
            else if (!Complete(destinationType, size) || !Inference.ReferenceTypeConstraints.Same(destinationType, type)
                     || !UnifiedFrame(destination, type, size)) continue;
            call.OpCode = OpCode.Move;
            call.SetOperands(destination, source);
            if (destination is LocalVariable frame && FrameSlots.OffsetOf(frame) != null)
            { call.MemoryAccessSize = size; call.AggregateStoreSize = size; }
            // Keep the original Instruction, Address and native evidence at the copy site.
            changed = true; context = null;
        }
        return changed;

        bool Complete(TypeAnalysisContext type, long size, int depth = 0, bool referenceFree = false)
        {
            if (depth > 8 || !type.IsValueType || type is GenericParameterTypeAnalysisContext or ByRefTypeAnalysisContext or PointerTypeAnalysisContext
                || type.HasAnyGenericParameters() || type is not GenericInstanceTypeAnalysisContext && type.GenericParameters.Count != 0)
                return false;
            if (type.FullName is "System.Boolean" or "System.Byte" or "System.SByte" or "System.Char" or "System.Int16" or "System.UInt16"
                or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" or "System.Single" or "System.Double" or "System.IntPtr" or "System.UIntPtr")
                return TypeSizes.SizeAndAlignment(type, pointerSize)?.Size == size;
            var definition = type is GenericInstanceTypeAnalysisContext instance ? instance.GenericType : type;
            var explicitLayout = (definition.Attributes & TypeAttributes.LayoutMask) == TypeAttributes.ExplicitLayout;
            if (explicitLayout && type is GenericInstanceTypeAnalysisContext
                || definition.Definition is { PackingSize: > 0 } or { SpecifiedPackingSize: > 0 } or { ClassSizeIsDefault: false }) return false;
            var layout = TypeMemoryLayoutIndex.GetOrCreate(method.AppContext).GetLayout(type, pointerSize);
            if (layout.InstanceSize != size || layout.InstanceFields.Count == 0
                || layout.InstanceFields.Count != definition.Fields.Count(f => !f.IsStatic && (f.Attributes & FieldAttributes.Literal) == 0)) return false;
            long end = 0, alignment = 1;
            foreach (var field in layout.InstanceFields)
            {
                if (field.Offset is not { } offset || field.Size is not > 0 || field.Alignment is not > 0
                    || field.FieldType.HasAnyGenericParameters() || field.FieldType is ByRefTypeAnalysisContext
                    || (referenceFree || explicitLayout) && !field.FieldType.IsValueType
                    || field.FieldType.IsValueType && !Complete(field.FieldType, field.Size.Value, depth + 1, referenceFree || explicitLayout)) return false;
                if (explicitLayout)
                {
                    if (offset != field.Field.Offset || offset < 0 || offset % field.Alignment.Value != 0 || offset > size - field.Size.Value)
                        return false;
                    continue;
                }
                var aligned = (end + field.Alignment.Value - 1) / field.Alignment.Value * field.Alignment.Value;
                if (offset != aligned || offset > size - field.Size.Value) return false;
                end = offset + field.Size.Value; alignment = Math.Max(alignment, field.Alignment.Value);
            }
            // Reuse the existing native explicit-layout proof: every byte is covered,
            // overlaps are naturally aligned, and the exact total extent is known.
            // The copy remains one same-type value; it never selects one union field.
            return explicitLayout ? TypeSizes.SizeAndAlignment(type, pointerSize)?.Size == size
                : (end + alignment - 1) / alignment * alignment == size;
        }

        static TypeAnalysisContext? TypeOf(IOperand value) => value switch
        {
            LocalVariable local => local.Type,
            FieldReference field => field.Field.FieldType,
            ArrayAccess { Array.Type: SzArrayTypeAnalysisContext array } => array.ElementType,
            _ => null
        };

        IOperand? NamedTarget(IOperand address, Instruction at, int size)
        {
            if (address is AddressOf { Target: LocalVariable or ArrayAccess } named) return named.Target;
            // The existing probe keeps the actual array/index snapshot and proves the
            // native pointer width and metadata stride. Only a whole constant element
            // is accepted; no raw-pointer or first-field size guess is used.
            if (address is LocalVariable pointer && detector.Probe(new MemoryOperand(pointer), at)
                is { FieldOffset: 0, ElementDelta: 0, Index: Immediate index } element
                && element.ElementSize == size && index.Value is >= 0 and <= int.MaxValue
                && Complete(element.ElementType, size)) return new ArrayAccess(element.Array, index);
            return null;
        }

        bool UnifiedFrame(IOperand target, TypeAnalysisContext type, int size)
        {
            // An interior field needs a separate region/owner proof. Do not let it
            // bypass the whole-cell alias check merely because it is not a local.
            if (target is FieldReference field && (FrameSlots.OffsetOf(field.Local) != null
                || field.Local.Type is null or ByRefTypeAnalysisContext or PointerTypeAnalysisContext)) return false;
            if (target is not LocalVariable owner || FrameSlots.OffsetOf(owner) is not { } start) return true;
            if (start is <= -0x8000 or >= 0x8000 || start + size > 0x8000) return false;
            foreach (var instruction in cfg.Instructions)
            {
                if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable writtenValue, var writtenSource] }
                    && ReferenceEquals(writtenValue, owner)
                    && (!WholeMove(instruction, size)
                        || !(TypeOf(writtenSource) is { } sourceType && Inference.ReferenceTypeConstraints.Same(type, sourceType)
                            || writtenSource is Immediate { Value: 0 } && instruction.AggregateStoreSize == size))) return false;
                // Destination omits FieldReference operands. Inspect the actual
                // assignment position, including native call return storage.
                var writtenOperand = instruction.OpCode is OpCode.Call or OpCode.IndirectCall
                    ? instruction.Operands.ElementAtOrDefault(1)
                    : instruction.OpCode is OpCode.Nop or OpCode.CallVoid or OpCode.Return or OpCode.Jump
                        or OpCode.ConditionalJump or OpCode.IndirectJump or OpCode.Throw or OpCode.NativeTrap
                        ? null : instruction.Operands.FirstOrDefault();
                if (writtenOperand is FieldReference writtenField && ReferenceEquals(writtenField.Local, owner))
                {
                    var member = GenericInstanceFieldLayout.Layout(type, pointerSize)
                        .FirstOrDefault(f => f.Offset == writtenField.Offset && ReferenceEquals(f.Field, writtenField.Field));
                    // Generic layout snapshots may wrap the same declared member. Its
                    // declaring type/name and instantiated field type must still agree.
                    if (member.Field == null) member = GenericInstanceFieldLayout.Layout(type, pointerSize).FirstOrDefault(f =>
                        f.Offset == writtenField.Offset && f.Field.Name == writtenField.Field.Name
                        && Inference.ReferenceTypeConstraints.Same(f.Field.DeclaringType, writtenField.Field.DeclaringType)
                        && Inference.ReferenceTypeConstraints.Same(f.Type, writtenField.Field.FieldType));
                    if (instruction.OpCode != OpCode.Move || member.Field == null || TypeSizes.SizeAndAlignment(member.Type, pointerSize)?.Size is not { } memberSize
                        || memberSize > int.MaxValue || !WholeMove(instruction, (int)memberSize)) return false;
                }
            foreach (var operand in instruction.Operands)
            {
                if (operand is AddressOf { Target: FieldReference addressed } && ReferenceEquals(addressed.Local, owner)
                    || operand is MemoryOperand memory && Mentioned(memory).Contains(owner)) return false;
                if (operand is AddressOf { Target: LocalVariable taken } && ReferenceEquals(taken, owner))
                {
                    if (StructRegionCopyRecovery.IsCopy(instruction, method))
                    {
                        var first = instruction.OpCode == OpCode.CallVoid ? 1 : 2;
                        if (instruction.Operands.Count <= first + 2 || instruction.Operands[first + 2] is not Immediate length || length.Value != size)
                            return false;
                        if (instruction.Operands[first] is AddressOf { Target: LocalVariable written } && ReferenceEquals(written, owner)
                            && (NamedTarget(instruction.Operands[first + 1], instruction, size) is not { } peer
                                || TypeOf(peer) is not { } peerType || !Inference.ReferenceTypeConstraints.Same(type, peerType))) return false;
                    }
                    else if (!NamedCallUse(instruction, owner, type)) return false;
                }
            foreach (var local in Mentioned(operand))
            {
                if (ReferenceEquals(local, owner) || FrameSlots.OffsetOf(local) is not { } offset) continue;
                var knownExtent = local.Type == null ? 0 : TypeSizes.SizeAndAlignment(local.Type, pointerSize)?.Size ?? 0;
                var width = Math.Max(Math.Max(1, knownExtent), Math.Max(instruction.MemoryAccessSize, instruction.AggregateStoreSize));
                width = Math.Max(width, instruction.NativeMemoryAccess?.ByteCount ?? 0);
                var direct = operand is AddressOf address ? address.Target : operand;
                if (direct is FieldReference referenced && ReferenceEquals(referenced.Local, local))
                {
                    var fieldSize = TypeSizes.SizeAndAlignment(referenced.Field.FieldType, pointerSize)?.Size;
                    if (referenced.Offset < 0 || fieldSize == null) return false;
                    width = Math.Max(width, referenced.Offset + fieldSize.Value);
                }
                if (operand is AddressOf { Target: LocalVariable } && StructRegionCopyRecovery.IsCopy(instruction, method))
                {
                    var first = instruction.OpCode == OpCode.CallVoid ? 1 : 2;
                    if (instruction.Operands.ElementAtOrDefault(first + 2) is not Immediate { Value: > 0 and <= 4096 } copyExtent) return false;
                    width = Math.Max(width, copyExtent.Value);
                }
                if (offset < start + size && offset + width > start) return false;
            }
            }
            }
            return true;
        }

        bool NamedCallUse(Instruction instruction, LocalVariable slot, TypeAnalysisContext type)
        {
            if (!instruction.HasSignatureArguments || !instruction.IsCall || instruction.Operands[0] is not MethodAnalysisContext callee)
                return false;
            var first = instruction.OpCode == OpCode.CallVoid ? 1 : 2;
            for (var p = 0; p < instruction.Operands.Count; p++)
            {
                if (!Mentioned(instruction.Operands[p]).Contains(slot)) continue;
                var parameter = p - first - (callee.IsStatic ? 0 : 1);
                if (parameter < 0 || parameter >= callee.Parameters.Count
                    || instruction.Operands[p] is not AddressOf { Target: LocalVariable actual } || !ReferenceEquals(actual, slot)) return false;
                var expected = callee.Parameters[parameter].ParameterType;
                if (expected is ByRefTypeAnalysisContext reference) expected = reference.ElementType;
                if (!Inference.ReferenceTypeConstraints.Same(expected, type)) return false;
            }
            return true;
        }

        bool ClosedFrameUses(LocalVariable slot, TypeAnalysisContext type, int size)
        {
            foreach (var instruction in cfg.Instructions)
            {
                if (!instruction.Operands.Any(o => Mentioned(o).Contains(slot))) continue;
                if (StructRegionCopyRecovery.IsCopy(instruction, method))
                {
                    var first = instruction.OpCode == OpCode.CallVoid ? 1 : 2;
                    if (instruction.Operands.Count <= first + 2 || instruction.Operands[first + 2] is not Immediate length || length.Value != size)
                        return false;
                    for (var p = 0; p < instruction.Operands.Count; p++)
                        if (Mentioned(instruction.Operands[p]).Contains(slot)
                            && (p != first && p != first + 1 || instruction.Operands[p] is not AddressOf { Target: LocalVariable actual }
                                || !ReferenceEquals(actual, slot))) return false;
                    var other = instruction.Operands[first] is AddressOf { Target: LocalVariable written } && ReferenceEquals(written, slot)
                        ? first + 1 : first;
                    if (NamedTarget(instruction.Operands[other], instruction, size) is not { } peer) return false;
                    var peerType = TypeOf(peer);
                    if (peerType is { FullName: not "System.Object" } && !Inference.ReferenceTypeConstraints.Same(peerType, type)) return false;
                    // Unknown private destination storage can be checked when its own
                    // copy is visited. An unknown source cannot initialize this value.
                    if ((peerType == null || peerType.FullName == "System.Object") && (other == first + 1
                        || peer is not LocalVariable otherSlot || FrameSlots.OffsetOf(otherSlot) == null)) return false;
                    continue;
                }
                if (NamedCallUse(instruction, slot, type)) continue;
                if (instruction is { OpCode: OpCode.Return, Operands: [LocalVariable value] } && ReferenceEquals(value, slot)
                    && Inference.ReferenceTypeConstraints.Same(method.ReturnType, type)) continue;
                // Accept only already complete value stores/reads. Partial native writes,
                // pointer arithmetic, field aliases and unknown call escapes stay native.
                if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable destination, var source] }
                    && WholeMove(instruction, size)
                    && (ReferenceEquals(destination, slot) && (TypeOf(source) is { } from && Inference.ReferenceTypeConstraints.Same(from, type)
                            || source is Immediate { Value: 0 } && instruction.AggregateStoreSize == size)
                        || ReferenceEquals(source, slot) && Inference.ReferenceTypeConstraints.Same(destination.Type, type))) continue;
                return false;
            }
            return true;
        }

        static bool WholeMove(Instruction instruction, int size) => instruction.NativeMemoryLane == null && instruction.NativeSimdOperation == null
            && instruction.ImplicitDefinition == null && instruction.AggregateFrameDefinitions is not { Count: > 0 }
            && instruction.ResolvedCallName == null && instruction.NativePrototype == null && instruction.PreResolvedMethod == null
            && instruction.IntegerAggregateLowLaneType == null && instruction.IntegerAggregateReturnCall == null
            && instruction.FloatingMoveWidth == 0 && instruction.IntegerToFloatBitMoveWidth == 0 && instruction.SimdMoveWidth == 0
            && (instruction.IntegerMoveWidth == 0 || instruction.IntegerMoveWidth == size * 8)
            && (instruction.MemoryAccessSize == 0 || instruction.MemoryAccessSize == size)
            && (instruction.AggregateStoreSize == 0 || instruction.AggregateStoreSize == size)
            && (instruction.NativeMemoryAccess == null || instruction.NativeMemoryAccess is { Ordered: false, Signed: false } native
                && native.ByteCount == size && native.RegisterWidth == size * 8);

        static IEnumerable<LocalVariable> Mentioned(IOperand value) => OperandLocals.Read(value);
    }

    /// <param name="late">After type resolution: the raw-pointer fallbacks are allowed, since a side that still has
    /// no named target by now never will. Early, an untyped &amp;slot + offset is left for the late run to name.</param>
    public static void Run(MethodAnalysisContext method, bool late = false)
    {
        if (!Legacy) StructRegionCopyRecovery.Run(method);
        // the address arguments are often still in the locals that a lea (or lea + add) defined
        var definitions = new Dictionary<LocalVariable, Instruction>();
        foreach (var instruction in method.ControlFlowGraph!.Instructions.ToArray())
        {
            if (instruction is { OpCode: OpCode.Move or OpCode.Add, Operands: [LocalVariable defined, ..] })
                definitions[defined] = instruction;
        }

        var pointerSize = method.AppContext.Binary.PointerSizeBytes;
        MatchContext? frameContext = null;

        foreach (var instruction in method.ControlFlowGraph!.Instructions.ToArray())
        {
            if (!instruction.IsCall && instruction.OpCode != OpCode.IndirectCall)
                continue;

            var import = instruction.NativePrototype?.Name ?? (instruction.Operands[0] is Immediate target
                ? Arm64ImportResolver.GetImportName(method.AppContext, target.UnsignedValue) : null);
            if (import == null || !CopyImports.Contains(import) && import != "memset")
                continue;

            var firstArg = instruction.OpCode == OpCode.CallVoid ? 1 : 2;
            if (firstArg + 1 >= instruction.Operands.Count)
                continue;

            var size = firstArg + 2 < instruction.Operands.Count && instruction.Operands[firstArg + 2] is Immediate { Value: > 0 } n ? n.Value : -1;
            if (!StructRegionCopyRecovery.CapacityAllows(instruction, import, size,
                o => StructRegionCopyRecovery.Resolve(o, instruction, frameContext ??= new MatchContext(method)))) continue;

            if (import == "memset")
            {
                // memset(&x, 0, n) zeroes a struct: x = default
                if (!Legacy && late && instruction.Operands[firstArg + 1] is Immediate { Value: 0 }
                    && size is > 0 and <= int.MaxValue)
                {
                    var address = instruction.Operands[firstArg];
                    var zeroed = Target(method, Resolve(method, address, definitions, pointerSize, size));
                    if (zeroed is not (LocalVariable { Type.IsValueType: true } or FieldReference { Field.FieldType.IsValueType: true })
                        || OperandSize(zeroed, pointerSize) != size)
                        zeroed = ConstructorInitializationTarget(method, instruction, address, size, frameContext ??= new MatchContext(method));
                    if (zeroed == null) continue;
                    var returned = instruction.Destination as LocalVariable;
                    PreserveReturnedAddress(instruction, returned, address);
                    instruction.OpCode = OpCode.Move;
                    instruction.SetOperands(zeroed, new Immediate(0));
                    if (zeroed is LocalVariable zeroedFrame && FrameSlots.OffsetOf(zeroedFrame) != null)
                    { instruction.MemoryAccessSize = checked((int)size); instruction.AggregateStoreSize = size; }
                    frameContext = null;
                }

                continue;
            }

            var destination = Target(method, Resolve(method, instruction.Operands[firstArg], definitions, pointerSize, size));
            var source = Target(method, Resolve(method, instruction.Operands[firstArg + 1], definitions, pointerSize, size));
            // Address aliases may have been created before a different SSA version wrote the same frame slot.
            // Use the complete value proved at this copy, rather than its stale pointer-origin local.
            if (!Legacy && StructRegionCopyRecovery.CurrentFrameValue(
                    StructRegionCopyRecovery.Resolve(instruction.Operands[firstArg + 1], instruction, frameContext ??= new MatchContext(method)),
                    size, instruction, frameContext) is { } currentFrameSource)
                source = currentFrameSource;

            if (!Legacy && late)
            {
                // one raw pointer side is fine as long as the other side names the type being copied
                destination ??= source != null ? Dereference(instruction.Operands[firstArg]) : null;
                source ??= destination != null ? Dereference(instruction.Operands[firstArg + 1]) : null;
            }

            if (destination == null || source == null)
                continue;

            // early, a plain local (an address whose struct slot is not typed yet) is not final: wait for the types
            if (!late && (destination is LocalVariable { Type: null } || source is LocalVariable { Type: null }))
                continue;

            if (!Legacy)
                RetypeDestination(destination, source, size, pointerSize);

            // A field at the first byte does not describe a larger memory range. Both named
            // operands must account for the complete native extent; raw pointers may borrow
            // that extent only from the other, fully known side.
            if (size <= 0 || OperandSize(destination, pointerSize) is { } destinationSize && destinationSize != size
                || OperandSize(source, pointerSize) is { } sourceSize && sourceSize != size
                || OperandSize(destination, pointerSize) == null && OperandSize(source, pointerSize) == null) continue;

            PreserveReturnedAddress(instruction, instruction.Destination as LocalVariable, instruction.Operands[firstArg]);
            instruction.OpCode = OpCode.Move;
            instruction.SetOperands(destination, source);
            if (destination is LocalVariable frame && FrameSlots.OffsetOf(frame) != null)
            {
                instruction.MemoryAccessSize = checked((int)size);
                instruction.AggregateStoreSize = size;
            }
            frameContext = null;
        }

        void PreserveReturnedAddress(Instruction call, LocalVariable? returned, IOperand address)
        {
            frameContext ??= new MatchContext(method);
            if (returned != null && frameContext.DistinctReaders(returned).Any())
                frameContext.InsertAfter(call, new Instruction(-1, OpCode.Move, returned, address) { Address = call.Address });
        }
    }

    // A frame slot can have held an unrelated, smaller value earlier. An immediately following
    // resolved value constructor supplies the exact storage type for its zero initialization.
    // Keep the old SSA value unchanged and initialize the same typed storage the constructor uses.
    private static LocalVariable? ConstructorInitializationTarget(MethodAnalysisContext method, Instruction clear,
        IOperand address, long size, MatchContext context)
    {
        if (StructRegionCopyRecovery.FrameAddress(StructRegionCopyRecovery.Resolve(address, clear, context)) is not { } start
            || clear.Destination is LocalVariable returned && context.DistinctReaders(returned).Any()) return null;
        var block = context.HomeBlock[clear];
        var next = block.Instructions.IndexOf(clear) + 1;
        var seen = new HashSet<Cpp2IL.Core.Graphs.Block>();
        while (seen.Add(block))
        {
            for (; next < block.Instructions.Count; next++)
            {
                var instruction = block.Instructions[next];
                if (instruction.OpCode == OpCode.Nop && instruction.ResolvedCallName == null && instruction.NativeMemoryAccess == null) continue;
                if (!instruction.HasSignatureArguments || instruction.OpCode != OpCode.CallVoid
                    || instruction.Operands is not [MethodAnalysisContext { Name: ".ctor", IsStatic: false, IsVoid: true,
                        DeclaringType: { IsValueType: true } type }, var receiver, ..]
                    || type.HasAnyGenericParameters() || type is not GenericInstanceTypeAnalysisContext && type.GenericParameters.Count != 0
                    || TypeSizes.UnboxedSize(type, method.AppContext.Binary.PointerSizeBytes) != size
                    || StructRegionCopyRecovery.Resolve(receiver, instruction, context) is not AddressOf { Target: LocalVariable slot }
                    || FrameSlots.OffsetOf(slot) != start || !ConstructorInitializationSummary.SameType(slot.Type, type)) return null;
                return slot;
            }
            if (block.Successors.Count != 1 || block.Successors[0].Predecessors.Count != 1) return null;
            block = block.Successors[0]; next = 0;
        }
        return null;
    }

    private static IOperand Resolve(MethodAnalysisContext method, IOperand operand, Dictionary<LocalVariable, Instruction> definitions, int pointerSize, long copySize = -1)
    {
        var visited = new HashSet<LocalVariable>();
        while (operand is LocalVariable local && visited.Add(local) && definitions.TryGetValue(local, out var definition))
        {
            switch (definition)
            {
                case { OpCode: OpCode.Move, Operands: [_, AddressOf or LocalVariable] } when StructRegionCopyRecovery.FullWidthPointerMove(definition):
                    operand = definition.Operands[1];
                    continue;
                case { OpCode: OpCode.Add, MemoryAccessSize: 0, NativeMemoryAccess: null,
                    IntegerArithmeticWidth: 0 or 64, Operands: [_, var baseOperand, Immediate { Value: >= 0 } offset] } when !Legacy:
                    // &local + offset addresses a field of that struct local; ptr + offset is memory at that pointer
                    var resolvedBase = Resolve(method, baseOperand, definitions, pointerSize, copySize);
                    if (resolvedBase is AddressOf { Target: LocalVariable structLocal })
                    {
                        // the slot version the address was taken from may be a different struct than the one the copy
                        // targets (a frame slot reused over the method), so the version whose field at that offset has
                        // the copied size is the owner; the copy size is threaded through the call's third argument
                        if (OwnerAtOffset(method, structLocal, offset.Value, copySize) is var (owner, field))
                            return new AddressOf(new FieldReference(field, owner, (int)offset.Value));

                        // not a field of that struct: another stack slot addressed off the frame base (the copy of a
                        // whole struct temporary), which is the slot local at that frame offset
                        if (FrameSlots.At(method, structLocal, offset.Value) is { } frameSlot)
                            return new AddressOf(frameSlot);
                    }
                    if (resolvedBase is LocalVariable pointer)
                        return new AddressOf(new MemoryOperand(pointer, null, offset.Value));
                    return operand;
                default:
                    return operand;
            }
        }

        return operand;
    }

    // The struct version of this frame slot whose field at the offset has the copied size: the given version first,
    // then every other SSA version of the same slot (same frame offset in the name)
    private static (LocalVariable Owner, FieldAnalysisContext Field)? OwnerAtOffset(MethodAnalysisContext method, LocalVariable structLocal, long offset, long copySize)
    {
        var pointerSize = method.AppContext.Binary.PointerSizeBytes;
        var candidates = new List<LocalVariable> { structLocal };
        var slotName = SlotName(structLocal);
        if (slotName != null)
        {
            foreach (var instruction in method.ControlFlowGraph!.Instructions)
                foreach (var operand in instruction.Operands)
                    if (OperandLocal(operand) is { } other && !candidates.Contains(other) && SlotName(other) == slotName)
                        candidates.Add(other);
        }

        foreach (var candidate in candidates)
        {
            if (FieldAt(method, candidate, offset) is not { } field)
                continue;

            if (copySize > 0 && FieldSize(field, pointerSize) == copySize)
                return (candidate, field);
        }

        return null;
    }

    private static string? SlotName(LocalVariable local)
    {
        var name = local.Register.Name ?? "";
        if (!name.StartsWith("stack_", StringComparison.Ordinal))
            return null;
        var version = name.IndexOf("_v", 6, StringComparison.Ordinal);
        return version < 0 ? name : name[..version];
    }

    private static LocalVariable? OperandLocal(IOperand operand) => operand switch
    {
        LocalVariable local => local,
        AddressOf { Target: LocalVariable addressed } => addressed,
        FieldReference { Local: { } owner } => owner,
        _ => null
    };

    private static long FieldSize(FieldAnalysisContext field, int pointerSize) =>
        field.FieldType is { } type ? (type.IsValueType ? TypeSizes.UnboxedSize(type, pointerSize) : pointerSize) : -1;

    private static long? OperandSize(IOperand operand, int pointerSize)
    {
        var type = operand switch
        {
            LocalVariable local => local.Type,
            FieldReference field => field.Field.FieldType,
            ArrayAccess { Array.Type: SzArrayTypeAnalysisContext array } => array.ElementType,
            _ => null
        };
        return type == null || type is GenericParameterTypeAnalysisContext ? null
            : type.IsValueType ? TypeSizes.UnboxedSize(type, pointerSize) : pointerSize;
    }

    private static FieldAnalysisContext? FieldAt(MethodAnalysisContext method, LocalVariable structLocal, long offset)
    {
        if (structLocal.Type is not { IsValueType: true } owner)
            return null;

        if (owner is GenericInstanceTypeAnalysisContext genericOwner)
        {
            var open = GenericInstanceFieldLayout.FindFieldAtOffset(genericOwner.GenericType, offset, genericOwner.GenericArguments);
            return open == null ? null : new ConcreteGenericFieldAnalysisContext(open, genericOwner);
        }

        if (owner.GenericParameters.Count > 0)
            return GenericInstanceFieldLayout.FindFieldAtOffset(owner, offset);

        return MetadataQueryIndex.GetOrCreate(method.AppContext).FindFieldAtOffset(owner, offset, false);
    }

    // What an address argument points at, as an assignable operand
    private static IOperand? Target(MethodAnalysisContext method, IOperand address) =>
        address switch
        {
            AddressOf { Target: LocalVariable local } => local,
            AddressOf { Target: FieldReference field } => field,
            AddressOf { Target: ArrayAccess element } => element,
            AddressOf { Target: MemoryOperand memory } => memory,
            LocalVariable { Type: ByRefTypeAnalysisContext or PointerTypeAnalysisContext } pointer => new MemoryOperand(pointer),
            // the return buffer register / a by-reference struct parameter stands for the struct it points to
            LocalVariable { Type: { IsValueType: true } structType } structLocal when IsAggregate(structType) => structLocal,
            _ => null
        };

    private static bool IsAggregate(TypeAnalysisContext type) =>
        type is not (RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext or GenericParameterTypeAnalysisContext)
        && type.FullName is not ("System.Boolean" or "System.Byte" or "System.SByte" or "System.Char" or "System.Int16" or "System.UInt16" or "System.Int32" or "System.UInt32"
            or "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr" or "System.Single" or "System.Double" or "System.Void")
        && !type.IsEnumType;

    private static IOperand? Dereference(IOperand address) =>
        address is LocalVariable pointer ? new MemoryOperand(pointer) : null;

    private static void RetypeDestination(IOperand destination, IOperand source, long size, int pointerSize)
    {
        if (destination is not LocalVariable local || size <= 0)
            return;

        var sourceType = source switch
        {
            LocalVariable { Type: { } t } => t,
            FieldReference { Field.FieldType: { } t } => t,
            _ => null
        };

        if (sourceType is not { IsValueType: true } || sourceType is GenericParameterTypeAnalysisContext || TypeSizes.UnboxedSize(sourceType, pointerSize) != size)
            return;

        if (local.Type == null || TypeSizes.UnboxedSize(local.Type, pointerSize) != size)
            local.Type = sourceType;
    }
}
