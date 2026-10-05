using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Extensions;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.Il2CppApiFunctions;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL;

namespace Cpp2IL.Core.Analysis;

public static class MetadataResolver
{
    public static void ResolveAll(MethodAnalysisContext method)
    {
        ResolveCalls(method);
        MetadataAccessorRecovery.Run(method);
        ResolveGetter(method);
        ResolveMetadataUsages(method);
    }

    /// <summary>
    /// Resolves <c>Move local, [absoluteAddress]</c> loads of IL2CPP metadata-usage globals into a
    /// strongly-typed operand: a string literal, a <see cref="TypeAnalysisContext"/> (an Il2CppType*/
    /// Il2CppClass* usage) or, for a MethodInfo* usage, a <see cref="RuntimeMethodInfoAnalysisContext"/>
    /// naming the method it refers to (also used to type the local - see <see cref="LocalVariables"/>),
    /// or likewise a <see cref="RuntimeFieldInfoAnalysisContext"/> for a FieldInfo* usage.
    /// </summary>
    private static void ResolveMetadataUsages(MethodAnalysisContext method)
    {
        var libContext = method.AppContext.LibCpp2IlContext;

        ResolveDirectUsages(method, libContext);

        // Position-independent code reaches a usage global through a linker-filled GOT slot (ldr xN, [got]),
        // so the local then holds the global's *address* and a plain load through it yields the usage value.
        // ResolveDirectUsages left such locals defined as "Move local, Immediate(slot)"; rewrite the loads through
        // them into direct slot loads and resolve those too.
        var gotLocals = new Dictionary<LocalVariable, Immediate>();

        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable destination, Immediate slot] }
                && slot.Value != 0 && IsUsageOperandCandidate(libContext, slot.UnsignedValue))
                gotLocals[destination] = slot;
        }

        if (gotLocals.Count == 0)
            return;

        // the slot address travels through register copies too (mov x21, x8 ... ldr x3, [x21]), and through the phis
        // a hoisted address meets at a merge: with itself (a loop header), or with the register's stale incoming value
        // on a path that never set it (a callee-saved register with no definition at all: neither a parameter nor
        // written in the method, so nothing but garbage on that path)
        var defined = new HashSet<LocalVariable>();
        var definitions = new Dictionary<LocalVariable, Instruction>();
        foreach (var instruction in method.ControlFlowGraph.Instructions)
            if (instruction.Destination is LocalVariable definedLocal)
            {
                defined.Add(definedLocal);
                definitions.TryAdd(definedLocal, instruction);
            }
        bool IsStaleIncoming(LocalVariable local) => !defined.Contains(local) && !local.IsThis && !method.ParameterLocals.Contains(local);

        var grew = true;
        while (grew)
        {
            grew = false;
            foreach (var instruction in method.ControlFlowGraph.Instructions)
            {
                if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable copy, LocalVariable original] }
                    && gotLocals.TryGetValue(original, out var copiedSlot) && !gotLocals.ContainsKey(copy))
                {
                    gotLocals[copy] = copiedSlot;
                    grew = true;
                }
                else if (instruction is { OpCode: OpCode.Phi, Operands: [LocalVariable merged, ..] } && !gotLocals.ContainsKey(merged)
                         && PhiWebSlot(merged, definitions, gotLocals, IsStaleIncoming) is var (web, webSlot))
                {
                    Logging.Logger.VerboseNewline($"usage address through phi in {method.Name}: {instruction} holds {webSlot} (web of {web.Count})", "Usage");
                    foreach (var member in web)
                        gotLocals[member] = webSlot;
                    grew = true;
                }
            }
        }

        // Different literal slots cannot share one GOT address fact. Resolve their joined load before a second
        // direct-usage pass replaces the individual addresses with strings and loses the indirection.
        var literalSlots = new Dictionary<LocalVariable, string>();
        foreach (var pair in gotLocals)
            if (libContext.GetLiteralByAddress(pair.Value.UnsignedValue) is { } literal)
                literalSlots[pair.Key] = literal;
        var rewrote = LiteralSlotPhiRecovery.Run(method, literalSlots);
        foreach (var instruction in method.ControlFlowGraph.Instructions)
        {
            if (instruction is not { OpCode: OpCode.Move, Operands: [LocalVariable, MemoryOperand { Index: null, Scale: 0, Addend: 0, Base: LocalVariable source }] })
                continue;

            if (!gotLocals.TryGetValue(source, out var slot))
                continue;

            instruction.SetOperand(1, new MemoryOperand(addend: slot.Value));
            rewrote = true;
        }

        if (rewrote)
            ResolveDirectUsages(method, libContext);
    }

    /// <summary>
    /// The web of phis and copies a merged local belongs to (a hoisted address circulating through loop headers and
    /// spare registers), and the one usage slot that flows into it. Null when a value that is not that slot, a member
    /// of the web or a stale incoming register also flows in.
    /// </summary>
    private static (List<LocalVariable> Web, Immediate Slot)? PhiWebSlot(LocalVariable merged, Dictionary<LocalVariable, Instruction> definitions, Dictionary<LocalVariable, Immediate> gotLocals, System.Func<LocalVariable, bool> isStaleIncoming)
    {
        var web = new List<LocalVariable>();
        var queue = new Queue<LocalVariable>();
        queue.Enqueue(merged);
        Immediate? slot = null;

        while (queue.Count > 0)
        {
            var local = queue.Dequeue();
            if (web.Contains(local))
                continue;
            if (gotLocals.TryGetValue(local, out var known))
            {
                if (slot is { } seen && seen.Value != known.Value)
                    return null;
                slot = known;
                continue;
            }
            if (isStaleIncoming(local))
                continue;
            if (!definitions.TryGetValue(local, out var definition))
                return null;

            switch (definition)
            {
                case { OpCode: OpCode.Phi }:
                    web.Add(local);
                    foreach (var input in definition.Operands.Skip(1))
                    {
                        if (input is not LocalVariable inputLocal)
                            return null;
                        queue.Enqueue(inputLocal);
                    }
                    break;
                case { OpCode: OpCode.Move, Operands: [_, LocalVariable source] }:
                    web.Add(local);
                    queue.Enqueue(source);
                    break;
                default:
                    return null;
            }

            if (web.Count > 64)
                return null;
        }

        return slot is { } found && web.Count > 0 ? (web, found) : null;
    }

    private static void ResolveDirectUsages(MethodAnalysisContext method, LibCpp2IlContext libContext)
    {
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.OpCode != OpCode.Move)
                continue;

            if (instruction.Operands[0] is not LocalVariable)
                continue;

            var address = instruction.Operands[1] switch
            {
                MemoryOperand { Base: null, Index: null, Scale: 0 } memory => (ulong)memory.Addend,
                _ => 0ul,
            };

            if (address == 0)
                continue;

            // Taking a slot address is not reading its value. In particular the Immediate produced
            // below must remain an address on every later fixed-point round.
            // GOT indirection: the slot holds the usage global's address. Leave the local as that address (an
            // Immediate) - ResolveMetadataUsages then resolves the loads made through it.
            if (instruction.Operands[1] is MemoryOperand && ResolveGotIndirection(libContext, address) is { } globalAddress)
            {
                instruction.SetOperand(1, new Immediate((long)globalAddress));
                continue;
            }

            if (ResolveUsageValue(method.AppContext, address) is { } value)
                instruction.SetOperand(1, value);
        }
    }

    // A metadata usage's value is distinct from the address of its storage slot.
    internal static IOperand? ResolveUsageValue(ApplicationAnalysisContext app, ulong address)
    {
        if (address == 0) return null;
        var libContext = app.LibCpp2IlContext;
        if (libContext.GetLiteralByAddress(address) is { } literal)
            return new StringLiteral(literal);
        if (libContext.GetTypeGlobalByAddress(address) is { } type)
            return app.ResolveIl2CppType(type);
        var methodUsage = libContext.GetMethodGlobalByAddress(address);
        if (methodUsage?.Type is MetadataUsageType.MethodDef or MetadataUsageType.MethodRef
            && app.ResolveContextForMethod(methodUsage) is { DeclaringType: { } owner } target)
            return new RuntimeMethodInfoAnalysisContext(target, owner.DeclaringAssembly);
        if (libContext.GetRawFieldGlobalByAddress(address) is { Type: MetadataUsageType.FieldInfo } fieldUsage
            && app.ResolveContextForField(fieldUsage.AsField()) is { DeclaringType.DeclaringAssembly: { } assembly } field)
            return new RuntimeFieldInfoAnalysisContext(field, assembly);
        return null;
    }

    private static bool IsUsageOperandCandidate(LibCpp2IlContext libContext, ulong address)
        => libContext.CheckForPost27GlobalAt(address) != null;

    /// <summary>
    /// If <paramref name="address"/> is a pointer slot whose contents name a metadata-usage global (v27+ encoded
    /// usage token, or a string literal slot), returns the global's address; otherwise null.
    /// </summary>
    internal static ulong? ResolveGotIndirection(LibCpp2IlContext libContext, ulong address)
    {
        if (libContext.Metadata.MetadataVersion < 27f)
            return null;

        // Already a usage itself?
        if (libContext.CheckForPost27GlobalAt(address) != null)
            return null;

        var binary = libContext.Binary;
        if (!binary.TryMapVirtualAddressToRaw(address, out var raw) || raw < 0 || raw + 8 > binary.RawLength)
            return null;

        ulong pointer;
        try
        {
            pointer = binary.ReadPointerAtVirtualAddress(address);
        }
        catch
        {
            return null;
        }

        if (pointer == 0 || pointer == address || !binary.TryMapVirtualAddressToRaw(pointer, out var pointerRaw) || pointerRaw < 0)
            return null;

        return libContext.CheckForPost27GlobalAt(pointer) != null ? pointer : null;
    }

    // [framePointer + offset] where the pointer is &stack_X (+ k), the register a struct local's address is kept in:
    // the stack slot at X + k + offset, one local per slot so every access through the pointer aliases the same storage
    private static LocalVariable? FrameSlotAt(MethodAnalysisContext method, LocalVariable framePointer, long offset, Dictionary<string, LocalVariable> frameSlots)
    {
        Instruction? definition = null;
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.Destination is LocalVariable defined && ReferenceEquals(defined, framePointer))
            {
                if (definition != null)
                    return null; // several definitions: not a fixed frame pointer
                definition = instruction;
            }
        }

        return definition switch
        {
            { OpCode: OpCode.Move, Operands: [_, AddressOf { Target: LocalVariable moved }] } => FrameSlots.At(method, moved, offset),
            { OpCode: OpCode.Add, Operands: [_, AddressOf { Target: LocalVariable added }, Immediate { Value: >= 0 } addend] } => FrameSlots.At(method, added, offset + addend.Value),
            _ => null
        };
    }

    /// <summary>
    /// Replaces every <c>[base + addend]</c> memory operand whose base is a typed local with a
    /// <see cref="FieldReference"/> to the field at that offset. Returns whether any operand was
    /// resolved this pass, so the type/field fixpoint can detect convergence: as more bases become
    /// typed (a field load types its result, which is the base of the next load), more offsets
    /// resolve, so this is re-run until it stops finding new fields.
    /// </summary>
    public static bool ResolveFieldOffsets(MethodAnalysisContext method)
    {
        // Preserve the entire native write before resolving its start to a single metadata field.
        // A caller-supplied constant-pool base must be resolved before its packed store
        // is mistaken for a whole managed struct or just the struct's first field.
        var changed = VectorConstantLoadRecovery.Run(method);
        changed |= PackedIntegralLoadRecovery.Run(method);
        changed |= PackedFieldStoreRecovery.Run(method);
        var pointerSize = method.AppContext.Binary.PointerSizeBytes;

        // a nested access (obj.structField.sub) needs a by-ref temporary for the struct field, inserted before the use
        var insertions = new List<(Instruction Before, Instruction Inserted)>();

        // an interior pointer into a struct local (p = &s + k, once copy propagation exposed the &s) addresses the
        // struct's field at k + m: rewrite [p + m] to [s + k + m] and resolve it like any struct access
        var interiors = new Dictionary<LocalVariable, (LocalVariable Struct, long Offset)>();
        // the addressed slot version may itself be untyped while another SSA version of the same frame slot carries
        // the struct type (the address was taken before the struct was written): that version names the struct
        Dictionary<string, LocalVariable>? typedSlots = null;
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction is not { OpCode: OpCode.Add, Operands: [LocalVariable pointer, AddressOf { Target: LocalVariable addressed }, Immediate { Value: >= 0 and < 0x10000 } interior] })
                continue;

            var owner = addressed;
            if (owner.Type is not { IsValueType: true })
            {
                typedSlots ??= TypedSlotVersions(method);
                if (SlotName(addressed) is not { } slotName || !typedSlots.TryGetValue(slotName, out owner!))
                    continue;
            }

            interiors[pointer] = (owner, interior.Value);
        }

        var frameSlots = new Dictionary<string, LocalVariable>();

        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.OpCode is OpCode.ReadMemory or OpCode.WriteMemory)
                continue;
            if (WholeValueMemoryAccess.IsStore(instruction, pointerSize))
            {
                if (instruction.MemoryAccessSize > 0) instruction.AggregateStoreSize = instruction.MemoryAccessSize;
                continue;
            }
            if (WholeValueMemoryAccess.IsLoad(instruction, method, pointerSize))
            {
                var result = (LocalVariable)instruction.Operands[0];
                var source = WholeValueMemoryAccess.Referent((LocalVariable)((MemoryOperand)instruction.Operands[1]).Base!)!;
                if (!Inference.ReferenceTypeConstraints.Same(result.Type, source))
                {
                    result.Type = source;
                    changed = true;
                }
                continue;
            }
            for (var i = 0; i < instruction.Operands.Count; i++)
            {
                var operand = instruction.Operands[i];

                if (operand is not MemoryOperand memory)
                    continue;

                // Has to be [base (local) + addend (field offset)]
                if (memory.Index != null || memory.Scale != 0)
                    continue;

                if (memory.Base is LocalVariable { Type: null } interiorPointer && interiors.TryGetValue(interiorPointer, out var interiorSum))
                {
                    memory = new MemoryOperand(interiorSum.Struct, null, memory.Addend + interiorSum.Offset, 0);
                    instruction.SetOperand(i, memory);
                    changed = true;
                }

                // an untyped register holding &stack_X (+ k): [p + m] is the stack slot at X + k + m, as the lifter
                // would have named an sp-relative access; whether that slot is a struct field or a whole local, the
                // slot local is what the rest of the recovery understands
                if (memory.Base is LocalVariable { Type: null } untypedPointer && FrameSlotAt(method, untypedPointer, memory.Addend, frameSlots) is { } untypedSlot)
                {
                    instruction.SetOperand(i, untypedSlot);
                    changed = true;
                    continue;
                }

                if (memory.Base is not LocalVariable local || local?.Type == null)
                    continue;

                // A signature-normalized by-value argument can be represented as [ref T].
                // That is a complete value read at the call, not T's field at offset zero.
                // Preserve the distinction before field lookup selects the first scalar member.
                if (memory.Addend == 0 && local.Type is ByRefTypeAnalysisContext { ElementType: { IsValueType: true } referent }
                    && instruction.HasSignatureArguments && instruction.OpCode is OpCode.Call or OpCode.CallVoid
                    && instruction.Operands[0] is MethodAnalysisContext target)
                {
                    var parameterIndex = i - (instruction.OpCode == OpCode.CallVoid ? 1 : 2) - (target.IsStatic ? 0 : 1);
                    if (parameterIndex >= 0 && parameterIndex < target.Parameters.Count
                        && Inference.ReferenceTypeConstraints.Same(referent, target.Parameters[parameterIndex].ParameterType))
                    {
                        // The emitter lowers this typed managed dereference to ldobj T.
                        continue;
                    }
                }

                // check if static field access
                var staticOwner = (local.Type as StaticFieldStorageTypeAnalysisContext)?.OwnerType;
                var owner = staticOwner ?? local.Type;

                // a pointer/reference to a struct (a ref parameter, a struct's own this) addresses the struct itself
                if (owner is ByRefTypeAnalysisContext or PointerTypeAnalysisContext && owner is WrappedTypeAnalysisContext { ElementType: { } pointee })
                    owner = pointee;

                // a T with a class constraint: its fields are the constraint's; without one nothing is known of its layout
                if (owner is GenericParameterTypeAnalysisContext { ConstraintTypes: { Count: > 0 } constraints } && constraints.FirstOrDefault(c => !c.IsInterface) is { } bound)
                {
                    Logging.Logger.VerboseNewline($"field on generic parameter {owner.FullName} ({owner.GetType().Name}) in {method.Name}: constraints [{string.Join(", ", constraints.Select(c => c.FullName))}] -> {bound.FullName}", "Field");
                    owner = bound;
                }
                else if (owner is GenericParameterTypeAnalysisContext)
                    continue;
                else if (owner.FullName == "T" || owner.Name == "T")
                    Logging.Logger.VerboseNewline($"T-named owner {owner.FullName} is {owner.GetType().Name} in {method.Name}: {instruction}", "Field");

                // a frame pointer: the register holds &slot for a struct call receiver, and the compiler also addresses
                // the neighbouring stack temporaries off it, past that struct's end
                if (local.Type is ByRefTypeAnalysisContext { ElementType: { IsValueType: true } pointeeStruct } && staticOwner == null
                    && memory.Addend >= TypeSizes.UnboxedSize(pointeeStruct, pointerSize) && TypeSizes.UnboxedSize(pointeeStruct, pointerSize) > 0
                    && FrameSlotAt(method, local, memory.Addend, frameSlots) is { } frameSlot)
                {
                    instruction.SetOperand(i, frameSlot);
                    changed = true;
                    continue;
                }

                if (ReferenceMemoryRecovery.TryLift(instruction, pointerSize)
                    || ScalarMemoryRecovery.TryLift(instruction, pointerSize))
                {
                    changed = true;
                    break;
                }

                var genericOwner = owner as GenericInstanceTypeAnalysisContext;

                FieldAnalysisContext? field;
                if (local.Type is ThreadStaticFieldStorageTypeAnalysisContext threadStorage)
                {
                    field = threadStorage.FindField(memory.Addend);
                }
                else if (genericOwner != null && staticOwner == null)
                {
                    // metadata has all-0 offsets for generic definitions, so recompute layout with the arguments substituted
                    field = TypeMemoryLayoutIndex.GetOrCreate(method.AppContext).GetLayout(genericOwner, pointerSize).FindFieldAtOffset(memory.Addend, false);
                }
                else if (staticOwner == null && owner.GenericParameters.Count > 0)
                {
                    field = TypeMemoryLayoutIndex.GetOrCreate(method.AppContext).GetLayout(owner, pointerSize).FindFieldAtOffset(memory.Addend, false);
                }
                else if (staticOwner != null && (genericOwner != null || owner.GenericParameters.Count > 0))
                {
                    // statics of a generic type: laid out in declaration order (the metadata offsets are all 0)
                    field = TypeMemoryLayoutIndex.GetOrCreate(method.AppContext).GetLayout(owner, pointerSize).FindFieldAtOffset(memory.Addend, true);
                }
                else
                {
                    // an inherited field exists on the base type but sits at the same offset in the
                    // derived layout, so the whole chain is searched (cached per type/offset)
                    field = MetadataQueryIndex.GetOrCreate(method.AppContext).FindFieldAtOffset(genericOwner?.GenericType ?? owner, memory.Addend, staticOwner != null);
                }

                field ??= SharedGenericFieldLayout.DirectField(method, owner, memory.Addend, pointerSize,
                    staticOwner != null, instruction.MemoryAccessSize);

                if (field == null && staticOwner != null)
                    Logging.Logger.VerboseNewline($"static field of {staticOwner.FullName} ({staticOwner.GetType().Name}) at {memory.Addend:X} not found in {method.Name}; statics [{string.Join(", ", (genericOwner?.GenericType ?? staticOwner).Fields.Where(f => f.IsStatic).Select(f => $"{f.Name}@{f.BackingData?.FieldOffset:X}"))}]", "Field");

                if (field == null)
                {
                    // obj.structField.sub: address the struct field through a by-ref temporary and access the sub-field on it
                    if ((staticOwner == null ? NestedValueTypeField(owner, memory.Addend, pointerSize)
                            ?? SharedGenericFieldLayout.NestedField(method, owner, memory.Addend, pointerSize)
                        : NestedStaticValueTypeField(owner, memory.Addend, pointerSize)) is var (containing, containingOffset, sub, subOffset))
                    {
                        if (!ReferenceFieldTransferFits(sub, instruction, pointerSize)) continue;
                        var holder = new LocalVariable("nested", new Register(null, "NESTED"))
                        {
                            Type = new ByRefTypeAnalysisContext(containing.FieldType)
                        };

                        insertions.Add((instruction, new Instruction(-1, OpCode.Move, holder, new AddressOf(new FieldReference(containing, local, (int)containingOffset)))));
                        instruction.SetOperand(i, new FieldReference(sub, holder, (int)subOffset));
                        changed = true;
                    }
                    else if (staticOwner == null && RecursiveFieldAccess.Resolve(owner, local, memory.Addend,
                        instruction, pointerSize, insertions) is { } recursive)
                    {
                        instruction.SetOperand(i, recursive);
                        changed = true;
                    }

                    continue;
                }

                if (field.Name == "m_value")
                    Logging.Logger.VerboseNewline($"m_value resolved in {method.Name}: owner {owner.FullName} ({owner.GetType().Name}) local {local} at {instruction}", "Field");

                // make sure we have a full GIT for field access. open type is bad.
                if (genericOwner != null && field is not ConcreteGenericFieldAnalysisContext)
                    field = new ConcreteGenericFieldAnalysisContext(field, genericOwner);

                if (!ReferenceFieldTransferFits(field, instruction, pointerSize)) continue;
                var resolvedField = new FieldReference(field, local, (int)memory.Addend);
                instruction.SetOperand(i, NarrowAggregateFieldAccess.Resolve(resolvedField, instruction.MemoryAccessSize, pointerSize, instruction, insertions) ?? resolvedField);
                changed = true;
            }
        }

        if (insertions.Count > 0)
        {
            var homeBlock = new Dictionary<Instruction, Block>();
            foreach (var block in method.ControlFlowGraph.Blocks)
                foreach (var instruction in block.Instructions)
                    homeBlock[instruction] = block;

            foreach (var (before, inserted) in insertions)
            {
                if (!homeBlock.TryGetValue(before, out var block))
                    continue;

                block.Instructions.Insert(block.Instructions.IndexOf(before), inserted);
            }
        }

        return changed;
    }

    /// <summary>
    /// The value-type field of <paramref name="owner"/> that contains <paramref name="offset"/>, and the field inside it
    /// that starts exactly there.
    /// </summary>
    // static storage: Vector3.oneVector.z is the static struct field the offset falls into, then its sub-field
    private static (FieldAnalysisContext Containing, long ContainingOffset, FieldAnalysisContext Sub, long SubOffset)? NestedStaticValueTypeField(TypeAnalysisContext owner, long offset, int pointerSize)
    {
        foreach (var field in owner.Fields)
        {
            if (!field.IsStatic || field.Offset < 0 || field.Offset > offset || field.FieldType is not { IsValueType: true, IsEnumType: false } fieldType)
                continue;

            var size = TypeSizes.UnboxedSize(fieldType, pointerSize);
            if (size <= 0 || offset >= field.Offset + size)
                continue;

            var subOffset = offset - field.Offset;
            foreach (var (innerOffset, innerField, _) in GenericInstanceFieldLayout.Layout(fieldType, pointerSize))
            {
                if (innerOffset == subOffset)
                    return (field, field.Offset, innerField, subOffset);
            }
        }

        return null;
    }

    internal static (FieldAnalysisContext Containing, long ContainingOffset, FieldAnalysisContext Sub, long SubOffset)? NestedValueTypeField(TypeAnalysisContext owner, long offset, int pointerSize)
    {
        foreach (var (fieldOffset, field, fieldType) in GenericInstanceFieldLayout.Layout(owner, pointerSize))
        {
            if (!fieldType.IsValueType || fieldType.IsEnumType || fieldOffset > offset)
                continue;

            var size = TypeSizes.UnboxedSize(fieldType, pointerSize);
            if (size <= 0 || offset >= fieldOffset + size)
                continue;

            var subOffset = offset - fieldOffset;
            foreach (var (innerOffset, innerField, _) in GenericInstanceFieldLayout.Layout(fieldType, pointerSize))
            {
                if (innerOffset == subOffset)
                    return (field, fieldOffset, innerField, subOffset);
            }

            return null;
        }

        return null;
    }

    private static void ResolveCalls(MethodAnalysisContext method)
    {
        // Every direct call, wherever it sits in its block: a call to a noreturn helper is followed by a return in
        // the same block, so it is not always the block's last instruction.
        foreach (var callInstruction in method.ControlFlowGraph!.Instructions.ToList())
        {
            if (!callInstruction.IsCall || callInstruction.Operands.Count == 0)
                continue;

            if (callInstruction.Operands[0] is not Immediate dest)
                continue;

            var target = dest.UnsignedValue;

            var keyFunctionAddresses = method.AppContext.GetOrCreateKeyFunctionAddresses();

            if (keyFunctionAddresses.IsKeyFunctionAddress(target))
            {
                target = keyFunctionAddresses.CanonicalAddress(target);
                HandleKeyFunction(method.AppContext, callInstruction, target, keyFunctionAddresses);

                continue;
            }

            //Non-key function call. Try to find a single match
            if (!method.AppContext.MethodsByAddress.TryGetValue(target, out var targetMethods))
            {
                // Not a managed method at all. A helper that raises the exception object it is handed comes first:
                // its body names no exception type of its own, and scanning past its end would borrow a neighbour's.
                var raisedIndex = callInstruction.OpCode == OpCode.CallVoid ? 1 : 2;
                if (callInstruction.Operands.Count > raisedIndex && ThrowHelperRecovery.IsDirectRaiser(method.AppContext, target))
                {
                    var raisedObject = callInstruction.Operands[raisedIndex];
                    callInstruction.OpCode = OpCode.Throw;
                    callInstruction.SetOperands(raisedObject);
                    continue;
                }

                // It may be one of the runtime helpers built around an exception
                // type, which either throw it themselves or build it and hand it back for the caller to raise.
                if (ThrowHelperRecovery.GetThrownException(method.AppContext, target) is { } thrown)
                {
                    if (callInstruction.Destination is LocalVariable produced && method.ControlFlowGraph!.Instructions.Any(i => i.Sources.Any(s => ReferenceEquals(s, produced))))
                    {
                        callInstruction.OpCode = OpCode.Newobj;
                        callInstruction.SetOperands(produced, thrown);
                    }
                    else
                    {
                        callInstruction.OpCode = OpCode.Throw;
                        callInstruction.SetOperands(thrown);
                    }

                    continue;
                }

                // Otherwise it may be one of the raisers, which throw the exception they are given

                if (callInstruction.Operands.Count > raisedIndex && ThrowHelperRecovery.IsExceptionRaiser(method.AppContext, target))
                {
                    var raised = callInstruction.Operands[raisedIndex];

                    callInstruction.OpCode = OpCode.Throw;
                    callInstruction.SetOperands(raised);
                }

                continue;
            }

            // Duplicated/Shared method bodies are resolved later in ResolveCallsViaMethodInfo/ResolveAmbiguousCalls.
            if (targetMethods is not [{ } singleTargetMethod])
                continue;

            callInstruction.SetOperand(0, singleTargetMethod);
            RawHfaArgumentRecovery.Remap(method, callInstruction, singleTargetMethod);
        }

        method.ControlFlowGraph.MergeCallBlocks();
    }

    /// <summary>
    /// Resolves calls whose address maps to more than one method by matching the receiver's known
    /// type against the candidates' declaring types. Runs inside the type/field fixpoint and so
    /// re-fires as receivers become typed - a resolved call types its return value, which can type
    /// the receiver of a further call. Returns whether any call was resolved this pass.
    ///
    /// Conservative by design: it commits only when exactly one non-static candidate's declaring
    /// type matches the receiver's type. Anything still untyped or ambiguous is left for a later
    /// pass, or left unresolved - it never guesses.
    /// </summary>
    public static bool ResolveAmbiguousCalls(MethodAnalysisContext method)
    {
        var changed = false;

        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (!instruction.IsCall)
                continue;

            // A resolved call's target is a method/key-function name; only unresolved ones are still numeric.
            if (instruction.Operands[0] is not Immediate target)
                continue;

            if (!method.AppContext.MethodsByAddress.TryGetValue(target.UnsignedValue, out var candidates) || candidates.Count < 2)
                continue;

            // A generic method's definition and its object-instantiation share one body. Take the instantiation:
            // it is a real target, and the hidden MethodInfo argument can still upgrade it to the precise one.
            var commonBase = BaseMethodOf(candidates[0]);
            if (candidates.All(c => ReferenceEquals(BaseMethodOf(c), commonBase))
                && candidates.OfType<ConcreteGenericMethodAnalysisContext>().FirstOrDefault(c => !c.IsPartialInstantiation) is { } sharedInstantiation)
            {
                instruction.SetOperand(0, sharedInstantiation);
                RawHfaArgumentRecovery.Remap(method, instruction, sharedInstantiation);
                changed = true;
                continue;
            }

            // e.g. string.Equals and string.op_Equality, identical params, instance type, and bodies are shared
            // we can't differentiate which is being called but it doesn't matter
            if (AreInterchangeable(candidates))
            {
                var preferred = PreferredOf(candidates);
                instruction.SetOperand(0, preferred);
                RawHfaArgumentRecovery.Remap(method, instruction, preferred);
                changed = true;
                continue;
            }

            if (GetReceiver(instruction) is not { Type: { } receiverType } receiver)
                continue;

            // Prefer picking base ctor if we are a ctor
            var callerIsCtor = method.Name == ".ctor" && receiver.IsThis;

            // Handle methods with shared bodies
            var match = default(MethodAnalysisContext);

            for (var type = receiverType; type != null && match == null; type = type.BaseType)
            {
                var matches = candidates.Where(c => !c.IsStatic && IsSameType(c.DeclaringType, type)).ToList();

                if (matches.Count > 1 && callerIsCtor)
                    matches = matches.Where(c => c.Name == ".ctor").ToList();

                if (matches.Count > 1)
                    break;

                match = matches.SingleOrDefault();
            }

            if (match == null)
                continue;

            instruction.SetOperand(0, match);
            RawHfaArgumentRecovery.Remap(method, instruction, match);
            changed = true;
        }

        return changed;
    }

    private static bool AreInterchangeable(List<MethodAnalysisContext> candidates)
    {
        var first = candidates[0];

        return candidates.All(c => c.IsStatic == first.IsStatic
            && ReferenceEquals(c.DeclaringType, first.DeclaringType)
            && ReferenceEquals(c.ReturnType, first.ReturnType)
            && c.Parameters.Count == first.Parameters.Count
            && SameParameterTypes(c, first));
    }

    private static bool SameParameterTypes(MethodAnalysisContext a, MethodAnalysisContext b)
    {
        for (var i = 0; i < a.Parameters.Count; i++)
        {
            if (!ReferenceEquals(a.Parameters[i].ParameterType, b.Parameters[i].ParameterType))
                return false;
        }

        return true;
    }

    // Prefer operators if possible
    private static MethodAnalysisContext PreferredOf(List<MethodAnalysisContext> candidates) =>
        candidates.FirstOrDefault(c => c.Name.StartsWith("op_")) ?? candidates[0];

    private static bool ReferenceFieldTransferFits(FieldAnalysisContext field, Instruction instruction, int pointerSize)
        => instruction.OpCode != OpCode.Move
            || !(Inference.ReferenceTypeConstraints.IsReference(field.FieldType)
                || field.FieldType is GenericParameterTypeAnalysisContext parameter && TypeMemoryLayoutIndex.IsReferenceParameter(parameter))
            || (instruction.MemoryAccessSize == 0 || instruction.MemoryAccessSize == pointerSize)
                && (instruction.NativeMemoryAccess == null || instruction.NativeMemoryAccess.ByteCount == pointerSize);

    /// <summary>See <see cref="GenericTypePreservation.RefineCalls"/>.</summary>
    public static bool RefineSharedGenericCalls(MethodAnalysisContext method) => GenericTypePreservation.RefineCalls(method);

    // The receiver ('this') of a call is the first integer-slot argument: operand 1 for CallVoid
    // (after the target), operand 2 for Call (after the target and the return value).
    // A value type receiver is passed byref, so it arrives as an AddressOf over the local.
    private static LocalVariable? GetReceiver(Instruction call)
    {
        var index = call.OpCode == OpCode.CallVoid ? 1 : 2;

        return index < call.Operands.Count
            ? call.Operands[index] switch
            {
                LocalVariable local => local,
                AddressOf { Target: LocalVariable addressed } => addressed,
                _ => null
            }
            : null;
    }

    // Concrete generic method contexts build their declaring type fresh rather than via the
    // GetOrCreate cache, so generic instances also need comparing structurally.
    // TODO Fix this, concrete generic methods should use GetOrCreate
    private static bool IsSameType(TypeAnalysisContext? a, TypeAnalysisContext? b)
    {
        if (ReferenceEquals(a, b))
            return true;

        if (a is not GenericInstanceTypeAnalysisContext leftInstance
            || b is not GenericInstanceTypeAnalysisContext rightInstance
            || !ReferenceEquals(leftInstance.GenericType, rightInstance.GenericType)
            || leftInstance.GenericArguments.Count != rightInstance.GenericArguments.Count)
            return false;

        for (var i = 0; i < leftInstance.GenericArguments.Count; i++)
        {
            if (!IsSameType(leftInstance.GenericArguments[i], rightInstance.GenericArguments[i]))
                return false;
        }

        return true;
    }

    /// <summary>
    /// Resolves any Call (theoretically should always be a CallVoid) target directly after a Newobj to a constructor call.
    /// </summary>
    public static bool ResolveConstructorCalls(MethodAnalysisContext method)
    {
        var definitions = new Dictionary<LocalVariable, Instruction>();
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
            if (instruction.Destination is LocalVariable definition)
                definitions[definition] = instruction;

        var changed = false;

        foreach (var instruction in method.ControlFlowGraph.Instructions)
        {
            if (!instruction.IsCall || instruction.Operands[0] is not Immediate callTarget)
                continue;

            if (!method.AppContext.MethodsByAddress.TryGetValue(callTarget.UnsignedValue, out var candidates))
                continue;

            if (GetReceiver(instruction) is not { } receiver || AllocatedType(receiver, definitions) is not { } allocatedType)
                continue;

            var constructor = candidates.FirstOrDefault(c => !c.IsStatic && c.Name == ".ctor" && ReferenceEquals(c.DeclaringType, allocatedType))
                              ?? FindConstructorForSharedBody(allocatedType, candidates);
            if (constructor == null)
                continue;

            instruction.SetOperand(0, constructor);
            RawHfaArgumentRecovery.Remap(method, instruction, constructor);
            changed = true;
        }

        return changed;
    }

    private static MethodAnalysisContext? FindConstructorForSharedBody(TypeAnalysisContext allocatedType, List<MethodAnalysisContext> candidates)
    {
        var candidateParamCounts = new HashSet<int>(candidates
            .Where(c => c is { IsStatic: false, Name: ".ctor" })
            .Select(c => c.Parameters.Count));

        if (candidateParamCounts.Count == 0)
            return null;

        var definition = allocatedType is GenericInstanceTypeAnalysisContext genericInstance ? genericInstance.GenericType : allocatedType;
        var matches = definition.Methods
            .Where(m => m is { IsStatic: false, Name: ".ctor" } && candidateParamCounts.Contains(m.Parameters.Count))
            .ToList();

        if (matches is not [{ } match])
            return null;

        return allocatedType is GenericInstanceTypeAnalysisContext instance
            ? new ConcreteGenericMethodAnalysisContext(match, instance.GenericArguments, [])
            : match;
    }

    // Follow SSA copies from a local back to the Newobj that produced the value
    private static TypeAnalysisContext? AllocatedType(LocalVariable local, Dictionary<LocalVariable, Instruction> definitions)
    {
        var visited = new HashSet<LocalVariable>();

        while (visited.Add(local) && definitions.TryGetValue(local, out var definition))
        {
            switch (definition.OpCode)
            {
                case OpCode.Newobj:
                    return (definition.Operands[0] as LocalVariable)?.Type;
                case OpCode.Move when definition.Operands[1] is LocalVariable source:
                    local = source;
                    continue;
            }

            break;
        }

        return null;
    }

    /// <summary>
    /// Resolves calls whose address maps to more than one method by reading the runtime
    /// <c>MethodInfo*</c> the caller passes in, if there is one.
    /// </summary>
    /// <summary>
    /// A call through a MethodInfo's method pointer (<c>[methodInfo]</c> or <c>[methodInfo + 8]</c>, the virtual
    /// method pointer) is a call of the method the MethodInfo names - and that name is the exact instantiation.
    /// </summary>
    public static bool ResolveMethodInfoPointerCalls(MethodAnalysisContext method)
    {
        var changed = false;
        var pointerSize = method.AppContext.Binary.PointerSizeBytes;

        var moves = new Dictionary<LocalVariable, IOperand>();
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable local, var source] })
                moves[local] = source;
        }

        RuntimeMethodInfoAnalysisContext? MethodInfoOf(LocalVariable local)
        {
            var visited = new HashSet<LocalVariable>();
            IOperand current = local;
            while (current is LocalVariable step && visited.Add(step))
            {
                if (step.Type is RuntimeMethodInfoAnalysisContext typed)
                    return typed;
                if (!moves.TryGetValue(step, out current!))
                    return null;
            }

            return current as RuntimeMethodInfoAnalysisContext;
        }

        foreach (var instruction in method.ControlFlowGraph.Instructions)
        {
            if (instruction.OpCode != OpCode.IndirectCall)
                continue;

            // the pointer load may still be its own instruction (call t ; t = [info + 8]) or folded into the call
            var load = instruction.Operands[0] switch
            {
                MemoryOperand folded => folded,
                LocalVariable pointer when moves.TryGetValue(pointer, out var pointerSource) && pointerSource is MemoryOperand loaded => loaded,
                _ => default(MemoryOperand?)
            };

            if (load is not { Index: null, Scale: 0, Base: LocalVariable pointerBase } pointerLoad)
                continue;

            var layout = RuntimeLayoutContract.Get(method.AppContext);
            if (layout != null ? !layout.IsMethodEntryOffset(pointerLoad.Addend)
                : pointerLoad.Addend != 0 && pointerLoad.Addend != pointerSize)
                continue;

            var info = MethodInfoOf(pointerBase);
            if (info == null)
                continue;

            var target = info.RepresentedMethod;
            if (target is ConcreteGenericMethodAnalysisContext { IsPartialInstantiation: true })
                continue;

            Logging.Logger.VerboseNewline($"methodinfo pointer call in {method.FullName}: {instruction}", "MIPtr");
            instruction.OpCode = OpCode.Call; // same operand layout as IndirectCall
            instruction.SetOperand(0, target);
            RawHfaArgumentRecovery.Remap(method, instruction, target);
            changed = true;
        }

        return changed;
    }

    public static bool ResolveCallsViaMethodInfo(MethodAnalysisContext method)
    {
        var changed = false;

        // where each local is defined, to tell a MethodInfo set up for this call from one left over in the register
        var definedIn = new Dictionary<LocalVariable, Block>();
        foreach (var block in method.ControlFlowGraph!.Blocks)
            foreach (var defining in block.Instructions)
                if (defining.Operands.Count > 0 && defining.Operands[0] is LocalVariable defined && defining.IsAssignment)
                    definedIn.TryAdd(defined, block);
        var callBlock = new Dictionary<Instruction, Block>();
        foreach (var block in method.ControlFlowGraph!.Blocks)
            foreach (var call in block.Instructions)
                if (call.IsCall)
                    callBlock[call] = block;

        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (!instruction.IsCall)
                continue;

            if (instruction.Operands[0] is not Immediate target)
                //Already resolved
                continue;

            if (GetMethodInfoArgument(instruction) is not { RepresentedMethod: { } representedMethod })
                //No MethodInfo to work with
                continue;

            if (!method.AppContext.MethodsByAddress.TryGetValue(target.UnsignedValue, out var candidates))
            {
                // a runtime helper is never a managed method, whatever MethodInfo happens to sit in the registers
                if (Utils.Arm64RuntimeHelperCatalog.GetOrCreate(method.AppContext).TryGetName(target.UnsignedValue) != null)
                    continue;

                // A MethodInfo is an argument, not proof of the destination of a direct branch. It can
                // remain in a register after a managed call (notably before a GC write barrier).
                // Missing address-map entries may still be resolved when metadata itself names this address.
                if (representedMethod.UnderlyingPointer == 0 || representedMethod.UnderlyingPointer != target.UnsignedValue)
                    continue;

                // Il2cpp passes the concrete MethodInfo as the hidden final parameter.
                // However, make sure it isn't our OWN hidden MethodInfo arg, because that would turn all unknown calls into recursion
                if (ReferenceEquals(representedMethod, method))
                    continue;

                var firstArg = instruction.OpCode == OpCode.CallVoid ? 1 : 2;
                var hiddenParamIndex = firstArg
                    + (representedMethod.AppContext.InstructionSet.CallingConventionResolver?.ReturnsViaHiddenBuffer(representedMethod) == true ? 1 : 0)
                    + (representedMethod.IsStatic ? 0 : 1) + representedMethod.Parameters.Count;

                if (hiddenParamIndex >= instruction.Operands.Count
                    || AsMethodInfo(instruction.Operands[hiddenParamIndex]) == null)
                    continue;

                // il2cpp_codegen_get_generic_virtual_method(entry->method, methodof(I.M<T>), &invokeData): the handle names
                // the method being looked up, not the callee; the out slot right after it gives the helper away
                if (hiddenParamIndex + 1 < instruction.Operands.Count && IsStackAddress(method, instruction.Operands[hiddenParamIndex + 1]))
                    continue;

                // The MethodInfo must have been set up for this call, in the call's own block. A stale register from an
                // earlier call would otherwise turn a runtime helper (an interface lookup, say) into that earlier method.
                if (instruction.Operands[hiddenParamIndex] is LocalVariable hiddenLocal
                    && (!definedIn.TryGetValue(hiddenLocal, out var definedBlock) || !callBlock.TryGetValue(instruction, out var ownBlock) || !ReferenceEquals(definedBlock, ownBlock)
                        || !SetUpForThisCall(ownBlock, hiddenLocal, instruction)))
                    continue;

                instruction.SetOperand(0, representedMethod);
                RawHfaArgumentRecovery.Remap(method, instruction, representedMethod);
                changed = true;
                continue;
            }

            if (candidates.Count < 2)
                continue;

            //Try to actually match on the method name so we don't just replace a call with something else.
            var representedBase = BaseMethodOf(representedMethod);
            if (!candidates.Any(candidate => ReferenceEquals(BaseMethodOf(candidate), representedBase)))
                continue;

            instruction.SetOperand(0, representedMethod);
            RawHfaArgumentRecovery.Remap(method, instruction, representedMethod);
            changed = true;
        }

        return changed;
    }

    // Offset of Il2CppClass::vtable, VirtualInvokeData entries of {methodPtr, MethodInfo*}.
    // TODO this is almost certainly not correct on every version
    private const long VTableOffset64 = 0x138;
    private const long VTableOffset32 = 0xC0;
    
    // Resolves virtual dispatch through <c>[klass + vtableOffset + slot * sizeof(VirtualInvokeData)]</c>
    // as long as the klass local's represented type is known.
    private static bool DerivesFrom(TypeAnalysisContext type, TypeAnalysisContext ancestor)
    {
        var visited = new HashSet<string>();
        for (var current = type.BaseType; current != null && visited.Add(current.FullName); current = current.BaseType)
            if (current.FullName == ancestor.FullName)
                return true;
        return false;
    }

    public static bool ResolveVirtualCalls(MethodAnalysisContext method)
    {
        var pointerSize = method.AppContext.Binary.PointerSizeBytes;
        var vtableOffset = RuntimeLayoutContract.Offset(method.AppContext, "Il2CppClass.vtable", pointerSize == 8 ? VTableOffset64 : VTableOffset32);
        var invokeDataSize = 2L * pointerSize;
        var changed = false;

        var loads = new Dictionary<LocalVariable, MemoryOperand>();
        var uniqueDefinitions = method.ControlFlowGraph!.Instructions.Where(i => i.Destination is LocalVariable)
            .GroupBy(i => (LocalVariable)i.Destination!).Where(g => g.Count() == 1).ToDictionary(g => g.Key, g => g.Single());
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.OpCode == OpCode.Move
                && instruction.Operands[0] is LocalVariable destination
                && instruction.Operands[1] is MemoryOperand { Index: null, Scale: 0 } load)
                loads[destination] = load;
        }

        foreach (var instruction in method.ControlFlowGraph.Instructions)
        {
            if (instruction.OpCode != OpCode.IndirectCall)
                continue;

            if (SlotLoad(instruction.Operands[0]) is not { } target || target.Base is not LocalVariable klassLocal)
            {
                Logging.Logger.VerboseNewline($"virtual call: target {instruction.Operands[0]} slot load {(SlotLoad(instruction.Operands[0]) is { } sl ? sl.ToString() : "none")} base type {((SlotLoad(instruction.Operands[0])?.Base as LocalVariable)?.Type?.ToString() ?? "?")}", "VCall");
                continue;
            }

            var receiverType = (klassLocal.Type as RuntimeClassTypeAnalysisContext)?.RepresentedType;
            var genericDispatch = receiverType is GenericParameterTypeAnalysisContext;
            if (receiverType == null && GenericObjectDispatch(instruction, klassLocal, target) is { } objectDispatch)
            {
                receiverType = objectDispatch;
                genericDispatch = true;
            }
            if (receiverType == null) continue;

            var offset = target.Addend - vtableOffset;
            if (offset < 0 || offset % invokeDataSize != 0)
                continue;

            var slot = (int)(offset / invokeDataSize);
            if (receiverType is GenericParameterTypeAnalysisContext { ConstraintTypes: { Count: > 0 } receiverConstraints } && receiverConstraints.FirstOrDefault(c => !c.IsInterface) is { } receiverBound)
                receiverType = receiverBound;
            // an interface-typed receiver has no vtable of its own, but the first slots of any class are Object's
            // (an unconstrained generic parameter likewise: T.ToString() is Object's slot)
            if ((receiverType.IsInterface || receiverType is GenericParameterTypeAnalysisContext { ConstraintTypes.Count: 0 })
                && Model.MetadataQueryIndex.GetOrCreate(method.AppContext).FindType("System.Object") is { } objectType
                && slot < (objectType.Definition?.VtableCount ?? 0))
                receiverType = objectType;

            if (ResolveVTableSlot(method.AppContext, receiverType, slot) is not { } resolved)
            {
                // the klass was read before an "obj is Derived" test narrowed the receiver: the slot belongs to the
                // derived class's (longer) vtable, which is what the call's this-argument is typed as by now
                if (instruction.Operands.Count > 2 && instruction.Operands[2] is LocalVariable { Type: { IsValueType: false, IsInterface: false } narrowed }
                    && !ReferenceEquals(narrowed, receiverType) && DerivesFrom(narrowed, receiverType)
                    && ResolveVTableSlot(method.AppContext, narrowed, slot) is { } viaNarrowed)
                {
                    Logging.Logger.VerboseNewline($"virtual call: slot {slot} of {receiverType.FullName} resolved through the narrowed receiver {narrowed.FullName} as {viaNarrowed.FullName}", "VCall");
                    resolved = viaNarrowed;
                }
                else
                {
                    Logging.Logger.VerboseNewline($"virtual call: slot {slot} of {receiverType.FullName} not resolved (vtable size {receiverType.Definition?.VTable?.Length.ToString() ?? "?"})", "VCall");
                    continue;
                }
            }

            // A class-header phi can be provisionally typed as one derived input. Preserve
            // dynamic dispatch through the slot's declaration so sibling inputs do not
            // acquire a cast to that particular override's declaring class.
            resolved = NativeVirtualCallContract.Declaration(resolved);
            var assembly = resolved.DeclaringType?.DeclaringAssembly ?? method.DeclaringType?.DeclaringAssembly;

            instruction.OpCode = OpCode.Call; // same operand layout as IndirectCall, and we've resolved it now
            instruction.RequiresVirtualDispatch = true; // The native vtable call must remain virtual, including non-generic receivers.
            instruction.SetOperand(0, resolved);
            RawHfaArgumentRecovery.Remap(method, instruction, resolved);

            // the MethodInfo field is also the same method, name it, for cleanliness and so it can
            // serve as a hidden final parameter if needed
            for (var i = 1; i < instruction.Operands.Count && assembly != null; i++)
            {
                if (SlotLoad(instruction.Operands[i]) is { } methodInfoLoad
                    && ReferenceEquals(methodInfoLoad.Base, klassLocal)
                    && methodInfoLoad.Addend == target.Addend + pointerSize)
                    instruction.SetOperand(i, new RuntimeMethodInfoAnalysisContext(resolved, assembly));
            }

            changed = true;
        }

        // A vtable entry's MethodInfo read on its own ([klass + vtable + slot * 16 + 8], the ldvirtftn of a delegate
        // over a virtual method, or a hidden argument set up ahead of the call) is the methodof of that slot's method
        foreach (var instruction in method.ControlFlowGraph.Instructions)
        {
            for (var i = 0; i < instruction.Operands.Count; i++)
            {
                if (instruction.Operands[i] is not MemoryOperand { Index: null, Scale: 0, Base: LocalVariable { Type: RuntimeClassTypeAnalysisContext { RepresentedType: { } entryOwner } } } entryLoad)
                    continue;
                if (instruction.OpCode == OpCode.Move && i == 0)
                    continue; // a store into the vtable is not a read

                var entryOffset = entryLoad.Addend - vtableOffset - pointerSize;
                if (entryOffset < 0 || entryOffset % invokeDataSize != 0)
                    continue;

                if (entryOwner is GenericParameterTypeAnalysisContext { ConstraintTypes: { Count: > 0 } ownerConstraints } && ownerConstraints.FirstOrDefault(c => !c.IsInterface) is { } ownerBound)
                    entryOwner = ownerBound;
                if (ResolveVTableSlot(method.AppContext, entryOwner, (int)(entryOffset / invokeDataSize)) is not { } entryMethod)
                    continue;

                var entryAssembly = entryMethod.DeclaringType?.DeclaringAssembly ?? method.DeclaringType?.DeclaringAssembly;
                if (entryAssembly == null)
                    continue;

                Logging.Logger.VerboseNewline($"vtable entry methodof: {instruction} operand {i} -> {entryMethod.FullName}", "VCall");
                instruction.SetOperand(i, new RuntimeMethodInfoAnalysisContext(NativeVirtualCallContract.Declaration(entryMethod), entryAssembly)
                    { RequiresVirtualDispatch = true, VirtualDispatchReceiver = NativeVirtualCallContract.ReceiverOfClassHeader(entryLoad.Base, uniqueDefinitions) });
                changed = true;
            }
        }

        return changed;

        TypeAnalysisContext? GenericObjectDispatch(Instruction call, LocalVariable klass, MemoryOperand target)
        {
            // A shared reference instantiation can dispatch T.ToString even when T has no class constraint.
            // Prove this call's native object-vtable pattern; do not give all T values an object layout.
            if (ProvenSlotLoad(call.Operands[0]) is not { } provenTarget || !ReferenceEquals(provenTarget.Base, klass) || provenTarget.Addend != target.Addend
                || !uniqueDefinitions.TryGetValue(klass, out var header) || header.MemoryAccessSize != pointerSize
                || header is not { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Index: null, Scale: 0, Addend: 0, Base: LocalVariable receiver }] }
                || receiver.Type is not GenericParameterTypeAnalysisContext parameter
                || (parameter.Attributes & System.Reflection.GenericParameterAttributes.NotNullableValueTypeConstraint) != 0
                || parameter.ConstraintTypes.Any(t => t.IsValueType || t.FullName is "System.ValueType" or "System.Enum")
                || call.Operands.Count < 4 || !ReferenceEquals(call.Operands[2], receiver)) return null;
            var offset = target.Addend - vtableOffset;
            var objectType = method.AppContext.SystemTypes.SystemObjectType;
            if (offset < 0 || offset % invokeDataSize != 0 || offset / invokeDataSize >= (objectType.Definition?.VtableCount ?? 0)
                || ResolveVTableSlot(method.AppContext, objectType, (int)(offset / invokeDataSize)) is not { IsVirtual: true } declaration) return null;
            // The hidden MethodInfo follows this and the declared arguments, not an arbitrary stale register.
            var infoPosition = 3 + declaration.Parameters.Count;
            return infoPosition < call.Operands.Count && ProvenSlotLoad(call.Operands[infoPosition]) is { } info
                && ReferenceEquals(info.Base, klass) && info.Addend == target.Addend + pointerSize ? objectType : null;
        }

        MemoryOperand? ProvenSlotLoad(IOperand operand) => operand switch
        {
            MemoryOperand { Index: null, Scale: 0 } direct => direct,
            LocalVariable local when uniqueDefinitions.TryGetValue(local, out var definition)
                && definition is { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Index: null, Scale: 0 } memory] } => memory,
            _ => null,
        };

        MemoryOperand? SlotLoad(IOperand operand) => operand switch
        {
            MemoryOperand { Index: null, Scale: 0 } inlined => inlined,
            LocalVariable local when loads.TryGetValue(local, out var load) => load,
            _ => null
        };
    }

    private static Dictionary<string, LocalVariable> TypedSlotVersions(MethodAnalysisContext method)
    {
        var result = new Dictionary<string, LocalVariable>();
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            foreach (var operand in instruction.Operands)
            {
                var local = operand switch
                {
                    LocalVariable l => l,
                    AddressOf { Target: LocalVariable a } => a,
                    FieldReference { Local: { } f } => f,
                    _ => null
                };
                if (local is { Type: { IsValueType: true } } && SlotName(local) is { } name && !result.ContainsKey(name))
                    result[name] = local;
            }
        }

        return result;
    }

    private static string? SlotName(LocalVariable local)
    {
        var name = local.Register.Name ?? "";
        if (!name.StartsWith("stack_", System.StringComparison.Ordinal))
            return null;
        var version = name.IndexOf("_v", 6, System.StringComparison.Ordinal);
        return version < 0 ? name : name[..version];
    }

    internal static MethodAnalysisContext? ResolveVTableSlot(ApplicationAnalysisContext appContext, TypeAnalysisContext type, int slot)
    {
        // an array class's vtable starts with System.Array's (the element-typed interface methods follow it)
        if (type is SzArrayTypeAnalysisContext && Model.MetadataQueryIndex.GetOrCreate(appContext).FindType("System.Array") is { } arrayType)
            type = arrayType;

        var definition = (type as GenericInstanceTypeAnalysisContext)?.GenericType.Definition ?? type.Definition;

        if (definition == null || slot >= definition.VtableCount)
            return null;

        if (appContext.ResolveContextForMethod(definition.VTable[slot]) is { } implementation)
            return implementation;

        // an abstract method has no implementation, try to resolve it (a generic instance keeps its methods on the
        // generic definition: ArrayPool<byte>.Rent is ArrayPool<T>.Rent)
        for (var declarer = type; declarer != null; declarer = declarer.BaseType)
        {
            if (declarer.Methods.FirstOrDefault(m => m.Definition?.slot == slot) is { } declaration)
                return declaration;
            if (declarer is GenericInstanceTypeAnalysisContext { GenericType: { } genericDeclarer }
                && genericDeclarer.Methods.FirstOrDefault(m => m.Definition?.slot == slot) is { } genericDeclaration)
                return genericDeclaration;
        }

        return null;
    }

    private static MethodAnalysisContext BaseMethodOf(MethodAnalysisContext method) =>
        method is ConcreteGenericMethodAnalysisContext { BaseMethodContext: { } baseMethod } ? baseMethod : method;

    // The MethodInfo local is defined in the call's block, after the previous call there: a value set up for an
    // earlier call in the same block is just as stale as one from another block
    private static bool SetUpForThisCall(Block block, LocalVariable methodInfo, Instruction call)
    {
        var callIndex = block.Instructions.IndexOf(call);
        for (var i = callIndex - 1; i >= 0; i--)
        {
            var candidate = block.Instructions[i];
            if (candidate.Operands.Count > 0 && ReferenceEquals(candidate.Operands[0], methodInfo) && candidate.IsAssignment)
                return true;
            if (candidate.IsCall || candidate.OpCode == OpCode.IndirectCall)
                return false;
        }

        return false;
    }

    // &stack_X, directly or through the local a lea defined
    private static bool IsStackAddress(MethodAnalysisContext method, IOperand operand)
    {
        if (operand is AddressOf { Target: LocalVariable direct })
            return direct.Register.Name.StartsWith("stack_", System.StringComparison.Ordinal);
        if (operand is not LocalVariable local)
            return false;
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
            if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable defined, AddressOf { Target: LocalVariable slot }] } && ReferenceEquals(defined, local))
                return slot.Register.Name.StartsWith("stack_", System.StringComparison.Ordinal);
        return false;
    }

    internal static RuntimeMethodInfoAnalysisContext? GetMethodInfoArgument(Instruction call)
    {
        var firstArg = call.OpCode == OpCode.CallVoid ? 1 : 2;

        for (var i = call.Operands.Count - 1; i >= firstArg; i--)
        {
            if (AsMethodInfo(call.Operands[i]) is { } methodInfo)
                return methodInfo;
        }

        return null;
    }

    private static RuntimeMethodInfoAnalysisContext? AsMethodInfo(IOperand operand) =>
        operand switch
        {
            RuntimeMethodInfoAnalysisContext methodInfo => methodInfo,
            LocalVariable { Type: RuntimeMethodInfoAnalysisContext methodInfoLocal } => methodInfoLocal,
            _ => null
        };

    private static void HandleKeyFunction(ApplicationAnalysisContext appContext, Instruction instruction, ulong target, BaseKeyFunctionAddresses kFA)
    {
        var method = "";
        if (target == kFA.il2cpp_codegen_initialize_method || target == kFA.il2cpp_codegen_initialize_runtime_metadata)
        {
            if (appContext.MetadataVersion < 27)
            {
                method = nameof(kFA.il2cpp_codegen_initialize_method);
            }
            else
            {
                method = nameof(kFA.il2cpp_codegen_initialize_runtime_metadata);
            }
        }
        else
        {
            var pairs = kFA.Pairs.ToList();
            var key = pairs.FirstOrDefault(pair => pair.Value == target).Key;
            if (key == null)
                return;
            method = key;
        }

        if (method != "")
        {
            instruction.SetOperand(0, new StringLiteral(method));
        }
    }

    // Because of il2cpp fields (like cctor_finished_or_no_cctor) [local @ reg+offset] sometimes can't be resolved, but this works for now
    private static void ResolveGetter(MethodAnalysisContext method)
    {
        if (!method.Name.StartsWith("get_"))
            return;

        // Default get: Return [this @ reg+offset]
        var instructions = method.ControlFlowGraph!.Instructions;
        if (instructions.Count == 1)
        {
            var instr = instructions[0];

            if (instr.OpCode != OpCode.Return
                || instr.Operands.Count < 1
                || instr.Operands[0] is not MemoryOperand memory
                || memory.Index != null || memory.Scale != 0
                || memory.Base is not LocalVariable local)
                return;

            var fieldName = $"<{method.Name[4..]}>k__BackingField";

            var field = method.DeclaringType!.Fields.Find(f => f.Name == fieldName);
            if (field == null)
                return;

            instr.SetOperand(0, new FieldReference(field, local, (int)memory.Addend));
        }
    }
}
