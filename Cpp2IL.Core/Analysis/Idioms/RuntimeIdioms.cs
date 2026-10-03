using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.Utils;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis.Idioms;

/// <summary>
/// Runtime bookkeeping IL2CPP wraps around managed code, recognised by its data flow rather than its block shape,
/// so it still folds inside a tail-merged state machine where no clean guard region exists.
/// </summary>
public static class RuntimeIdioms
{
    public static readonly IReadOnlyList<Idiom> All = [new ClassInitFlagIsSet(), new WiderFieldByteLane(), new PathDependentOffsetLoad(), new AttributeLookupResultType(), new SoleImplementorField(), new PathSplitFieldRead(), new PackedStructByteLane(), new FakeBoxOnStack(), new PackedConstantFieldStore(), new ValueTypeReceiverFieldAddress(), new WholeStructImmediateStore(), new StructZeroInitCollapse(), new LiteralTableSwitch(), new FieldAddressPhiDereference()];
}

/// <summary>
/// <c>klass->cctor_finished</c> (<c>[klass+0xE0]</c>) is read only to decide whether to run the class initializer,
/// and managed semantics are the same either way: the load reads as "already initialized" (2: finished, no error),
/// which folds the init path whatever shape the compare took (a plain test, or one tail-merged with an unrelated
/// zero test through a phi).
/// </summary>
internal sealed class ClassInitFlagIsSet : Idiom
{
    private const long CctorFinishedOffset = 0xE0;

    public override string Name => "class-init-flag";
    public override bool Anchors(Instruction instruction) =>
        instruction is { OpCode: OpCode.Move, Operands: [LocalVariable, MemoryOperand { Index: null, Scale: 0, Addend: var offset, Base: LocalVariable { Type: RuntimeClassTypeAnalysisContext klass } }] }
        && (RuntimeLayoutContract.Get(klass.AppContext) is { } layout
            ? layout.Offsets.TryGetValue("Il2CppClass.cctor_finished_or_no_cctor", out var confirmed) && offset == confirmed
            : offset == CctorFinishedOffset);
    public override InstructionPattern Pattern { get; } = new InstructionPattern { Operands = { (0, Op.Capture("dst", Op.Local)) } };

    public override bool Rewrite(Instruction anchor, MatchContext context)
    {
        var dst = (LocalVariable)context.Captures["dst"];
        dst.Type = context.Method.AppContext.SystemTypes.SystemInt32Type;
        anchor.SetOperands(dst, new Immediate(2));
        context.Rewrote(anchor);
        return true;
    }
}

/// <summary>
/// A narrow load from inside a wider integer field (<c>ldrb w8, [this+0x26]</c> where the uint lives at 0x24): the
/// compiler reading byte 2 of the field for <c>(byte)(f >> 16)</c>. Rendered as the shift and mask of the field.
/// </summary>
internal sealed class WiderFieldByteLane : Idiom
{
    public override string Name => "wider-field-lane";
    public override bool Anchors(Instruction instruction) =>
        instruction is { OpCode: OpCode.Move, Operands: [LocalVariable or ArrayAccess or FieldReference, MemoryOperand { Index: null, Scale: 0, Base: LocalVariable { Type: { IsValueType: false } } }] };
    public override InstructionPattern Pattern { get; } = new();

    private static int SizeOf(TypeAnalysisContext type) => type.FullName switch
    {
        "System.Int16" or "System.UInt16" or "System.Char" => 2,
        "System.Int32" or "System.UInt32" or "System.Single" => 4,
        "System.Int64" or "System.UInt64" or "System.Double" => 8,
        _ => type.IsEnumType ? 4 : 0
    };

    public override bool Rewrite(Instruction anchor, MatchContext context)
    {
        var memory = (MemoryOperand)anchor.Operands[1];
        var owner = ((LocalVariable)memory.Base!).Type!;
        // never a runtime structure (a klass, a MethodInfo, static storage): their offsets are the runtime's, not a field's
        if (owner is RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext
            or GenericParameterTypeAnalysisContext or ByRefTypeAnalysisContext or PointerTypeAnalysisContext
            || owner.FullName == "System.Object" || owner.FullName.StartsWith("Il2Cpp"))
            return false;

        // the field whose bytes the load falls inside (never at its start: that is an ordinary field read)
        FieldAnalysisContext? covering = null;
        for (var type = owner; type != null && covering == null; type = type.BaseType)
            covering = type.Fields.FirstOrDefault(f => !f.IsStatic && SizeOf(f.FieldType) > 0 && f.Offset < memory.Addend && memory.Addend < f.Offset + SizeOf(f.FieldType));
        if (covering == null)
            return false;

        var delta = (int)(memory.Addend - covering.Offset);
        var remaining = SizeOf(covering.FieldType) - delta;
        var mask = remaining >= 8 ? -1L : (1L << (8 * remaining)) - 1;
        var destination = anchor.Operands[0];
        var fieldValue = context.NewLocal("field", covering.FieldType);
        var shifted = context.NewLocal("shifted", covering.FieldType);
        context.InsertBefore(anchor, new Instruction(-1, OpCode.Move, fieldValue, new FieldReference(covering, (LocalVariable)memory.Base!, covering.Offset)));
        context.InsertBefore(anchor, new Instruction(-1, OpCode.ShiftRight, shifted, fieldValue, new Immediate(8 * delta)));
        anchor.OpCode = OpCode.And;
        anchor.SetOperands(destination, shifted, new Immediate(mask));
        context.Rewrote(anchor);
        return true;
    }
}

/// <summary>
/// <c>cond ? A : B</c> over two fields of the same object (two statics of one class): the compiler selects the
/// field <i>offset</i> on each path and does one load at the merge, <c>[base + phi(108, 112)]</c>. The load is sunk
/// back into the predecessors, one field read each, merged by a phi of the values.
/// </summary>
internal sealed class PathDependentOffsetLoad : Idiom
{
    public override string Name => "path-dependent-offset";
    public override bool Anchors(Instruction instruction) =>
        instruction.Operands.Any(o => o is MemoryOperand { Base: LocalVariable, Index: LocalVariable, Scale: 0 or 1 });
    public override InstructionPattern Pattern { get; } = new();

    public override bool Rewrite(Instruction anchor, MatchContext context)
    {
        for (var i = 0; i < anchor.Operands.Count; i++)
        {
            if (anchor.Operands[i] is not MemoryOperand { Base: LocalVariable baseLocal, Index: LocalVariable offset, Scale: 0 or 1 } memory)
                continue;
            if (context.Definitions.TryGetValue(offset, out var phi) is false || phi.OpCode != OpCode.Phi || !context.HomeBlock.TryGetValue(phi, out var mergeBlock))
                continue;
            if (mergeBlock.Predecessors.Count != phi.Operands.Count - 1 || mergeBlock.Predecessors.Any(p => p.Successors.Count != 1))
                continue;

            // every input a constant offset, and the base defined before the merge (so it is live in every predecessor)
            var constants = new List<long>();
            foreach (var input in phi.Operands.Skip(1))
            {
                var value = input is Immediate immediate ? immediate
                    : context.Definition(input) is { OpCode: OpCode.Move, Operands: [_, Immediate defined] } ? defined : (Immediate?)null;
                if (value == null)
                    break;
                constants.Add(value.Value.Value);
            }
            if (constants.Count != phi.Operands.Count - 1 || constants.Distinct().Count() < 2)
                continue;
            if (context.Definitions.TryGetValue(baseLocal, out var baseDefinition) && !context.Dominates(baseDefinition, mergeBlock.Predecessors[0].Instructions[^1]))
                continue;

            var loaded = new List<IOperand> { context.NewLocal("selected", null) };
            for (var p = 0; p < constants.Count; p++)
            {
                var predecessor = mergeBlock.Predecessors[p];
                var value = context.NewLocal("selected", null);
                var load = new Instruction(-1, OpCode.Move, value, new MemoryOperand(baseLocal, null, memory.Addend + constants[p], 0));
                var terminator = predecessor.Instructions.Count > 0 && predecessor.Instructions[^1].OpCode is OpCode.Jump or OpCode.ConditionalJump ? 1 : 0;
                predecessor.Instructions.Insert(predecessor.Instructions.Count - terminator, load);
                context.HomeBlock[load] = predecessor;
                context.Rewrote(load);
                loaded.Add(value);
            }
            var merged = new Instruction(-1, OpCode.Phi, loaded);
            var lastPhi = mergeBlock.Instructions.FindLastIndex(x => x.OpCode == OpCode.Phi);
            mergeBlock.Instructions.Insert(lastPhi + 1, merged);
            context.HomeBlock[merged] = mergeBlock;
            context.Rewrote(merged);
            anchor.SetOperand(i, loaded[0]);
            context.Rewrote(anchor);
            Logging.Logger.VerboseNewline($"path-dependent offset in {context.Method.DeclaringType?.Name}::{context.Method.Name}: {anchor} over offsets {string.Join(",", constants.Select(c => (memory.Addend + c).ToString("X")))}", "Idiom");
            return true;
        }
        return false;
    }
}

/// <summary>
/// <c>member.GetCustomAttributes(typeof(A), inherit)[0]</c> / <c>GetCustomAttribute(member, typeof(A))</c>: the reflection
/// API types its result as object/object[], but the source cast it to <c>A</c>, and the castclass IL2CPP emitted has
/// been folded away by then. The element (or result) is an <c>A</c>, which lets its fields resolve.
/// </summary>
internal sealed class AttributeLookupResultType : Idiom
{
    public override string Name => "attribute-lookup-type";
    public override bool Anchors(Instruction instruction) =>
        instruction is { OpCode: OpCode.Move, Operands: [LocalVariable { Type: null or { FullName: "System.Object" } }, ArrayAccess or LocalVariable] };
    public override InstructionPattern Pattern { get; } = new();

    public override bool Rewrite(Instruction anchor, MatchContext context)
    {
        var destination = (LocalVariable)anchor.Operands[0];
        var source = anchor.Operands[1] is ArrayAccess access ? access.Array : (LocalVariable)anchor.Operands[1];
        if (context.Definition(source) is not { OpCode: OpCode.Call, Operands: [MethodAnalysisContext { Name: "GetCustomAttributes" or "GetCustomAttribute" } callee, ..] } lookup)
            return false;
        // the attribute type is the typeof argument (a RuntimeTypeHandle-derived Type value, resolved to its class)
        TypeAnalysisContext? attribute = null;
        foreach (var operand in lookup.Operands.Skip(2))
        {
            if (operand is TypeAnalysisContext type)
                attribute = type is RuntimeClassTypeAnalysisContext rc ? rc.RepresentedType : type;
            else if (context.Definition(operand) is { OpCode: OpCode.Call, Operands: [MethodAnalysisContext { Name: "GetTypeFromHandle" }, _, TypeAnalysisContext handle] })
                attribute = handle is RuntimeClassTypeAnalysisContext hrc ? hrc.RepresentedType : handle;
        }
        if (attribute == null || attribute.IsValueType || attribute is GenericParameterTypeAnalysisContext)
            return false;
        if (anchor.Operands[1] is LocalVariable && callee.Name != "GetCustomAttribute")
            return false; // a plain copy of the whole array is still an array
        destination.Type = attribute;
        Logging.Logger.VerboseNewline($"attribute lookup in {context.Method.DeclaringType?.Name}::{context.Method.Name}: {destination} is {attribute.FullName}", "Idiom");
        return true;
    }
}

/// <summary>
/// A successful type test proves the receiver only inside its guarded region. Field offsets
/// alone never prove that an abstract/interface-typed source globally has a concrete type:
/// siblings can have unrelated fields at the same offset and reuse the same SSA source.
/// </summary>
internal sealed class SoleImplementorField : Idiom
{
    public override string Name => "checked-implementor-field";
    public override bool Anchors(Instruction instruction) =>
        instruction.Operands.Any(o => o is MemoryOperand { Base: LocalVariable { Type: { } type }, Index: null, Scale: 0 } && IsOpen(type));
    public override InstructionPattern Pattern { get; } = new();

    private static bool IsOpen(TypeAnalysisContext type) =>
        type is not (RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext or GenericParameterTypeAnalysisContext) && !type.IsValueType
        && (type.IsInterface || (type.DefaultAttributes & System.Reflection.TypeAttributes.Abstract) != 0);

    public override bool Rewrite(Instruction anchor, MatchContext context)
    {
        if (!context.HomeBlock.TryGetValue(anchor, out var useBlock)) return false;
        var index = MetadataQueryIndex.GetOrCreate(context.Method.AppContext);
        for (var operandIndex = 0; operandIndex < anchor.Operands.Count; operandIndex++)
        {
            if (anchor.Operands[operandIndex] is not MemoryOperand
                { Base: LocalVariable { Type: { } open } subject, Index: null, Scale: 0, Addend: >= 0x10 } memory
                || !IsOpen(open) || context.MultiplyDefined.Contains(subject)) continue;
            foreach (var test in context.Cfg.Instructions)
            {
                if (test is not { OpCode: OpCode.IsInst,
                        Operands: [LocalVariable narrowed, TypeAnalysisContext target, LocalVariable tested] }
                    || target.IsValueType || context.MultiplyDefined.Contains(narrowed)
                    || !context.SameValue(subject, anchor, tested, test) || !context.Dominates(test, anchor)
                    || !context.HomeBlock.TryGetValue(test, out var guard)
                    || CastScopeTypePropagation.NonNullSuccessor(guard, guard.Instructions.IndexOf(test), narrowed) is not { } accepted
                    || accepted.Predecessors.Count != 1 || !ReferenceEquals(accepted.Predecessors[0], guard)
                    || !context.BlockDominators.Dominates(accepted, useBlock)
                    || index.FindFieldAtOffset(target, memory.Addend, false) == null) continue;
                // Retain the offset, native access width and source local's declared type. The
                // normal metadata resolver handles the exact field on this tested receiver.
                anchor.SetOperand(operandIndex, new MemoryOperand(narrowed, null, memory.Addend, memory.Scale));
                context.Rewrote(anchor);
                return true;
            }
        }
        return false;
    }
}

/// <summary>
/// <c>if (o is A a) x = a.F; else if (o is B b) x = b.F;</c> where A.F and B.F sit at the same offset: the compiler
/// merges the two reads into one load off the interface-typed object after the type tests. The load is split back
/// onto the paths that established the type (each predecessor guarded by its successful IsInst), and the merge
/// point takes a phi of the per-path field reads.
/// </summary>
internal sealed class PathSplitFieldRead : Idiom
{
    public override string Name => "path-split-field-read";
    public override bool Anchors(Instruction instruction) =>
        instruction is { OpCode: OpCode.Move, Operands: [LocalVariable, MemoryOperand { Base: LocalVariable { Type: { } type }, Index: null, Scale: 0, Addend: >= 0x10 }] }
        && (type.IsInterface || (type.DefaultAttributes & System.Reflection.TypeAttributes.Abstract) != 0) && !type.IsValueType;
    public override InstructionPattern Pattern { get; } = new();

    public override bool Rewrite(Instruction anchor, MatchContext context)
    {
        var destination = (LocalVariable)anchor.Operands[0];
        var memory = (MemoryOperand)anchor.Operands[1];
        var subject = (LocalVariable)memory.Base!;
        if (!context.HomeBlock.TryGetValue(anchor, out var merge) || merge.Predecessors.Count < 2)
            return false;

        var index = MetadataQueryIndex.GetOrCreate(context.Method.AppContext);
        var reads = new List<(Block Path, LocalVariable Narrowed, FieldAnalysisContext Field)>();
        foreach (var path in merge.Predecessors)
        {
            if (Guard(path, subject, anchor, context) is not var (narrowed, tested))
                return false;
            if (index.FindFieldAtOffset(tested, memory.Addend, false) is not { } field)
                return false;
            if (reads.Count > 0 && reads[0].Field.FieldType.FullName != field.FieldType.FullName)
                return false;
            reads.Add((path, narrowed, field));
        }

        // in SSA the paths feed a phi at the merge; out of SSA the destination is simply defined on each path
        var inSsa = context.Method.ControlFlowGraph!.Instructions.Any(i => i.OpCode == OpCode.Phi);
        destination.Type = reads[0].Field.FieldType;
        var inputs = new List<IOperand>();
        Instruction? last = null;
        foreach (var (path, narrowed, field) in reads)
        {
            var value = inSsa ? context.NewLocal("split", field.FieldType) : destination;
            var read = new Instruction(-1, OpCode.Move, value, new FieldReference(field, narrowed, (int)memory.Addend));
            var at = path.Instructions.Count > 0 && path.Instructions[^1].OpCode is OpCode.Jump or OpCode.ConditionalJump ? path.Instructions.Count - 1 : path.Instructions.Count;
            path.Instructions.Insert(at, read);
            inputs.Add(value);
            last = read;
        }

        if (inSsa)
        {
            var phi = new Instruction(-1, OpCode.Phi, [destination, .. inputs]);
            var lastPhi = merge.Instructions.FindLastIndex(i => i.OpCode == OpCode.Phi);
            merge.Instructions.Insert(lastPhi + 1, phi);
            last = phi;
        }
        anchor.OpCode = OpCode.Nop;
        anchor.SetOperands();
        context.Rewrote(last!);
        Logging.Logger.VerboseNewline($"path-split field read in {context.Method.DeclaringType?.Name}::{context.Method.Name}: [{subject}+{memory.Addend:X}] split over {reads.Count} type-tested paths ({string.Join(", ", reads.Select(r => r.Field.DeclaringType?.Name + "." + r.Field.Name))})", "Idiom");
        return true;
    }

    // The type test that guards entry to <paramref name="path"/>: its single predecessor branches on a null check of
    // an IsInst result over the subject, and the edge into the path is the non-null one.
    private static (LocalVariable Narrowed, TypeAnalysisContext Tested)? Guard(Block path, LocalVariable subject, Instruction anchor, MatchContext context)
    {
        if (path.Predecessors.Count != 1)
            return null;
        var decider = path.Predecessors[0];
        if (decider.Instructions.Count == 0 || decider.Instructions[^1] is not { OpCode: OpCode.ConditionalJump, Operands: [Block target, LocalVariable condition] })
            return null;

        // The second guard need not dominate the final merge: look up each guard's
        // definitions where that edge is selected, not at the merged memory read.
        var outer = context.Current;
        try
        {
        context.Current = decider.Instructions[^1];
        var takenIntoPath = ReferenceEquals(target, path);
        var check = context.Definition(condition);
        var negated = false;
        while (check is { OpCode: OpCode.Not, Operands: [_, LocalVariable inner] })
        {
            negated = !negated;
            context.Current = check;
            check = context.Definition(inner);
        }
        if (check is not { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, LocalVariable narrowed, Immediate { Value: 0 }] })
            return null;
        var trueMeansNull = (check.OpCode == OpCode.CheckEqual) != negated;
        var pathIsNonNull = takenIntoPath ? !trueMeansNull : trueMeansNull;
        if (!pathIsNonNull)
            return null;

        context.Current = check;
        if (context.Definition(narrowed) is not { OpCode: OpCode.IsInst, Operands: [_, TypeAnalysisContext tested, LocalVariable testedSubject] } test)
            return null;
        if (!context.SameValue(testedSubject, test, subject, anchor))
            return null;
        return (narrowed, tested);
        }
        finally { context.Current = outer; }
    }
}

/// <summary>
/// A byte-packed struct (<c>Color32</c>) read as one integer and picked apart with shifts and masks: the compiler
/// loads the whole 4-byte value and produces <c>color &amp; 0xFF</c> for <c>color.r</c>, <c>(color &gt;&gt; 8) &amp; 0xFF</c>
/// for <c>color.g</c>, and a bare <c>color &gt;&gt; 24</c> for the top field. Rendered as the field it selects.
/// </summary>
internal sealed class PackedStructByteLane : Idiom
{
    public override string Name => "packed-struct-lane";

    public override bool Anchors(Instruction instruction) =>
        instruction is { OpCode: OpCode.And, Operands: [LocalVariable, _, Immediate { Value: 0xFF or 0xFFFF or 0xFFFFFF }] }
        || instruction is { OpCode: OpCode.ShiftRight or OpCode.ShiftRightUnsigned, Operands: [LocalVariable, _, Immediate { Value: > 0 and < 64 }] }
        // integer arithmetic with the packed struct itself as an operand (the compiler skips a mask the later
        // truncation makes redundant: r0 + (r1 - color1))
        || instruction is { OpCode: OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.Or or OpCode.Xor or OpCode.And or OpCode.ShiftLeft, Operands: [LocalVariable, _, _] }
           && (StructOperand(instruction.Operands[1]) != null || StructOperand(instruction.Operands[2]) != null);

    public override InstructionPattern Pattern { get; } = new();

    private static int SizeOf(TypeAnalysisContext type) => type.FullName switch
    {
        "System.Byte" or "System.SByte" or "System.Boolean" => 1,
        "System.Int16" or "System.UInt16" or "System.Char" => 2,
        "System.Int32" or "System.UInt32" or "System.Single" => 4,
        _ => 0
    };

    // the struct this operand holds, and a local that carries it (inserting a copy when it is a field read)
    private static (TypeAnalysisContext Struct, IOperand Source)? StructOperand(IOperand operand)
        => operand switch
        {
            FieldReference { Field.FieldType: { IsValueType: true } fieldStruct } when SizeOf(fieldStruct) == 0 && fieldStruct.Fields.Count > 1 => (fieldStruct, operand),
            LocalVariable { Type: { IsValueType: true } localStruct } when SizeOf(localStruct) == 0 && localStruct.Fields.Count > 1 => (localStruct, operand),
            _ => null
        };

    public override bool Rewrite(Instruction anchor, MatchContext context)
    {
        var destination = (LocalVariable)anchor.Operands[0];
        long shift;
        int width;
        IOperand subject;
        // the instruction holding the struct operand: the anchor itself, or the shift the mask sits on
        var carrier = anchor;
        var carrierIndex = 1;

        // arithmetic other than a lane mask/shift: the struct operand is read as its whole value
        var isLaneShape = anchor.OpCode is OpCode.ShiftRight or OpCode.ShiftRightUnsigned
            || anchor is { OpCode: OpCode.And, Operands: [_, _, Immediate { Value: 0xFF or 0xFFFF or 0xFFFFFF }] };
        if (!isLaneShape)
        {
            carrierIndex = StructOperand(anchor.Operands[1]) != null ? 1 : 2;
            if (StructOperand(anchor.Operands[carrierIndex]) is not var (arithmeticStruct, arithmeticSource))
                return false;
            return ReadWholeValue(anchor, carrierIndex, arithmeticStruct, arithmeticSource, context);
        }

        if (anchor.OpCode == OpCode.And)
        {
            width = (int)(((Immediate)anchor.Operands[2]).Value switch { 0xFF => 1, 0xFFFF => 2, _ => 3 });
            subject = anchor.Operands[1];
            shift = 0;

            if (StructOperand(subject) == null && subject is LocalVariable masked
                && context.Definition(masked) is { OpCode: OpCode.ShiftRight or OpCode.ShiftRightUnsigned, Operands: [_, var shifted, Immediate shiftAmount] } shiftDefinition)
            {
                subject = shifted;
                shift = shiftAmount.Value;
                carrier = shiftDefinition;
            }
        }
        else
        {
            subject = anchor.Operands[1];
            shift = ((Immediate)anchor.Operands[2]).Value;
            width = -1; // a bare shift keeps everything above it

            // a shift feeding a lane mask is that mask's business: it picks the lane once the mask is the anchor
            if (context.DistinctReaders(destination).Any(r => r is { OpCode: OpCode.And, Operands: [_, _, Immediate { Value: 0xFF or 0xFFFF or 0xFFFFFF }] }))
                return false;
        }

        if (StructOperand(subject) is not var (structType, source))
            return false;

        // a shift that is not a whole lane (color >> 6 in a fixed-point channel multiply) is arithmetic on the packed value
        if (shift % 8 != 0)
            return carrier.Operands.Count > carrierIndex && ReferenceEquals(carrier.Operands[carrierIndex], subject)
                && ReadWholeValue(carrier, carrierIndex, structType, source, context);

        var offset = shift / 8;
        var structSize = TypeSizes.UnboxedSize(structType, context.Method.AppContext.Binary.PointerSizeBytes);
        var laneWidth = width < 0 ? (int)(structSize - offset) : width;

        LocalVariable Holder(Instruction before)
        {
            if (source is LocalVariable existing)
                return existing;
            var holder = context.NewLocal("packed", structType);
            context.InsertBefore(before, new Instruction(-1, OpCode.Move, holder, source));
            return holder;
        }

        // the field at that offset with exactly that width: an explicit-layout struct overlays a whole-value field
        // on its first lane (Color32.rgba over Color32.r), so the offset alone does not pick the lane
        var lane = laneWidth > 0 ? structType.Fields.FirstOrDefault(f => !f.IsStatic && f.BackingData?.FieldOffset == offset && SizeOf(f.FieldType) == laneWidth) : null;
        if (lane != null)
        {
            var holder = Holder(anchor);
            destination.Type = lane.FieldType;
            anchor.OpCode = OpCode.Move;
            anchor.SetOperands(destination, new FieldReference(lane, holder, (int)offset));
            context.Rewrote(anchor);
            Logging.Logger.VerboseNewline($"packed struct lane in {context.Method.DeclaringType?.Name}::{context.Method.Name}: {structType.Name} byte {offset} is {lane.Name}", "Idiom");
            return true;
        }

        // no lane of that shape (a bare shift whose low byte alone is consumed after truncation): the shift/mask
        // stays, on the struct's whole-value integer field (Color32.rgba), which makes it integer arithmetic
        if (carrier.Operands.Count <= carrierIndex || !ReferenceEquals(carrier.Operands[carrierIndex], subject))
            return false;
        return ReadWholeValue(carrier, carrierIndex, structType, source, context);
    }

    // replaces the struct operand at <paramref name="index"/> of <paramref name="carrier"/> with a read of the
    // struct's whole-value integer field, when it has one
    private static bool ReadWholeValue(Instruction carrier, int index, TypeAnalysisContext structType, IOperand source, MatchContext context)
    {
        var structSize = TypeSizes.UnboxedSize(structType, context.Method.AppContext.Binary.PointerSizeBytes);
        var whole = structType.Fields.FirstOrDefault(f => !f.IsStatic && f.BackingData?.FieldOffset == 0 && SizeOf(f.FieldType) == structSize
            && f.FieldType.FullName is "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64");
        if (whole == null)
            return false;

        LocalVariable holder;
        if (source is LocalVariable existing)
            holder = existing;
        else
        {
            holder = context.NewLocal("packed", structType);
            context.InsertBefore(carrier, new Instruction(-1, OpCode.Move, holder, source));
        }

        var packedValue = context.NewLocal("packedValue", whole.FieldType);
        context.InsertBefore(carrier, new Instruction(-1, OpCode.Move, packedValue, new FieldReference(whole, holder, 0)));
        carrier.SetOperand(index, packedValue);
        context.Rewrote(carrier);
        Logging.Logger.VerboseNewline($"packed struct value in {context.Method.DeclaringType?.Name}::{context.Method.Name}: {structType.Name} read as {whole.Name} for {carrier.OpCode}", "Idiom");
        return true;
    }
}

/// <summary>
/// A value type's virtual/interface method called on the value (<c>enumValue.ToString()</c>): IL2CPP fakes the box on
/// the stack (<c>Il2CppFakeBox&lt;T&gt;</c>) - the klass pointer at the slot, the monitor after it, the value at +0x10 -
/// and passes the slot's address as the receiver. Rendered as a real box of the value.
/// </summary>
internal sealed class FakeBoxOnStack : Idiom
{
    private const long ValueOffset = 0x10;

    public override string Name => "fake-box-on-stack";

    public override bool Anchors(Instruction instruction) =>
        instruction is { OpCode: OpCode.Move, Operands: [LocalVariable header, var klass] } && FrameSlots.OffsetOf(header) != null && BoxedTypeOf(klass) != null;

    public override InstructionPattern Pattern { get; } = new();

    // the klass written into the header: typeof(T) directly, or a register holding it (a hoisted typeof)
    private static TypeAnalysisContext? BoxedTypeOf(IOperand klass) => klass switch
    {
        TypeAnalysisContext { IsValueType: true } direct => direct,
        LocalVariable { Type: RuntimeClassTypeAnalysisContext { RepresentedType: { IsValueType: true } represented } } => represented,
        _ => null,
    };

    public override bool Rewrite(Instruction anchor, MatchContext context)
    {
        var header = (LocalVariable)anchor.Operands[0];
        if (BoxedTypeOf(anchor.Operands[1]) is not { } boxedType || FrameSlots.OffsetOf(header) is not { } headerOffset)
            return false;
        var headerName = header.Register.Name;
        var valueName = FrameSlots.At(context.Method, header, ValueOffset)?.Register.Name;
        if (valueName == null)
            return false;

        // the receiver/argument uses of the header slot's address, and the stores that filled the value slot
        var instructions = context.Method.ControlFlowGraph!.Instructions.ToList();
        var rewritten = false;
        foreach (var call in instructions)
        {
            if (!call.IsCall && call.OpCode != OpCode.IndirectCall)
                continue;

            for (var i = 1; i < call.Operands.Count; i++)
            {
                if (StackBoxEvidence.AddressedLocal(call.Operands[i], context) is not { } addressed
                    || addressed.Register.Name != headerName || !StackBoxEvidence.HeaderReachesCall(anchor, call, headerOffset, context))
                    continue;

                // the value stored into the box, by the nearest store to the value slot ahead of the call
                var block = context.HomeBlock[call];
                var at = block.Instructions.IndexOf(call);
                Instruction? store = null;
                for (var back = at - 1; back >= 0 && store == null; back--)
                    if (block.Instructions[back] is { OpCode: OpCode.Move, Operands: [LocalVariable slot, _] } candidate && slot.Register.Name == valueName)
                        store = candidate;
                store ??= instructions.LastOrDefault(x => x is { OpCode: OpCode.Move, Operands: [LocalVariable slot, _] } && slot.Register.Name == valueName && context.Dominates(x, call));
                if (store == null)
                    continue;

                var boxed = context.NewLocal("boxed", context.Method.AppContext.SystemTypes.SystemObjectType);
                var valueOperand = store.Operands[1];
                if (valueOperand is LocalVariable valueLocal)
                    LocalVariables.SetTypeIfUnknown(valueLocal, boxedType);
                context.InsertBefore(call, new Instruction(-1, OpCode.Box, boxed, boxedType, valueOperand));
                call.SetOperand(i, boxed);
                rewritten = true;
                Logging.Logger.VerboseNewline($"fake box in {context.Method.DeclaringType?.Name}::{context.Method.Name}: {boxedType.Name} boxed on the stack at {headerName} for {call.Operands[0]}", "Idiom");
            }
        }

        if (!rewritten)
            return false;

        // the header write is the box's bookkeeping; the value store stays (the box reads it) and dies if unread
        anchor.OpCode = OpCode.Nop;
        anchor.SetOperands();
        context.Rewrote(anchor);
        return true;
    }
}


/// <summary>
/// Two adjacent 4-byte fields assigned constants in one 8-byte store (<c>mov x8, #0x44DD0600FFFFFF62; str x8, [x19, #0x30]</c>
/// for <c>a = -158; b = 1768.19f</c>): the store lands on the first field with a 64-bit immediate, which is really
/// both fields' values side by side.
/// </summary>
internal sealed class PackedConstantFieldStore : Idiom
{
    public override string Name => "packed-constant-field-store";
    public override InstructionPattern Pattern { get; } = new();
    public override bool Anchors(Instruction instruction) =>
        instruction is { OpCode: OpCode.Move, Operands: [FieldReference { Field.FieldType: var type }, Immediate { Value: var value }] }
        && IsFourByte(type) && (value is > int.MaxValue or < int.MinValue);

    private static bool IsFourByte(TypeAnalysisContext type) => type.FullName is "System.Int32" or "System.UInt32" or "System.Single" || type.IsEnumType;

    public override bool Rewrite(Instruction anchor, MatchContext context)
    {
        var target = (FieldReference)anchor.Operands[0];
        var value = ((Immediate)anchor.Operands[1]).Value;
        var next = target.Field.DeclaringType?.Fields.FirstOrDefault(f => f.IsStatic == target.Field.IsStatic && f.Offset == target.Field.Offset + 4 && IsFourByte(f.FieldType));
        if (next == null)
            return false;
        anchor.SetOperands(target, Constant(target.Field.FieldType, unchecked((int)(uint)(value & 0xFFFF_FFFF))));
        context.Rewrote(anchor);
        context.InsertAfter(anchor, new Instruction(-1, OpCode.Move, new FieldReference(next, target.Local, next.Offset), Constant(next.FieldType, unchecked((int)(uint)((value >> 32) & 0xFFFF_FFFF)))));
        Logging.Logger.VerboseNewline($"packed constant store: {target.Field.Name} / {next.Name} in {context.Method.DeclaringType?.Name}::{context.Method.Name}", "Idiom");
        return true;
    }

    private static IOperand Constant(TypeAnalysisContext type, int bits) =>
        type.FullName == "System.Single" ? new FloatLiteral(System.BitConverter.Int32BitsToSingle(bits)) : new Immediate(bits);
}


/// <summary>
/// An instance method of a value type called on a field: IL2CPP passes the field's address as <c>this</c>
/// (<c>add x0, x19, #0x28; bl UInt64.ToString</c>), which reads as pointer arithmetic (<c>this + 40</c>, typed as the
/// struct) until it is written as the field address <c>&amp;this.field</c> (ldflda) the call wants.
/// </summary>
internal sealed class ValueTypeReceiverFieldAddress : Idiom
{
    public override string Name => "value-type-receiver-field-address";
    public override InstructionPattern Pattern { get; } = new();
    public override bool Anchors(Instruction instruction) =>
        instruction is { OpCode: OpCode.Call or OpCode.CallVoid, Operands: [MethodAnalysisContext, ..] };

    public override bool Rewrite(Instruction anchor, MatchContext context)
    {
        var callee = (MethodAnalysisContext)anchor.Operands[0];
        var thisIndex = anchor.OpCode == OpCode.CallVoid ? 1 : 2;
        var changed = false;
        // the receiver of a value-type instance method, and every by-ref (ref/out) parameter, take a field's address
        if (!callee.IsStatic && callee.DeclaringType is { IsValueType: true, IsEnumType: false } receiverType)
            changed |= RewriteOperand(anchor, thisIndex, receiverType, context);
        var firstParameter = thisIndex + (callee.IsStatic ? 0 : 1);
        for (var p = 0; p < callee.Parameters.Count && firstParameter + p < anchor.Operands.Count; p++)
            if (callee.Parameters[p].ParameterType is ByRefTypeAnalysisContext { ElementType: { } referenced })
                changed |= RewriteOperand(anchor, firstParameter + p, referenced, context);
        if (changed)
            context.Rewrote(anchor);
        return changed;
    }

    private static bool RewriteOperand(Instruction anchor, int index, TypeAnalysisContext expected, MatchContext context)
    {
        if (anchor.Operands[index] is not LocalVariable receiver)
            return false;
        var callee = (MethodAnalysisContext)anchor.Operands[0];
        var thisIndex = index;
        // &array[i]: the element address (array data at +0x20, element i at its stride) passed as this / by ref
        if (context.Definition(receiver) is { OpCode: OpCode.Add, Operands: [_, LocalVariable dataStart, var elementOffset] } elementAdd
            && context.Definition(dataStart) is { OpCode: OpCode.Add, Operands: [_, LocalVariable arrayLocal, Immediate { Value: 32 }] }
            && context.TypeOf(arrayLocal) is SzArrayTypeAnalysisContext { ElementType: { } elementType } && elementType.FullName == expected.FullName)
        {
            var elementSize = TypeSizes.UnboxedSize(elementType, 8);
            IOperand? elementIndex = elementSize == 1 ? elementOffset : null;
            if (elementIndex == null && elementOffset is LocalVariable scaledOffset)
            {
                if (context.Definition(scaledOffset) is { OpCode: OpCode.ShiftLeft, Operands: [_, var shiftedIndex, Immediate { Value: var shift }] } && 1L << (int)shift == elementSize)
                    elementIndex = shiftedIndex;
                else if (context.Definition(scaledOffset) is { OpCode: OpCode.Multiply, Operands: [_, var multipliedIndex, Immediate { Value: var factor }] } && factor == elementSize)
                    elementIndex = multipliedIndex;
            }
            if (elementIndex == null && elementOffset is Immediate { Value: var constantOffset } && elementSize > 0 && constantOffset % elementSize == 0)
                elementIndex = new Immediate(constantOffset / elementSize);
            if (elementIndex != null)
            {
                anchor.SetOperand(thisIndex, new AddressOf(new ArrayAccess(arrayLocal, elementIndex)));
                context.Rewrote(anchor);
                context.DropIfUnused(receiver);
                Logging.Logger.VerboseNewline($"value-type receiver: &{arrayLocal}[{elementIndex}] for {callee.DeclaringType!.Name}.{callee.Name} in {context.Method.DeclaringType?.Name}::{context.Method.Name}", "Idiom");
                return true;
            }
        }
        // obj + offset (a class instance), or &structLocal + offset (a struct on the stack; the compiler may use orr
        // for the add when it knows the low bits are clear)
        if (context.Definition(receiver) is not { OpCode: OpCode.Add or OpCode.Or, Operands: [_, var ownerOperand, Immediate { Value: var offset }] } add || !ReferenceEquals(add.Operands[0], receiver))
            return false;
        LocalVariable owner;
        TypeAnalysisContext? ownerType;
        switch (ownerOperand)
        {
            case LocalVariable ownerLocal when add.OpCode == OpCode.Add:
                owner = ownerLocal;
                ownerType = context.TypeOf(owner);
                break;
            case AddressOf { Target: LocalVariable addressed } when context.TypeOf(addressed) is { IsValueType: true, IsEnumType: false } structType:
                owner = addressed;
                ownerType = structType;
                break;
            default:
                return false;
        }
        if (ownerType is null or ByRefTypeAnalysisContext or PointerTypeAnalysisContext || ownerType.FullName == "System.Object")
            return false;
        FieldAnalysisContext? field = null;
        for (var type = ownerType; type != null && field == null; type = type.BaseType)
            field = type.Fields.FirstOrDefault(f => !f.IsStatic && f.Offset == offset && (ReferenceEquals(f.FieldType, expected) || f.FieldType.FullName == expected.FullName));
        if (field == null)
            return false;
        anchor.SetOperand(thisIndex, new AddressOf(new FieldReference(field, owner, field.Offset)));
        context.Rewrote(anchor);
        context.DropIfUnused(receiver);
        Logging.Logger.VerboseNewline($"value-type receiver: &{owner}.{field.Name} for {callee.DeclaringType!.Name}.{callee.Name} in {context.Method.DeclaringType?.Name}::{context.Method.Name}", "Idiom");
        return true;
    }
}


/// <summary>
/// A non-zero constant stored into a struct local as a whole (<c>str w8, [sp+off]</c> lost its width) is a store to
/// the struct's first member: <c>stateMachine.&lt;&gt;1__state = -1</c>, not <c>stateMachine = (T)(-1)</c>.
/// </summary>
internal sealed class WholeStructImmediateStore : Idiom
{
    public override string Name => "whole-struct-immediate-store";
    public override InstructionPattern Pattern { get; } = new();
    public override bool Anchors(Instruction instruction) =>
        instruction is { OpCode: OpCode.Move, Operands: [LocalVariable { Type: { IsValueType: true, IsEnumType: false } type }, Immediate { Value: var value }] }
        && type is not (GenericParameterTypeAnalysisContext or ByRefTypeAnalysisContext or PointerTypeAnalysisContext) && !type.FullName.StartsWith("System.")
        // a zero into a struct wider than one store is a zero store to its first member, not default(T) (which would
        // wipe the members already assigned); only a struct that fits one register can be zeroed whole this way
        && (value != 0 || TypeSizes.UnboxedSize(type, 8) > 8);

    public override bool Rewrite(Instruction anchor, MatchContext context)
    {
        var local = (LocalVariable)anchor.Operands[0];
        var value = ((Immediate)anchor.Operands[1]).Value;
        var first = local.Type!.Fields.FirstOrDefault(f => !f.IsStatic && f.Offset == 0);
        if (first == null || !(first.FieldType.IsEnumType || first.FieldType.FullName is "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" or "System.Boolean" or "System.Single"))
            return false;
        IOperand constant = first.FieldType.FullName == "System.Single" ? new FloatLiteral(System.BitConverter.Int32BitsToSingle(unchecked((int)value))) : new Immediate(value);
        anchor.SetOperands(new FieldReference(first, local, 0), constant);
        context.Rewrote(anchor);
        return true;
    }
}


/// <summary>
/// <c>x = default(T)</c> / <c>new T()</c> on a struct (initobj) is compiled to one zero store per member, also for a
/// struct nested in another (<c>this._pos._x = 0; this._pos._y = 0; ...</c> through a by-ref holder). A run of zero
/// stores that covers every member of one struct value collapses back to the single default assignment; a partial
/// run (a genuine field initializer) is left alone.
/// </summary>
internal sealed class StructZeroInitCollapse : Idiom
{
    public override string Name => "struct-zero-init";
    public override InstructionPattern Pattern { get; } = new();
    public override bool Anchors(Instruction instruction) =>
        instruction is { OpCode: OpCode.Move, Operands: [FieldReference { Field.IsStatic: false }, Immediate { Value: 0 } or FloatLiteral { Value: 0f } or DoubleLiteral { Value: 0d }] };

    private static bool IsZero(IOperand operand) => operand is Immediate { Value: 0 } or FloatLiteral { Value: 0f } or DoubleLiteral { Value: 0d };

    // the struct value a member store targets: (struct type, key operand): a struct-typed local, or a struct field
    // of an owner reached through a by-ref holder (nested = &owner.field)
    private static (TypeAnalysisContext Type, IOperand Value)? StructOf(FieldReference target, MatchContext context)
    {
        if (target.Local is not { } holder)
            return null;
        var declaring = target.Field.DeclaringType;
        if (declaring is not { IsValueType: true, IsEnumType: false })
            return null;
        if (context.TypeOf(holder) is { IsValueType: true } localType && localType is not (ByRefTypeAnalysisContext or PointerTypeAnalysisContext) && localType.FullName == declaring.FullName)
            return (declaring, holder);
        if (context.Definition(holder) is { OpCode: OpCode.Move, Operands: [_, AddressOf { Target: FieldReference outer }] } && outer.Field.FieldType.FullName == declaring.FullName)
            return (declaring, outer);
        return null;
    }

    // no write to the local or any of its members reaches the anchor
    private static bool IsFresh(LocalVariable local, Instruction anchor, MatchContext context)
    {
        foreach (var block in context.Cfg.Blocks)
            foreach (var instruction in block.Instructions)
            {
                if (ReferenceEquals(instruction, anchor) || instruction.OpCode == OpCode.Nop)
                    continue;
                // other zero stores are part of the same initialization
                if (instruction is { OpCode: OpCode.Move, Operands: [FieldReference, var zero] } && IsZero(zero))
                    continue;
                var writes = instruction.Destination is LocalVariable d && ReferenceEquals(d, local)
                             || instruction.Destination is FieldReference { Local: { } fl } && ReferenceEquals(fl, local)
                             || instruction is { OpCode: OpCode.Move, Operands: [FieldReference { Local: { } holder }, _] } && context.Definition(holder) is { OpCode: OpCode.Move, Operands: [_, AddressOf { Target: FieldReference { Local: { } inner } }] } && ReferenceEquals(inner, local)
                             || instruction.Operands.Skip(1).Any(o => o is AddressOf { Target: LocalVariable al } && ReferenceEquals(al, local) || o is AddressOf { Target: FieldReference { Local: { } afl } } && ReferenceEquals(afl, local));
                if (writes && (ReferenceEquals(block, context.HomeBlock[anchor]) ? block.Instructions.IndexOf(instruction) < block.Instructions.IndexOf(anchor) : context.Dominates(instruction, anchor)))
                    return false;
            }
        return true;
    }

    private static bool SameValue(IOperand a, IOperand b, MatchContext context) =>
        a is FieldReference fa && b is FieldReference fb
            ? ReferenceEquals(fa.Field, fb.Field) && (fa.Local == null && fb.Local == null || fa.Local != null && fb.Local != null && Op.SameValue(fa.Local, fb.Local, context))
            : Op.SameValue(a, b, context);

    public override bool Rewrite(Instruction anchor, MatchContext context)
    {
        var first = (FieldReference)anchor.Operands[0];
        if (StructOf(first, context) is not var (structType, value))
        {
            Logging.Logger.VerboseNewline($"struct zero init: {anchor} has no struct value (holder {first.Local} type {context.TypeOf(first.Local)?.FullName} def {(first.Local == null ? "-" : context.Definition(first.Local)?.ToString())})", "Idiom");
            return false;
        }
        var members = structType.Fields.Where(f => !f.IsStatic).ToList();
        if (members.Count < 2)
            return false;
        var block = context.HomeBlock[anchor];
        var start = block.Instructions.IndexOf(anchor);

        // the run of zero stores into this struct's members from the anchor on (other instructions may sit between
        // them, but nothing that reads or writes the struct otherwise)
        var stores = new List<(Instruction Store, FieldAnalysisContext Member)>();
        for (var i = start; i < block.Instructions.Count && stores.Count < members.Count; i++)
        {
            var instruction = block.Instructions[i];
            if (instruction is { OpCode: OpCode.Move, Operands: [FieldReference target, var stored] } && IsZero(stored)
                && StructOf(target, context) is var (type, other) && type.FullName == structType.FullName && SameValue(other, value, context))
            {
                stores.Add((instruction, target.Field));
                continue;
            }
            if (instruction.OpCode is OpCode.Nop || instruction is { OpCode: OpCode.Move, Operands: [LocalVariable { Register.Name: "NESTED" }, AddressOf] })
                continue;
            if (instruction.OpCode is OpCode.Call or OpCode.CallVoid or OpCode.Jump or OpCode.ConditionalJump or OpCode.Return or OpCode.Throw)
                break;
            // a read or write of the struct in between ends the run
            if (instruction.Operands.Any(o => o is FieldReference f && StructOf(f, context) is var (t2, v2) && t2.FullName == structType.FullName && SameValue(v2, value, context)
                                            || o is LocalVariable l && ReferenceEquals(l, value) || o is AddressOf { Target: var at } && SameValue(at, value, context)))
                break;
        }
        // a struct local that nothing wrote before this point is default(T) already (C# zero-initializes locals):
        // its zero member stores are the compiler's initobj leftovers after dead-store elimination and say nothing
        // the struct local these stores initialize: the value itself, or the local a nested struct field belongs to
        var root = value as LocalVariable ?? (value is FieldReference { Local: { } outerLocal } && context.TypeOf(outerLocal) is { IsValueType: true } and not (ByRefTypeAnalysisContext or PointerTypeAnalysisContext) ? outerLocal : null);
        if (stores.Select(s => s.Member.Offset).Distinct().Count() != members.Count && root is { } freshLocal && IsFresh(freshLocal, anchor, context))
        {
            foreach (var (store, _) in stores)
            {
                store.OpCode = OpCode.Nop;
                store.SetOperands();
                context.Rewrote(store);
            }
            Logging.Logger.VerboseNewline($"struct zero init: dropped {stores.Count} zero stores into fresh {freshLocal} in {context.Method.DeclaringType?.Name}::{context.Method.Name}", "Idiom");
            return true;
        }
        if (stores.Select(s => s.Member.Offset).Distinct().Count() != members.Count)
        {
            Logging.Logger.VerboseNewline($"struct zero init: {value} ({structType.Name}) covered {stores.Count}/{members.Count}: {string.Join(",", stores.Select(s => s.Member.Name))}", "Idiom");
            return false;
        }

        // every member zeroed: one default assignment
        IOperand destination = value is FieldReference outer ? new FieldReference(outer.Field, outer.Local, outer.Offset) : value;
        anchor.SetOperands(destination, new Immediate(0));
        context.Rewrote(anchor);
        foreach (var (store, _) in stores)
        {
            if (ReferenceEquals(store, anchor))
                continue;
            store.OpCode = OpCode.Nop;
            store.SetOperands();
            context.Rewrote(store);
        }
        Logging.Logger.VerboseNewline($"struct zero init: {destination} = default({structType.Name}) from {stores.Count} member stores in {context.Method.DeclaringType?.Name}::{context.Method.Name}", "Idiom");
        return true;
    }
}


/// <summary>
/// <c>switch (e) { case 0: return "a"; case 1: return "b"; ... default: return ""; }</c> compiles to a table of
/// pointers to the string literal slots (<c>[[TABLE + e*8]]</c>) with the out-of-range path pointing at
/// <c>String.Empty</c> (<c>&amp;klass-&gt;static_fields</c>); both paths meet in a phi that is dereferenced twice. The
/// table is read from the binary and written as <c>new string[] { "a", "b", ... }[e]</c>, the static path as the
/// static field, each in its own predecessor, merged by a phi of strings.
/// </summary>
internal sealed class LiteralTableSwitch : Idiom
{
    public override string Name => "literal-table-switch";
    public override InstructionPattern Pattern { get; } = new();
    public override bool Anchors(Instruction instruction) =>
        instruction is { OpCode: OpCode.Move, Operands: [LocalVariable, MemoryOperand { Base: LocalVariable, Index: null, Addend: 0 }] };

    public override bool Rewrite(Instruction anchor, MatchContext context)
    {
        var slot = (LocalVariable)anchor.Operands[0];
        var pointer = (LocalVariable)((MemoryOperand)anchor.Operands[1]).Base!;
        if (context.Definition(pointer) is not { OpCode: OpCode.Phi } phi || !context.HomeBlock.TryGetValue(phi, out var join) || !ReferenceEquals(join, context.HomeBlock[anchor]))
            return false;
        Logging.Logger.VerboseNewline($"literal table switch: candidate {anchor} phi {phi}", "Idiom");
        // the second dereference: the string itself
        if (context.DistinctReaders(slot) is not [var second] || !(second is { OpCode: OpCode.Move, Operands: [LocalVariable, MemoryOperand { Base: var b1, Index: null, Addend: 0 }] } && ReferenceEquals(b1, slot)
                                                                     || second is { OpCode: OpCode.Return, Operands: [MemoryOperand { Base: var b2, Index: null, Addend: 0 }] } && ReferenceEquals(b2, slot)))
            return false;
        if (context.DistinctReaders(pointer).Count != 1 || phi.Operands.Count != 1 + join.Predecessors.Count)
            return false;

        var app = context.Method.AppContext;
        var stringType = app.SystemTypes.SystemStringType;
        var values = new List<IOperand>();
        var inserted = new List<(Block Block, List<Instruction> Instructions)>();
        for (var i = 0; i < join.Predecessors.Count; i++)
        {
            var input = phi.Operands[1 + i];
            var definition = input is LocalVariable inputLocal ? context.Definition(inputLocal) : null;
            var list = new List<Instruction>();
            switch (definition)
            {
                // &klass->static_fields: the type's first static field (String.Empty)
                case { OpCode: OpCode.Add, Operands: [_, var klassOperand, Immediate { Value: var staticOffset }] }
                    when staticOffset == RuntimeLayoutContract.Offset(app, "Il2CppClass.static_fields", 0xB8)
                         && (klassOperand is TypeAnalysisContext || klassOperand is LocalVariable { Type: RuntimeClassTypeAnalysisContext }):
                {
                    var klass = klassOperand as TypeAnalysisContext ?? ((RuntimeClassTypeAnalysisContext)((LocalVariable)klassOperand).Type!).RepresentedType;
                    // only String.Empty is expected here, and it is the empty literal
                    if (klass.FullName != "System.String")
                        return false;
                    var value = context.NewLocal("literal", stringType);
                    list.Add(new Instruction(-1, OpCode.Move, value, new StringLiteral("")));
                    values.Add(value);
                    break;
                }
                // TABLE + index * 8
                case { OpCode: OpCode.Add, Operands: [_, var a, var b] } when TableAndIndex(a, b, context) is var (table, index):
                {
                    var literals = ReadTable(table, index, context);
                    if (literals == null)
                        return false;
                    var arrayType = new SzArrayTypeAnalysisContext(stringType);
                    var array = context.NewLocal("literals", arrayType);
                    list.Add(new Instruction(-1, OpCode.NewArr, array, arrayType, new Immediate(literals.Count)));
                    for (var k = 0; k < literals.Count; k++)
                        list.Add(new Instruction(-1, OpCode.Move, new ArrayAccess(array, new Immediate(k)), new StringLiteral(literals[k])));
                    var value = context.NewLocal("literal", stringType);
                    list.Add(new Instruction(-1, OpCode.Move, value, new ArrayAccess(array, index)));
                    values.Add(value);
                    break;
                }
                default:
                    Logging.Logger.VerboseNewline($"literal table switch: input {input} := {definition} not a table or static path", "Idiom");
                    return false;
            }
            inserted.Add((join.Predecessors[i], list));
        }

        foreach (var (block, list) in inserted)
        {
            var last = block.Instructions[^1];
            var terminator = last.OpCode is OpCode.Jump or OpCode.ConditionalJump ? last : null;
            foreach (var instruction in list)
            {
                if (terminator != null)
                    context.InsertBefore(terminator, instruction);
                else
                    context.InsertAfter(last, instruction);
                last = terminator == null ? instruction : last;
            }
        }
        var merged = context.NewLocal("literal", stringType);
        var newPhi = new Instruction(-1, OpCode.Phi, [merged, .. values]);
        var lastPhi = join.Instructions.LastOrDefault(i => i.OpCode == OpCode.Phi);
        if (lastPhi != null)
            context.InsertAfter(lastPhi, newPhi);
        else
        {
            join.Instructions.Insert(0, newPhi);
            context.HomeBlock[newPhi] = join;
            context.Rewrote(newPhi);
        }
        if (second.OpCode == OpCode.Return)
            second.SetOperands(merged);
        else
        {
            second.SetOperands(second.Operands[0], merged);
            if (second.Operands[0] is LocalVariable result && result.Type == null)
                result.Type = stringType;
        }
        context.Rewrote(second);
        anchor.OpCode = OpCode.Nop;
        anchor.SetOperands();
        context.Rewrote(anchor);
        context.DropIfUnused(pointer);
        Logging.Logger.VerboseNewline($"literal table switch: {values.Count} paths in {context.Method.DeclaringType?.Name}::{context.Method.Name}", "Idiom");
        return true;
    }

    // (TABLE address, index operand) from `TABLE + (index << 3)` in either order
    private static (ulong Table, IOperand Index)? TableAndIndex(IOperand a, IOperand b, MatchContext context)
    {
        foreach (var (tableSide, scaledSide) in new[] { (a, b), (b, a) })
        {
            // the table address: an immediate, or the still-separate page + offset of an adrp/add pair
            long table;
            if (tableSide is Immediate { Value: > 0x10000 and var direct })
                table = direct;
            else if (tableSide is LocalVariable pageLocal && context.Definition(pageLocal) is { OpCode: OpCode.Add, Operands: [_, Immediate { Value: > 0x10000 and var page }, Immediate { Value: var offset }] })
                table = page + offset;
            else
                continue;
            if (scaledSide is not LocalVariable scaled)
                continue;
            var scaledDefinition = context.Definition(scaled);
            if (scaledDefinition is { OpCode: OpCode.ShiftLeft, Operands: [_, var shifted, Immediate { Value: 3 }] })
                return ((ulong)table, shifted);
            if (scaledDefinition is { OpCode: OpCode.Multiply, Operands: [_, var multiplied, Immediate { Value: 8 }] })
                return ((ulong)table, multiplied);
        }
        return null;
    }

    // the literals the table's entries point at, as many as the index's range check allows (or as many as resolve)
    private static List<string>? ReadTable(ulong table, IOperand index, MatchContext context)
    {
        var app = context.Method.AppContext;
        var binary = app.Binary;
        if (!binary.TryMapVirtualAddressToRaw(table, out _))
            return null;
        var limit = 64;
        foreach (var instruction in context.Cfg.Instructions)
            if (instruction.OpCode is OpCode.CheckLess or OpCode.CheckGreaterOrEqual or OpCode.CheckLessOrEqual or OpCode.CheckGreater
                or OpCode.CheckLessUnsigned or OpCode.CheckGreaterOrEqualUnsigned or OpCode.CheckLessOrEqualUnsigned or OpCode.CheckGreaterUnsigned
                && instruction.Operands is [_, var left, Immediate { Value: > 0 and < 256 and var bound }] && Op.SameValue(left, index, context))
                limit = (int)bound + (instruction.OpCode is OpCode.CheckLessOrEqual or OpCode.CheckGreater or OpCode.CheckLessOrEqualUnsigned or OpCode.CheckGreaterUnsigned ? 1 : 0);
        var literals = new List<string>();
        for (var k = 0; k < limit; k++)
        {
            ulong slotAddress;
            try { slotAddress = binary.ReadPointerAtVirtualAddress(table + (ulong)(8 * k)); }
            catch { break; }
            var literal = slotAddress == 0 ? null : app.LibCpp2IlContext.GetLiteralByAddress(slotAddress);
            if (literal == null)
                break;
            literals.Add(literal);
        }
        return literals.Count > 0 ? literals : null;
    }
}


/// <summary>
/// <c>switch (e) { case A: return obj.f1; case B: return obj.f2; ... }</c>: the compiler computes each field's
/// address on its path and does one load after the join (<c>[phi(&amp;obj.f1, &amp;obj.f2, ...)]</c>). The load is
/// sunk into the predecessors as the field reads they are, merged by a phi of values.
/// </summary>
internal sealed class FieldAddressPhiDereference : Idiom
{
    public override string Name => "field-address-phi-dereference";
    public override InstructionPattern Pattern { get; } = new();
    public override bool Anchors(Instruction instruction) =>
        instruction is { OpCode: OpCode.Move, Operands: [LocalVariable, MemoryOperand { Base: LocalVariable, Index: null }] }
        or { OpCode: OpCode.Return, Operands: [MemoryOperand { Base: LocalVariable, Index: null }] };

    public override bool Rewrite(Instruction anchor, MatchContext context)
    {
        var memory = (MemoryOperand)anchor.Operands[^1];
        var pointer = (LocalVariable)memory.Base!;
        if (context.Definition(pointer) is not { OpCode: OpCode.Phi } phi || !context.HomeBlock.TryGetValue(phi, out var join) || !ReferenceEquals(join, context.HomeBlock[anchor]))
            return false;
        if (context.DistinctReaders(pointer).Count != 1 || phi.Operands.Count != 1 + join.Predecessors.Count || join.Predecessors.Count < 2)
            return false;

        var fields = new List<FieldReference>();
        for (var i = 0; i < join.Predecessors.Count; i++)
        {
            if (FieldAt(phi.Operands[1 + i], memory.Addend, context) is not { } field)
                return false;
            fields.Add(field);
        }
        var type = fields[0].Field.FieldType;
        if (fields.Any(f => f.Field.FieldType.FullName != type.FullName))
            return false;

        var values = new List<IOperand>();
        for (var i = 0; i < join.Predecessors.Count; i++)
        {
            var block = join.Predecessors[i];
            var last = block.Instructions[^1];
            var value = context.NewLocal("member", type);
            var load = new Instruction(-1, OpCode.Move, value, fields[i]);
            if (last.OpCode is OpCode.Jump or OpCode.ConditionalJump)
                context.InsertBefore(last, load);
            else
                context.InsertAfter(last, load);
            values.Add(value);
        }
        var merged = context.NewLocal("member", type);
        var newPhi = new Instruction(-1, OpCode.Phi, [merged, .. values]);
        var lastPhi = join.Instructions.LastOrDefault(i => i.OpCode == OpCode.Phi);
        if (lastPhi != null)
            context.InsertAfter(lastPhi, newPhi);
        else
        {
            join.Instructions.Insert(0, newPhi);
            context.HomeBlock[newPhi] = join;
            context.Rewrote(newPhi);
        }
        if (anchor.OpCode == OpCode.Return)
            anchor.SetOperands(merged);
        else
        {
            anchor.SetOperands(anchor.Operands[0], merged);
            if (anchor.Operands[0] is LocalVariable result && result.Type == null)
                result.Type = type;
        }
        context.Rewrote(anchor);
        context.DropIfUnused(pointer);
        Logging.Logger.VerboseNewline($"field address phi dereference: {fields.Count} paths ({type.Name}) in {context.Method.DeclaringType?.Name}::{context.Method.Name}", "Idiom");
        return true;
    }

    // the field an address operand denotes: &obj.f, or obj + offset on a class/struct instance
    private static FieldReference? FieldAt(IOperand operand, long extra, MatchContext context)
    {
        if (operand is LocalVariable local)
        {
            if (context.Definition(local) is { OpCode: OpCode.Move, Operands: [_, AddressOf { Target: FieldReference direct }] } && extra == 0)
                return direct;
            if (context.Definition(local) is { OpCode: OpCode.Add, Operands: [_, LocalVariable owner, Immediate { Value: var offset }] }
                && context.TypeOf(owner) is { } ownerType && ownerType is not (ByRefTypeAnalysisContext or PointerTypeAnalysisContext or RuntimeClassTypeAnalysisContext) && !ownerType.IsValueType)
            {
                for (var type = ownerType; type != null; type = type.BaseType)
                    if (type.Fields.FirstOrDefault(f => !f.IsStatic && f.Offset == offset + extra) is { } field)
                        return new FieldReference(field, owner, field.Offset);
            }
        }
        if (operand is AddressOf { Target: FieldReference addressed } && extra == 0)
            return addressed;
        return null;
    }
}
