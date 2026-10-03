using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Analysis.Unity;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Disarm;

namespace Cpp2IL.Core.Analysis;

/// <summary>Native layout access does not grant managed member visibility.</summary>
internal static class ManagedFieldAccessRecovery
{
    private sealed record AccessorResult(MethodAnalysisContext? Method);
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, ConcurrentDictionary<(FieldAnalysisContext, bool), Lazy<AccessorResult>>> Cache = new();

    public static void Run(MethodAnalysisContext method)
    {
        // Framework getter analysis below is evidence collection, not recursive lowering.
        if (method.DeclaringType == null || NativeFieldReadRecovery.ProvingStaticGetter) return;
        var cfg = method.ControlFlowGraph!;
        MatchContext? addressContext = null;
        foreach (var block in cfg.Blocks)
        foreach (var instruction in block.Instructions.ToArray())
        {
            var added = new List<Instruction>();
            LocalVariable Temp(TypeAnalysisContext type)
            {
                var name = "PUBLIC_FIELD_" + method.Locals.Count;
                var local = new LocalVariable(name, new Register(null, name), type); method.Locals.Add(local); return local;
            }
            Instruction Add(OpCode code, params List<IOperand> operands)
            {
                var step = new Instruction(-1, code, operands) { Address = instruction.Address }; added.Add(step); return step;
            }
            // Resolve source reads before replacing an overlapping destination.
            var indices = Enumerable.Range(0, instruction.Operands.Count)
                .OrderBy(n => instruction.OpCode == OpCode.Move && n == 0 ? 1 : 0).ToArray();
            foreach (var index in indices)
            {
                if (instruction.OpCode is OpCode.Phi or OpCode.WriteMemory or OpCode.WriteLocal
                    || instruction.NativeMemoryAccess is { Ordered: true }) continue;
                if (instruction.Operands[index] is AddressOf { Target: FieldReference hidden }
                    && NeedsMapping(method, hidden.Field) && hidden.Field.IsStatic
                    && instruction is { OpCode: OpCode.Move, Operands: [LocalVariable pointer, _] }
                    && ReadOnlyAddress(pointer, instruction, addressContext ??= new(method))
                    && Accessor(hidden.Field, false) is { } getter)
                {
                    var snapshot = Temp(hidden.Field.FieldType);
                    Add(OpCode.Call, getter, snapshot).CallArgumentLayout = CallArgumentLayout.Signature;
                    instruction.SetOperand(index, new AddressOf(snapshot));
                    continue;
                }
                if (instruction.Operands[index] is not FieldReference field || !NeedsMapping(method, field.Field)) continue;
                // Instruction.Destination models register/local definitions and
                // does not classify FieldReference as a destination.
                var write = instruction.OpCode == OpCode.Move && index == 0;
                if (write && instruction is not { OpCode: OpCode.Move, Operands.Count: 2 }) continue;
                if (Accessor(field.Field, write) is { } accessor)
                {
                    var args = new List<IOperand> { accessor };
                    LocalVariable? value = null;
                    if (!write) { value = Temp(field.Field.FieldType); args.Add(value); }
                    if (!accessor.IsStatic) args.Add(field.Local.Type is { IsValueType: true } && !field.Local.IsThis
                        ? new AddressOf(field.Local) : field.Local);
                    if (write) args.Add(instruction.Operands[1]);
                    var call = Add(write ? OpCode.CallVoid : OpCode.Call, args); call.CallArgumentLayout = CallArgumentLayout.Signature;
                    if (write) { instruction.OpCode = OpCode.Nop; instruction.SetOperands(); break; }
                    instruction.SetOperand(index, value!);
                }
                else if (field.Local.Type is { IsValueType: true } && !field.Local.IsThis
                    && instruction.NativeMemoryAccess is not { Ordered: true }
                    && PublicByteOverlay(field.Field) is { } bytes)
                {
                    // Cover every byte with public fields of the exact same explicit
                    // layout. Snapshot the word once before any overlapping write.
                    var integer = method.AppContext.SystemTypes.SystemUInt32Type;
                    var bits = Temp(integer);
                    if (write)
                    {
                        Add(OpCode.Convert, bits, integer, instruction.Operands[1], field.Field.FieldType);
                        foreach (var part in bytes)
                        {
                            IOperand shifted = bits;
                            var shift = (part.Offset - field.Field.Offset) * 8;
                            if (shift != 0) { shifted = Temp(integer); Add(OpCode.ShiftRightUnsigned, shifted, bits, new Immediate(shift)).IntegerShiftWidth = 32; }
                            var b = Temp(part.FieldType); Add(OpCode.Convert, b, part.FieldType, shifted, integer);
                            Add(OpCode.Move, new FieldReference(part, field.Local, part.Offset), b);
                        }
                        instruction.OpCode = OpCode.Nop; instruction.SetOperands(); break;
                    }
                    Add(OpCode.Move, bits, new Immediate(0));
                    foreach (var part in bytes)
                    {
                        var b = Temp(integer); Add(OpCode.Convert, b, integer, new FieldReference(part, field.Local, part.Offset), part.FieldType);
                        IOperand shifted = b;
                        var shift = (part.Offset - field.Field.Offset) * 8;
                        if (shift != 0) { shifted = Temp(integer); Add(OpCode.ShiftLeft, shifted, b, new Immediate(shift)).IntegerShiftWidth = 32; }
                        Add(OpCode.Or, bits, bits, shifted).IntegerArithmeticWidth = 32;
                    }
                    var value = Temp(field.Field.FieldType); Add(OpCode.Convert, value, field.Field.FieldType, bits, integer);
                    instruction.SetOperand(index, value);
                }
            }
            if (added.Count == 0) continue;
            block.Instructions.InsertRange(block.Instructions.IndexOf(instruction), added);
            foreach (var branch in cfg.Instructions.Where(i => i.OpCode is OpCode.Jump or OpCode.ConditionalJump))
                if (ReferenceEquals(branch.Operands[0], instruction)) branch.SetOperand(0, added[0]);
        }
    }

    internal static bool ReadOnlyAddress(LocalVariable pointer, Instruction definition, MatchContext context)
    {
        if (context.MultiplyDefined.Contains(pointer) || !context.HomeBlock.TryGetValue(definition, out var block)) return false;
        var start = block.Instructions.IndexOf(definition);
        var readers = context.DistinctReaders(pointer);
        if (readers.Count == 0) return false;
        var last = start;
        foreach (var read in readers)
        {
            if (!context.HomeBlock.TryGetValue(read, out var home) || !ReferenceEquals(home, block)
                || read.OpCode is not (OpCode.Move or OpCode.Convert or OpCode.BitCast)
                || read.Operands[0] is not LocalVariable && (read.Operands[0] is not FieldReference destination || destination.Local == pointer)
                || read.Operands.Any(o => ReferenceEquals(o, pointer) || o is AddressOf or MemoryOperand)
                || !read.Operands.OfType<FieldReference>().Any(f => f.Local == pointer)) return false;
            var at = block.Instructions.IndexOf(read);
            if (at <= start || at - start > 32) return false;
            last = Math.Max(last, at);
        }
        // Taking an address is not a snapshot. Moving the actual read earlier is
        // valid only across local computations, with no possible memory mutation.
        var finalRead = block.Instructions[last];
        return block.Instructions.Skip(start + 1).Take(last - start).All(i =>
            i.OpCode == OpCode.Nop || ReferenceEquals(i, finalRead) && i is { OpCode: OpCode.Move, Operands: [FieldReference, _] }
            || !i.IsCall && i.Destination is LocalVariable
            && i.OpCode is not (OpCode.Newobj or OpCode.NewArr or OpCode.Box or OpCode.ConstructObject or OpCode.IndirectCall));
    }

    internal static bool NeedsMapping(MethodAnalysisContext caller, FieldAnalysisContext field) =>
        !ReferenceEquals(caller.DeclaringType!.DeclaringAssembly, field.DeclaringType!.DeclaringAssembly)
        && (field.Attributes & FieldAttributes.FieldAccessMask) is FieldAttributes.Private or FieldAttributes.Assembly or FieldAttributes.FamANDAssem;

    internal static FieldAnalysisContext[]? PublicByteOverlay(FieldAnalysisContext field)
    {
        var owner = field.DeclaringType!;
        if (field.IsStatic || !owner.IsValueType || !owner.AppContext.Binary.IsLittleEndian
            || (owner.Attributes & TypeAttributes.LayoutMask) != TypeAttributes.ExplicitLayout
            || field.FieldType.FullName is not ("System.Int32" or "System.UInt32") || field.Offset < 0) return null;
        var bytes = owner.Fields.Where(f => !f.IsStatic && (f.Attributes & FieldAttributes.FieldAccessMask) == FieldAttributes.Public
            && f.FieldType.FullName == "System.Byte" && f.Offset >= field.Offset && f.Offset < field.Offset + 4).OrderBy(f => f.Offset).ToArray();
        return bytes.Length == 4 && bytes.Select((f, i) => f.Offset == field.Offset + i).All(x => x) ? bytes : null;
    }

    private static MethodAnalysisContext? Accessor(FieldAnalysisContext field, bool write) =>
        Cache.GetValue(field.AppContext, _ => new()).GetOrAdd((field, write), key => new Lazy<AccessorResult>(() => new(FindAccessor(key.Item1, key.Item2)))).Value.Method;

    private static MethodAnalysisContext? FindAccessor(FieldAnalysisContext field, bool write)
    {
        // No property/field name convention is used. The metadata signature and
        // the native accessor body must prove access to this exact field.
        if (!write) return NativeFieldReadRecovery.Getter(field);
        foreach (var property in field.DeclaringType!.Properties)
        {
            var candidate = write ? property.Setter : property.Getter;
            if (candidate == null || candidate.Visibility != MethodAttributes.Public || candidate.IsVirtual
                || candidate.IsAbstract || candidate.IsStatic != field.IsStatic || candidate.UnderlyingPointer == 0
                || !ReferenceTypeConstraints.Same(property.PropertyType, field.FieldType)) continue;
            try
            {
                if (candidate.Definition == null) continue;
                var isolated = new MethodAnalysisContext(candidate.Definition, candidate.DeclaringType!);
                isolated.EnsureRawBytes();
                if (!field.IsStatic)
                {
                    if (isolated.RawBytes.Length != 8) continue;
                    var proof = Arm64AccessorProof.Describe(candidate, write, TypeMemoryLayoutIndex.GetOrCreate(field.AppContext).GetLayout(field.DeclaringType),
                        Disassembler.Disassemble(isolated.RawBytes.ToArray(), candidate.UnderlyingPointer).ToArray());
                    if (proof?.Field == field) return candidate;
                }
            }
            catch (Exception) { /* unavailable proof leaves the original access visible */ }
        }
        return null;
    }
}
