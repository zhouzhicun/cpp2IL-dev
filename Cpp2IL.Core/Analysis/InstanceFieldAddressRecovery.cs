using System.Reflection;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Analysis.Patterns;

namespace Cpp2IL.Core.Analysis;

/// <summary>Names an interior address from its owner and exact metadata layout, independently of its storage region.</summary>
internal static class InstanceFieldAddressRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        var changed = false;
        var readLocals = method.ControlFlowGraph!.Instructions.SelectMany(MatchContext.ReadLocals).ToHashSet();
        foreach (var block in method.ControlFlowGraph!.Blocks)
            foreach (var instruction in block.Instructions.ToArray())
            {
                // Native address arithmetic does not dereference a nullable owner. Do not turn a dead
                // address into ldflda (or capture an owner field), introducing an observable exception.
                if (instruction.Destination is LocalVariable destination && !readLocals.Contains(destination)) continue;
                if (TryRebaseFieldAddress(instruction, method.AppContext.Binary.PointerSizeBytes)
                    || TryLift(instruction, method.AppContext.Binary.PointerSizeBytes)) { changed = true; continue; }
                var prefix = new List<Instruction>();
                if (!TryLiftRecursive(method, instruction, prefix)) continue;
                block.Instructions.InsertRange(block.Instructions.IndexOf(instruction), prefix);
                changed = true;
            }
        return changed;
    }

    /// <summary>
    /// A pre-indexed load can turn <c>&amp;owner.laterField - sizeof(previousField)</c> into a persistent
    /// pointer to the preceding field. Recover its managed field address only when the concrete owner layout
    /// proves both exact field starts and has no unknown or overlapping storage.
    /// </summary>
    internal static bool TryRebaseFieldAddress(Instruction instruction, int pointerSize)
    {
        if (instruction is not { OpCode: OpCode.Add, Operands: [LocalVariable destination,
                AddressOf { Target: FieldReference source }, Immediate { Value: < 0 and >= -0x10000 } delta] }
            || instruction.IntegerArithmeticWidth != pointerSize * 8
            || source.Local.Type is not { } ownerType
            || ownerType is WrappedTypeAnalysisContext or GenericParameterTypeAnalysisContext
            || ownerType.HasAnyGenericParameters()
            || destination.Type != null && destination.Type is not (ByRefTypeAnalysisContext or PointerTypeAnalysisContext)
                && destination.Type.FullName is not ("System.IntPtr" or "System.UIntPtr"))
            return false;

        var targetOffset = (long)source.Offset + delta.Value;
        if (targetOffset < (ownerType.IsValueType ? 0 : 2 * pointerSize) || targetOffset > int.MaxValue)
            return false;
        var layout = TypeMemoryLayoutIndex.GetOrCreate(ownerType.AppContext).GetLayout(ownerType, pointerSize);
        if (layout.IsVariableSize || layout.InstanceFields.Any(f => f.Offset is null or < 0 || f.Size is null or <= 0))
            return false;

        var sourceMatches = layout.InstanceFields.Where(f => f.Offset == source.Offset && f.Field.Name == source.Field.Name).ToArray();
        var targetMatches = layout.InstanceFields.Where(f => f.Offset == targetOffset).ToArray();
        if (sourceMatches.Length != 1 || targetMatches.Length != 1
            || layout.InstanceFields.Count(f => f.Offset!.Value <= source.Offset && source.Offset < f.Offset.Value + f.Size!.Value) != 1
            || layout.InstanceFields.Count(f => f.Offset!.Value <= targetOffset && targetOffset < f.Offset.Value + f.Size!.Value) != 1)
            return false;
        var target = targetMatches[0];
        if (destination.Type is WrappedTypeAnalysisContext wrapped
            && !Inference.ReferenceTypeConstraints.Same(wrapped.ElementType, target.FieldType))
            return false;

        instruction.OpCode = OpCode.Move;
        instruction.SetOperands(destination, new AddressOf(new FieldReference(target.Field, source.Local, checked((int)targetOffset))));
        destination.Type = new ByRefTypeAnalysisContext(target.FieldType);
        return true;
    }

    private static bool TryLiftRecursive(MethodAnalysisContext method, Instruction instruction, List<Instruction> prefix)
    {
        var pointerSize = method.AppContext.Binary.PointerSizeBytes;
        if (instruction is not { OpCode: OpCode.Add, Operands: [LocalVariable destination, var left, var right] }
            || instruction.IntegerArithmeticWidth != pointerSize * 8) return false;
        if (left is Immediate) (left, right) = (right, left);
        if (right is not Immediate { Value: >= 0 and <= int.MaxValue } offset) return false;
        TypeAnalysisContext? type = left switch
        {
            LocalVariable { IsThis: true, Type: { IsValueType: true } value } receiver
                when !method.IsStatic && method.ParameterLocals.Contains(receiver) => value,
            LocalVariable { Type: ByRefTypeAnalysisContext { ElementType: { IsValueType: true } value } } => value,
            LocalVariable { Type: PointerTypeAnalysisContext { ElementType: { IsValueType: true } value } } => value,
            LocalVariable { Type: { IsValueType: false } reference } => reference,
            FieldReference { Field.FieldType: { IsValueType: false } reference } => reference,
            AddressOf { Target: LocalVariable { Type: { IsValueType: true } value } } => value,
            AddressOf { Target: FieldReference { Field.FieldType: { IsValueType: true } value } } => value,
            _ => null
        };
        if (type == null || type.IsInterface || type is RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext
            or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext
            || (!type.IsValueType && offset.Value < 2L * pointerSize)) return false;
        var path = RecursiveFieldAccess.AddressPath(type, offset.Value, pointerSize);
        if (path == null) return false;
        var leafType = path[^1].Field.FieldType;
        if (destination.Type != null && destination.Type.FullName is not ("System.IntPtr" or "System.UIntPtr")
            && !(destination.Type is ByRefTypeAnalysisContext or PointerTypeAnalysisContext
                && destination.Type is WrappedTypeAnalysisContext wrapped
                && Inference.ReferenceTypeConstraints.Same(wrapped.ElementType, leafType))) return false;

        LocalVariable Capture(IOperand value, TypeAnalysisContext capturedType)
        {
            var local = new LocalVariable("fieldAddressOwner" + method.Locals.Count,
                new Register(null, "FIELD_ADDRESS_" + method.Locals.Count), capturedType);
            method.Locals.Add(local);
            prefix.Add(new Instruction(-1, OpCode.Move, local, value) { Address = instruction.Address });
            return local;
        }
        // Evaluate a reference-valued field at the original address computation, not at a later load.
        var owner = left switch
        {
            LocalVariable local => local,
            AddressOf { Target: LocalVariable local } => local,
            AddressOf address => Capture(address, new ByRefTypeAnalysisContext(type)),
            _ => Capture(left, type)
        };
        FieldReference? field = null;
        foreach (var part in path)
        {
            if (field != null) owner = Capture(new AddressOf(field), new ByRefTypeAnalysisContext(field.Field.FieldType));
            field = new FieldReference(part.Field, owner, checked((int)part.Offset));
        }
        instruction.OpCode = OpCode.Move;
        instruction.SetOperands(destination, new AddressOf(field!));
        destination.Type = new ByRefTypeAnalysisContext(leafType);
        return true;
    }

    internal static bool TryLift(Instruction instruction, int pointerSize)
    {
        if (instruction is not { OpCode: OpCode.Add, Operands: [LocalVariable destination, var left, var right] })
            return false;
        if (left is Immediate) (left, right) = (right, left);
        if (right is not Immediate { Value: >= 0 and <= int.MaxValue } offset)
            return false;

        // A class local is an object reference. A value local is a value, and needs an explicit address.
        // Conversely, ref Class points to a reference slot, not to the object's instance fields.
        LocalVariable owner;
        TypeAnalysisContext type;
        switch (left)
        {
            case LocalVariable { Type: ByRefTypeAnalysisContext or PointerTypeAnalysisContext } pointer
                when pointer.Type is WrappedTypeAnalysisContext { ElementType: { IsValueType: true } element }:
                owner = pointer; type = element; break;
            case AddressOf { Target: LocalVariable { Type: { IsValueType: true } valueType } value }:
                owner = value; type = valueType; break;
            case LocalVariable { Type: { IsValueType: false } referenceType } reference:
                owner = reference; type = referenceType; break;
            default:
                return false;
        }

        if (type is WrappedTypeAnalysisContext or GenericParameterTypeAnalysisContext
            or RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext
            or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext
            || type.IsInterface || ScalarMemoryRecovery.IsScalar(type) || (!type.IsValueType && offset.Value < 2L * pointerSize))
            return false;
        if (destination.Type != null && destination.Type is not (ByRefTypeAnalysisContext or PointerTypeAnalysisContext)
            && destination.Type.FullName is not ("System.IntPtr" or "System.UIntPtr"))
            return false;

        // Exact metadata offsets only. Generic layout calculation and nested-field paths have separate proof
        // requirements; do not guess them here. Reject unknown or overlapping storage, including explicit unions.
        FieldAnalysisContext? selected = null;
        for (var current = type; current != null; current = current.BaseType)
        {
            if (current is GenericInstanceTypeAnalysisContext || current.GenericParameters.Count != 0)
                return false;
            foreach (var field in current.Fields)
            {
                if (field.IsStatic || (field.Attributes & FieldAttributes.Literal) != 0) continue;
                if (field.Offset < 0) return false;
                if (field.Offset > offset.Value) continue;
                if (field.FieldType is GenericParameterTypeAnalysisContext
                    || TypeSizes.SizeAndAlignment(field.FieldType, pointerSize) is not { Size: > 0 } size)
                    return false;
                if (offset.Value - field.Offset >= size.Size) continue;
                if (selected != null || field.Offset != offset.Value) return false;
                selected = field;
            }
        }
        if (selected == null) return false;

        instruction.OpCode = OpCode.Move;
        instruction.SetOperands(destination, new AddressOf(new FieldReference(selected, owner, (int)offset.Value)));
        // Keep an already established native/byref view: e.g. an erased runtime helper may consume ref object.
        destination.Type ??= new ByRefTypeAnalysisContext(selected.FieldType);
        return true;
    }
}
