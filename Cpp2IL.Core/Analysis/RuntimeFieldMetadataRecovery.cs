using System;
using System.Linq;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>Runtime FieldInfo table indices name declared metadata fields, including static and literal entries.</summary>
internal static class RuntimeFieldMetadataRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        var layout = RuntimeLayoutContract.Get(method.AppContext);
        if (layout == null || !layout.Offsets.TryGetValue("Il2CppClass.fields", out var fields)
            || !layout.Offsets.TryGetValue("FieldInfo.size", out var stride) || stride <= 0) return false;
        var changed = false; MatchContext? context = null;
        foreach (var instruction in method.ControlFlowGraph!.Instructions.ToArray())
        {
            if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable destination,
                    MemoryOperand { Index: null, Scale: 0, Base: LocalVariable { Type: RuntimeClassTypeAnalysisContext klass } } memory] }
                && FullPointerLoad(instruction) && memory.Addend == fields && FieldAt(klass.RepresentedType, 0) is { } first)
            {
                var handle = new RuntimeFieldInfoAnalysisContext(first, method.CustomAttributeAssembly);
                instruction.SetOperand(1, handle); destination.Type = handle;
                changed = true; context = null; continue;
            }
            if (instruction is { OpCode: OpCode.Add, IntegerArithmeticWidth: 64, Operands: [LocalVariable next, var left, var right] })
            {
                if (left is Immediate) (left, right) = (right, left);
                if (right is not Immediate delta || delta.Value % stride != 0 || delta.Value / stride is < int.MinValue or > int.MaxValue) continue;
                if (left is not RuntimeFieldInfoAnalysisContext and not LocalVariable { Type: RuntimeFieldInfoAnalysisContext }) continue;
                context ??= new MatchContext(method);
                if (Handle(left, instruction, context) is not { RepresentedField: var field }) continue;
                var owner = field.DeclaringType;
                var definition = owner is GenericInstanceTypeAnalysisContext generic ? generic.GenericType : owner;
                var basis = field is ConcreteGenericFieldAnalysisContext inflated ? inflated.BaseFieldContext : field;
                var index = definition.Fields.IndexOf(basis);
                if (index < 0 || FieldAt(owner, (long)index + delta.Value / stride) is not { } selected) continue;
                var handle = new RuntimeFieldInfoAnalysisContext(selected, method.CustomAttributeAssembly);
                instruction.OpCode = OpCode.Move; instruction.SetOperands(next, handle); next.Type = handle;
                changed = true; context = null; continue;
            }
            if (instruction is not { OpCode: OpCode.Call, NativeHelperSummary.Kind: NativeHelperKind.InstanceFieldAddress,
                    Operands: [_, LocalVariable returned, var instance, var fieldOperand] }) continue;
            context ??= new MatchContext(method);
            if (Handle(fieldOperand, instruction, context) is not { RepresentedField: var member }
                || member.IsStatic || member.Attributes.HasFlag(System.Reflection.FieldAttributes.Literal)) continue;
            instance = RuntimeInvokerRecovery.Resolve(instance, instruction, context);
            // Computing a raw address does not throw on a null instance. Only lift a receiver whose
            // non-null identity is established independently, so ldflda cannot move an exception earlier.
            var receiver = instance is AddressOf { Target: LocalVariable storage } ? storage : instance as LocalVariable;
            if (receiver == null) continue;
            var receiverType = receiver.Type is ByRefTypeAnalysisContext byref ? byref.ElementType : receiver.Type;
            var nonNull = receiver.IsThis && method.ParameterLocals.Contains(receiver)
                || instance is AddressOf && receiverType?.IsValueType == true
                || !context.MultiplyDefined.Contains(receiver) && context.Definitions.TryGetValue(receiver, out var creation)
                    && creation.OpCode == OpCode.Newobj && context.Dominates(creation, instruction);
            if (!nonNull || receiverType == null || !ReferenceTypeConstraints.Assignable(receiverType, member.DeclaringType)) continue;
            instruction.OpCode = OpCode.Move;
            // A runtime table establishes field identity, not a constant generic native offset.
            instruction.SetOperands(returned, new AddressOf(new FieldReference(member, receiver, -1)));
            returned.Type = new ByRefTypeAnalysisContext(member.FieldType);
            changed = true; context = null;
        }
        return changed;
    }

    internal static FieldAnalysisContext? FieldAt(TypeAnalysisContext owner, long index)
    {
        var generic = owner as GenericInstanceTypeAnalysisContext;
        var definition = generic?.GenericType ?? owner;
        if (definition.Definition == null || index < 0 || index >= definition.Definition.FieldCount
            || index >= definition.Fields.Count) return null;
        var field = definition.Fields[(int)index];
        // Injected/reordered members must never change the runtime table's declaration index.
        if (field.BackingData?.IndexInParent != index || !ReferenceEquals(field.DeclaringType, definition)) return null;
        return generic == null ? field : new ConcreteGenericFieldAnalysisContext(field, generic);
    }

    internal static RuntimeFieldInfoAnalysisContext? Handle(IOperand value, Instruction use, MatchContext context)
    {
        value = RuntimeInvokerRecovery.Resolve(value, use, context);
        if (value is RuntimeFieldInfoAnalysisContext direct) return direct;
        if (value is LocalVariable local && !context.MultiplyDefined.Contains(local)
            && context.Definitions.TryGetValue(local, out var load) && context.Dominates(load, use)
            && FullPointerLoad(load) && load.Operands[1] is RuntimeFieldInfoAnalysisContext field) return field;
        return null;
    }

    private static bool FullPointerLoad(Instruction i) => i is { OpCode: OpCode.Move, MemoryAccessSize: 8,
        NativeMemoryAccess: { ByteCount: 8, RegisterWidth: 64, Signed: false, Floating: false, Ordered: false },
        NativeMemoryLane: null, IntegerMoveWidth: 0 or 64, FloatingMoveWidth: 0, SimdMoveWidth: 0, IntegerToFloatBitMoveWidth: 0 };
}
