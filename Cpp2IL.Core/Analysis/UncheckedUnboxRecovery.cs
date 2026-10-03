using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// An unbox helper call whose class check the compiler dropped (the boxed value is statically known to be of the
/// target type, e.g. the result of <c>Enum.Parse(typeof(T), s)</c> assigned to a <c>T</c> field). The value type is
/// then taken from where the unboxed value goes (a typed field, local or parameter) or where the boxed object came
/// from, and the call becomes a typed <see cref="OpCode.Unbox"/> like the checked form does.
/// Runs late, once field offsets have resolved, so the stores name their fields.
/// </summary>
public static class UncheckedUnboxRecovery
{
    private static readonly HashSet<string> UnboxHelpers = ["il2cpp_object_unbox", "il2cpp_vm_object_unbox"];

    public static bool Run(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var instructions = cfg.Instructions.ToList();

        var definitions = new Dictionary<LocalVariable, Instruction>();
        foreach (var instruction in instructions)
            if (instruction.Destination is LocalVariable defined)
                definitions.TryAdd(defined, instruction);

        var changed = false;
        DominatorInfo? dominators = null;
        foreach (var call in instructions)
        {
            if (call.OpCode == OpCode.Call && call.Operands is [StringLiteral { Value: var boxName }, ..] && boxName.Contains("object_box"))
                Logging.Logger.VerboseNewline($"box candidate in {method.Name}: {call} shapes [{string.Join(", ", call.Operands.Take(4).Select(o => o.GetType().Name))}] class {ClassOf(call.Operands.Count > 2 ? call.Operands[2] : new Immediate(0), definitions)?.FullName ?? "?"}", "Unbox");

            // a box whose class operand only became known through typing (a klass local rather than a typeof)
            if (call.OpCode == OpCode.Call && call.Operands is [StringLiteral { Value: "il2cpp_vm_object_box" or "il2cpp_object_box" }, LocalVariable boxResult, var klassOperand, var valueOperand, ..]
                && (ClassOf(klassOperand, definitions) is { IsValueType: true } ? ClassOf(klassOperand, definitions) : TypeOfBoxedValue(valueOperand)) is { IsValueType: true } boxedType)
            {
                IOperand value = valueOperand switch
                {
                    AddressOf { Target: LocalVariable addressed } => addressed,
                    LocalVariable pointerLocal => new MemoryOperand(pointerLocal, null, 0, 0),
                    _ => valueOperand
                };
                Logging.Logger.VerboseNewline($"late box in {method.DeclaringType?.Name}::{method.Name}: {call} as {boxedType.FullName}", "Unbox");
                call.OpCode = OpCode.Box;
                call.SetOperands(boxResult, boxedType, value);
                changed = true;
                continue;
            }

            if (call.OpCode != OpCode.Call
                || call.Operands is not [StringLiteral { Value: var helper }, LocalVariable pointer, LocalVariable boxed, ..]
                || !UnboxHelpers.Contains(helper))
                continue;

            var valueType = TypeFromUses(pointer, instructions) ?? TypeFromSource(boxed, definitions) ?? TypeFromGuard(call, boxed, cfg, definitions, ref dominators);
            // a generic parameter unboxes with unbox.any T just as a value type does
            if (valueType is not ({ IsValueType: true } or GenericParameterTypeAnalysisContext))
            {
                Logging.Logger.VerboseNewline($"unchecked unbox in {method.DeclaringType?.Name}::{method.Name}: no value type for {call}", "Unbox");
                continue;
            }

            Logging.Logger.VerboseNewline($"unchecked unbox in {method.DeclaringType?.Name}::{method.Name}: {call} as {valueType.FullName}", "Unbox");
            KeyFunctionRecovery.RewriteUnboxAs(call, method, valueType);
            changed = true;
        }

        return changed;
    }

    /// <summary>The class an operand names: a typeof, a klass-typed local, or a load through one (the local held the
    /// usage global's address that the usage resolution already named after the class it holds).</summary>
    internal static TypeAnalysisContext? ClassOf(IOperand operand, Dictionary<LocalVariable, Instruction> definitions) =>
        operand switch
        {
            TypeAnalysisContext type => Represented(type),
            LocalVariable { Type: RuntimeClassTypeAnalysisContext { RepresentedType: { } represented } } => represented,
            LocalVariable local when definitions.TryGetValue(local, out var definition) && definition is { OpCode: OpCode.Move, Operands: [_, TypeAnalysisContext loaded] } => Represented(loaded),
            MemoryOperand { Index: null, Scale: 0, Addend: 0, Base: LocalVariable { Type: RuntimeClassTypeAnalysisContext { RepresentedType: { } throughAddress } } } => throughAddress,
            _ => null
        };

    // The value type the box's value operand is already known to hold: the addressed local's type, or a by-ref
    // pointer's element type. Used when the klass register was mistyped (coalesced with an unrelated value).
    private static TypeAnalysisContext? TypeOfBoxedValue(IOperand valueOperand) =>
        valueOperand switch
        {
            AddressOf { Target: LocalVariable { Type: { IsValueType: true } addressed } } => addressed,
            LocalVariable { Type: ByRefTypeAnalysisContext { ElementType: { IsValueType: true } element } } => element,
            _ => null
        };

    // the type of whatever the value read through the unbox pointer is stored into or passed as
    private static TypeAnalysisContext? TypeFromUses(LocalVariable pointer, List<Instruction> instructions)
    {
        foreach (var instruction in instructions)
        {
            if (instruction.OpCode == OpCode.Move && instruction.Operands is [var destination, var source] && IsLoadThrough(source, pointer))
            {
                var type = destination switch
                {
                    FieldReference field => field.Field.FieldType,
                    LocalVariable { Type: { } localType } => localType,
                    _ => null
                };
                if (type is { IsValueType: true })
                    return type;
            }

            if (instruction.HasSignatureArguments && instruction.Operands[0] is MethodAnalysisContext callee)
            {
                var firstArgument = instruction.OpCode == OpCode.Call ? 2 : 1;
                var firstParameter = firstArgument + (callee.IsStatic ? 0 : 1);
                for (var i = firstParameter; i < instruction.Operands.Count; i++)
                {
                    var parameterIndex = i - firstParameter;
                    if (parameterIndex >= callee.Parameters.Count)
                        break;
                    if (IsLoadThrough(instruction.Operands[i], pointer) && callee.Parameters[parameterIndex].ParameterType is { IsValueType: true } parameterType)
                        return parameterType;
                }
            }
        }

        return null;
    }

    // The type an "obj is T" test established on the way to the unbox: an IsInst of the boxed object (or of what it
    // was copied from) to a value type / generic parameter, whose non-null branch dominates the unbox
    private static TypeAnalysisContext? TypeFromGuard(Instruction unbox, LocalVariable boxed, ISILControlFlowGraph cfg, Dictionary<LocalVariable, Instruction> definitions, ref DominatorInfo? dominators)
    {
        Block? unboxBlock = null;
        foreach (var block in cfg.Blocks)
            if (block.Instructions.Contains(unbox))
            {
                unboxBlock = block;
                break;
            }
        if (unboxBlock == null)
            return null;

        // the cast scope already made the unboxed object the isinst result itself
        if (definitions.TryGetValue(boxed, out var isInstDefinition) && isInstDefinition is { OpCode: OpCode.IsInst, Operands: [_, TypeAnalysisContext established, _] }
            && established is ({ IsValueType: true } or GenericParameterTypeAnalysisContext))
            return Represented(established);

        var boxedSource = definitions.TryGetValue(boxed, out var boxedDefinition) && boxedDefinition is { OpCode: OpCode.Move, Operands: [_, var source] } ? source : null;

        foreach (var block in cfg.Blocks)
        {
            for (var i = 0; i < block.Instructions.Count; i++)
            {
                if (block.Instructions[i] is not { OpCode: OpCode.IsInst, Operands: [LocalVariable instance, TypeAnalysisContext target, LocalVariable subject] }
                    || target is not ({ IsValueType: true } or GenericParameterTypeAnalysisContext))
                    continue;

                if (!SameObject(subject, boxed, boxedSource, definitions))
                    continue;

                if (CastScopeTypePropagation.NonNullSuccessor(block, i, instance) is not { } scope)
                    continue;

                dominators ??= new DominatorInfo(cfg);
                if (ReferenceEquals(scope, unboxBlock) || dominators.Dominates(scope, unboxBlock))
                    return Represented(target);
            }
        }

        return null;
    }

    // the tested object is the boxed one: the same local, a copy of it, or a copy of the same source (arr[0] read twice)
    private static bool SameObject(LocalVariable subject, LocalVariable boxed, IOperand? boxedSource, Dictionary<LocalVariable, Instruction> definitions)
    {
        if (ReferenceEquals(subject, boxed))
            return true;

        var subjectSource = definitions.TryGetValue(subject, out var subjectDefinition) && subjectDefinition is { OpCode: OpCode.Move, Operands: [_, var source] } ? source : null;
        if (subjectSource is LocalVariable subjectCopyOf && ReferenceEquals(subjectCopyOf, boxed))
            return true;
        if (boxedSource is LocalVariable boxedCopyOf && ReferenceEquals(boxedCopyOf, subject))
            return true;

        return subjectSource != null && boxedSource != null && subjectSource is not LocalVariable && subjectSource.ToString() == boxedSource.ToString();
    }

    private static bool IsLoadThrough(IOperand operand, LocalVariable pointer) =>
        operand is MemoryOperand { Index: null, Scale: 0, Addend: 0, Base: LocalVariable through } && ReferenceEquals(through, pointer);

    // Enum.Parse(typeof(T), ...) / Enum.ToObject(typeof(T), ...) box a T
    private static TypeAnalysisContext? TypeFromSource(LocalVariable boxed, Dictionary<LocalVariable, Instruction> definitions)
    {
        if (!definitions.TryGetValue(boxed, out var definition)
            || definition.OpCode != OpCode.Call
            || definition.Operands is not [MethodAnalysisContext { IsStatic: true, DeclaringType.FullName: "System.Enum", Name: "Parse" or "ToObject" }, _, var typeArgument, ..])
            return null;

        return typeArgument switch
        {
            TypeAnalysisContext type => Represented(type),
            LocalVariable typeLocal when definitions.TryGetValue(typeLocal, out var typeDefinition)
                && typeDefinition.OpCode == OpCode.Call
                && typeDefinition.Operands is [MethodAnalysisContext { Name: "GetTypeFromHandle", DeclaringType.FullName: "System.Type" }, _, TypeAnalysisContext handle] => Represented(handle),
            _ => null
        };
    }

    private static TypeAnalysisContext Represented(TypeAnalysisContext type) =>
        type is RuntimeClassTypeAnalysisContext { RepresentedType: { } represented } ? represented : type;
}
