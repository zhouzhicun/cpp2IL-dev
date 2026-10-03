using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis.Inference;

/// <summary>
/// isinst returns a reference to the original object or null, including when testing a boxed value type.
/// Its type operand describes the test; only a separate unbox instruction produces the value itself.
/// </summary>
public sealed class TypeTestResultInferrer : ITypeInferrer
{
    public string Name => "type-test-result";

    public static TypeAnalysisContext ResultType(TypeAnalysisContext target) =>
        target.IsValueType || target is GenericParameterTypeAnalysisContext
            ? target.AppContext.SystemTypes.SystemObjectType
            : target;

    public bool Infer(Instruction instruction, InferenceContext context)
    {
        if (instruction.Destination is not LocalVariable result) return false;
        if (ProducedType(instruction) == null) return false;
        const string key = "type-test-producer-boundaries";
        if (!context.Scratch.TryGetValue(key, out var cached))
            context.Scratch[key] = cached = ProvenResults(context.Method.ControlFlowGraph!.Instructions);
        if (!((Dictionary<LocalVariable, TypeAnalysisContext>)cached).TryGetValue(result, out var type)) return false;
        if (ReferenceTypeConstraints.IsReference(type))
            result.ReferenceTypeResolution = new(type, false, [new(type, 40, "type-test-producer-boundary", instruction.Address)]);
        if (ReferenceTypeConstraints.Same(result.Type, type)) return false;
        result.Type = type;
        return true;
    }

    internal static TypeAnalysisContext? ProducedType(Instruction instruction) => instruction switch
        {
            { OpCode: OpCode.IsInst, Operands: [_, TypeAnalysisContext target, _] } => ResultType(target),
            { OpCode: OpCode.ArrayElementIsInst, Operands: [_, _, LocalVariable { Type: SzArrayTypeAnalysisContext array }] } => array.ElementType,
            { OpCode: OpCode.ReadSelectedStaticField or OpCode.AddressSelectedStaticField, Operands: [_, _, StaticFieldChoices choices] } => choices.FieldType,
            _ => null
        };

    // After SSA removal a type-test result may also receive null on a skipped
    // branch. That does not permit an unrelated destination to narrow the test.
    internal static Dictionary<LocalVariable, TypeAnalysisContext> ProvenResults(IEnumerable<Instruction> instructions)
    {
        var result = new Dictionary<LocalVariable, TypeAnalysisContext>();
        var body = instructions as IList<Instruction> ?? instructions.ToList();
        var candidates = body.Where(i => ProducedType(i) != null).Select(i => i.Destination).OfType<LocalVariable>().ToHashSet();
        if (candidates.Count == 0) return result;
        var definitions = body.Where(i => i.Destination is LocalVariable local && candidates.Contains(local)).GroupBy(i => (LocalVariable)i.Destination!);
        foreach (var group in definitions)
        {
            var types = new List<TypeAnalysisContext>(); var valid = true;
            foreach (var definition in group)
            {
                if (definition is { OpCode: OpCode.Move, Operands: [_, Immediate { Value: 0 }] }) continue;
                if (ProducedType(definition) is not { } type) { valid = false; break; }
                types.Add(type);
            }
            if (!valid || types.Count == 0) continue;
            if (types.All(t => ReferenceTypeConstraints.Same(t, types[0]))) result[group.Key] = types[0];
            else if (types.All(ReferenceTypeConstraints.IsReference))
                result[group.Key] = ReferenceTypeConstraints.CommonType(types, types[0].AppContext.SystemTypes.SystemObjectType);
        }
        return result;
    }
}
