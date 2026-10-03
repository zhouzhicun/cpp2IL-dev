using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis.Idioms;

/// <summary>
/// A scalar store at a struct field's starting offset writes its first component. Offset resolution initially
/// names the enclosing field (obj.position), but STR S writes position.x, not a whole Vector3.
/// </summary>
internal sealed class ScalarStructFieldStore : Idiom
{
    public override string Name => "scalar-struct-field-store";
    public override InstructionPattern Pattern { get; } = new();
    public override bool Anchors(Instruction instruction) =>
        instruction is { OpCode: OpCode.Move, Operands: [FieldReference { Field.FieldType: { IsValueType: true, IsEnumType: false } }, LocalVariable or FieldReference] };

    public override bool Rewrite(Instruction anchor, MatchContext context)
    {
        var target = (FieldReference)anchor.Operands[0];
        var source = anchor.Operands[1];
        var sourceType = context.TypeOf(source);
        if (sourceType?.FullName is not ("System.Single" or "System.Double") || target.Field.FieldType.FullName == sourceType.FullName)
            return false;
        var first = GenericInstanceFieldLayout.Layout(target.Field.FieldType, context.Method.AppContext.Binary.PointerSizeBytes)
            .FirstOrDefault(f => f.Offset == 0);
        if (first.Field == null || first.Type.FullName != sourceType.FullName)
            return false;
        var holder = context.NewLocal("componentOwner", new ByRefTypeAnalysisContext(target.Field.FieldType));
        context.InsertBefore(anchor, new Instruction(-1, OpCode.Move, holder, new AddressOf(target)));
        anchor.SetOperands(new FieldReference(first.Field, holder, 0), source);
        context.Rewrote(anchor);
        return true;
    }
}
