using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// <c>(T)boxed</c> for a value type T is inlined as <c>if (boxed->klass->element_class != T->element_class) throw
/// InvalidCastException; value = *unbox(boxed)</c>. The class comparison and its throw are the cast's own check, so
/// they fold into an <see cref="OpCode.Unbox"/> of T, which names the value's type where the helper call alone
/// could not.
/// </summary>
public static class UnboxCheckRecovery
{
    private const long ElementClassOffset = 0x40; // Il2CppClass::element_class (64-bit)
    private static readonly HashSet<string> UnboxHelpers = ["il2cpp_object_unbox", "il2cpp_vm_object_unbox"];

    public static void Run(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var definitions = new Dictionary<LocalVariable, Instruction>();
        foreach (var instruction in cfg.Instructions)
            if (instruction.Operands.Count > 0 && instruction.Operands[0] is LocalVariable defined && instruction.IsAssignment)
                definitions.TryAdd(defined, instruction);

        var changed = false;
        foreach (var block in cfg.Blocks.ToList())
        {
            if (block.BlockType != BlockType.TwoWay || block.Instructions.Count == 0
                || block.Instructions[^1] is not { OpCode: OpCode.ConditionalJump, Operands: [Block jumpTarget, LocalVariable condition] } jump)
                continue;

            if (!definitions.TryGetValue(condition, out var check)
                || check is not { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, var leftOperand, var rightOperand] })
                continue;

            // the compared values are the loads themselves or the locals those loads defined
            if (AsLoad(leftOperand, definitions) is not { } left || AsLoad(rightOperand, definitions) is not { } right)
                continue;


            var (leftBoxed, leftType) = ElementClassOf(method.AppContext, left, definitions);
            var (rightBoxed, rightType) = ElementClassOf(method.AppContext, right, definitions);

            // one side is the boxed object's class, the other the value type's class
            var (subject, valueType) = leftBoxed != null && rightType != null ? (leftBoxed, rightType) : (rightBoxed, leftType);
            if (subject == null || valueType is not { IsValueType: true })
                continue;

            // the mismatch path must be a plain InvalidCastException throw
            var fallthrough = block.Successors.FirstOrDefault(s => !ReferenceEquals(s, jumpTarget));
            var mismatch = check.OpCode == OpCode.CheckNotEqual ? jumpTarget : fallthrough;
            var proceed = ReferenceEquals(mismatch, jumpTarget) ? fallthrough : jumpTarget;
            if (mismatch == null || proceed == null || !IsInvalidCastThrow(mismatch))
            {
                Logging.Logger.VerboseNewline($"unbox check at block {block.ID}: mismatch block {mismatch?.ID} is [{(mismatch == null ? "" : string.Join(" | ", mismatch.Instructions))}]", "Unbox");
                continue;
            }

            // drop the check, keep only the proceeding edge
            jump.OpCode = OpCode.Nop;
            jump.SetOperands();
            if (!ReferenceEquals(proceed, fallthrough))
                block.Instructions.Add(new Instruction(-1, OpCode.Jump, proceed));
            block.Successors.Remove(mismatch);
            mismatch.Predecessors.Remove(block);
            block.CalculateBlockType();

            // and the helper call on the same object is the typed unbox
            foreach (var call in cfg.Instructions.Where(i => i.IsCall && i.Operands is [StringLiteral { Value: var name }, _, LocalVariable arg, ..] && UnboxHelpers.Contains(name) && ReferenceEquals(arg, subject)).ToList())
                KeyFunctionRecovery.RewriteUnboxAs(call, method, valueType);

            changed = true;
        }

        if (changed)
        {
            cfg.RemoveUnreachableBlocks();
            DeadCodeEliminator.Run(cfg);
        }
    }

    private static MemoryOperand? AsLoad(IOperand operand, Dictionary<LocalVariable, Instruction> definitions) =>
        operand switch
        {
            MemoryOperand memory => memory,
            LocalVariable local when definitions.TryGetValue(local, out var definition) && definition is { OpCode: OpCode.Move, Operands: [_, MemoryOperand loaded] } => loaded,
            _ => null
        };

    // [klass + element_class]: the object whose klass it is (when loaded from an object), and the class type when it is a typeof
    private static (LocalVariable? Boxed, TypeAnalysisContext? Type) ElementClassOf(ApplicationAnalysisContext app, MemoryOperand memory, Dictionary<LocalVariable, Instruction> definitions)
    {
        if (memory is not { Index: null, Scale: 0, Addend: var offset, Base: LocalVariable klass }
            || offset != RuntimeLayoutContract.Offset(app, "Il2CppClass.element_class", ElementClassOffset))
            return (null, null);

        if (klass.Type is RuntimeClassTypeAnalysisContext { RepresentedType: { } represented })
        {
            // a klass loaded from an object is that object's class: typed by the object's static type, not a typeof
            if (definitions.TryGetValue(klass, out var definition) && definition is { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Index: null, Scale: 0, Addend: 0, Base: LocalVariable obj }] })
                return (obj, null);

            return (null, represented);
        }

        if (definitions.TryGetValue(klass, out var load) && load is { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Index: null, Scale: 0, Addend: 0, Base: LocalVariable boxed }] })
            return (boxed, null);

        // the klass may still be the bare typeof usage the local was assigned, before the local itself was typed
        if (load is { OpCode: OpCode.Move, Operands: [_, TypeAnalysisContext assigned] })
            return (null, assigned is RuntimeClassTypeAnalysisContext runtimeClass ? runtimeClass.RepresentedType : assigned);

        return (null, null);
    }

    private static bool IsInvalidCastThrow(Block block)
    {
        var real = block.Instructions.Where(i => i.OpCode != OpCode.Nop && i.OpCode != OpCode.Return).ToList();
        return real.Count switch
        {
            1 => real[0] is { OpCode: OpCode.Throw, Operands: [TypeAnalysisContext { FullName: "System.InvalidCastException" }] },
            2 => real[0] is { OpCode: OpCode.Newobj, Operands: [LocalVariable, TypeAnalysisContext { FullName: "System.InvalidCastException" }] } && real[1].OpCode == OpCode.Throw,
            _ => false
        };
    }
}
