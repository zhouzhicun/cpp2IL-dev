using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// The type test shared generic code emits for <c>(T)obj</c> when T may be a value type or an enum: the object's class
/// and T's class are compared through their <c>element_class</c> (<c>[klass+0x40]</c> on 64-bit), so an enum matches
/// its underlying type. Folded back into an <see cref="OpCode.IsInst"/> of the object as T, which the unbox that
/// follows then reads its type from.
/// </summary>
public static class ElementClassCheckRecovery
{
    private const int ElementClassOffset64 = 0x40;

    public static void Run(MethodAnalysisContext method)
    {
        if (method.AppContext.Binary.is32Bit)
            return;

        var cfg = method.ControlFlowGraph!;
        var definitions = new Dictionary<LocalVariable, Instruction>();
        foreach (var instruction in cfg.Instructions)
            if (instruction.Destination is LocalVariable defined)
                definitions.TryAdd(defined, instruction);

        var changed = false;
        foreach (var block in cfg.Blocks)
        {
            if (block.BlockType != BlockType.TwoWay || block.Instructions.Count == 0
                || block.Instructions[^1] is not { OpCode: OpCode.ConditionalJump, Operands: [Block, LocalVariable condition] }
                || TypeHierarchyCheckRecovery.Chase(definitions, condition) is not { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, var left, var right] } check
                || !ReferenceEquals(check.Operands[0], condition))
                continue;

            if (Subject(method.AppContext, definitions, left) is { } subject && TargetOf(method.AppContext, definitions, right) is { } target)
                changed |= Fold(method, block, check, subject, target, condition, definitions);
            else if (Subject(method.AppContext, definitions, right) is { } swappedSubject && TargetOf(method.AppContext, definitions, left) is { } swappedTarget)
                changed |= Fold(method, block, check, swappedSubject, swappedTarget, condition, definitions);
        }

        if (changed)
            DeadCodeEliminator.Run(cfg);
    }

    private static bool Fold(MethodAnalysisContext method, Block block, Instruction check, LocalVariable subject, TypeAnalysisContext target, LocalVariable condition, Dictionary<LocalVariable, Instruction> definitions)
    {
        var at = block.Instructions.IndexOf(check);
        if (at < 0)
            return false;

        var instance = new LocalVariable("isInstance", new Register(null, "ISINST"), Inference.TypeTestResultInferrer.ResultType(target));
        var isInst = new Instruction(-1, OpCode.IsInst, instance, target, subject);
        block.Instructions.Insert(at, isInst);
        check.SetOperands(condition, instance, new Immediate(0));
        check.OpCode = check.OpCode == OpCode.CheckEqual ? OpCode.CheckNotEqual : OpCode.CheckEqual;
        definitions[instance] = isInst;
        Logging.Logger.VerboseNewline($"element class check in {method.DeclaringType?.Name}::{method.Name}: {subject} is {target.FullName}", "TypeHier");
        return true;
    }

    // [objKlass+0x40] where objKlass is the object's klass load: the object
    private static LocalVariable? Subject(ApplicationAnalysisContext app, Dictionary<LocalVariable, Instruction> definitions, IOperand operand)
    {
        if (TypeHierarchyCheckRecovery.AsMemory(definitions, operand) is not { Index: null, Scale: 0, Addend: var offset, Base: LocalVariable klass }
            || offset != RuntimeLayoutContract.Offset(app, "Il2CppClass.element_class", ElementClassOffset64))
            return null;

        // (the klass local may well be typed Il2CppClass<Object> after the object it was read from: it is still the
        // object's class, not a known one - what matters is that it was loaded from an object)
        if (TypeHierarchyCheckRecovery.Chase(definitions, klass) is not { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Index: null, Scale: 0, Addend: 0, Base: LocalVariable subject }] })
            return null;

        return subject.Type is RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext ? null : subject;
    }

    // [T's klass+0x40] where T's klass is a typeof / rgctx-derived class: T
    private static TypeAnalysisContext? TargetOf(ApplicationAnalysisContext app, Dictionary<LocalVariable, Instruction> definitions, IOperand operand)
    {
        if (TypeHierarchyCheckRecovery.AsMemory(definitions, operand) is not { Index: null, Scale: 0, Addend: var offset, Base: LocalVariable klass }
            || offset != RuntimeLayoutContract.Offset(app, "Il2CppClass.element_class", ElementClassOffset64))
            return null;

        return TypeHierarchyCheckRecovery.TargetType(definitions, klass) is { IsInterface: false } target ? target : null;
    }
}
