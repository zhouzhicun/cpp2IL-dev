using Cpp2IL.Core.Utils;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis.Inference;

/// <summary>
/// A resolved call's prototype types the locals around it: the return value takes the declared return type (a
/// constructor its declaring type, a shared generic body the receiver's instantiation), the receiver takes the
/// declaring type, a by-ref parameter types the local whose address is passed, and every other argument takes its
/// parameter type, refining an erased object. The injected helpers' object parameters are placeholders and are
/// skipped; a value that is a runtime klass on every path is never typed as an object.
/// </summary>
public sealed class CallPrototypeInferrer : ITypeInferrer
{
    public string Name => "call-prototype";

    private sealed class Facts
    {
        public required HashSet<LocalVariable> ValueRefinable { get; init; }
        public required Dictionary<LocalVariable, LocalVariable> AddressesOf { get; init; }
        public required HashSet<LocalVariable> KlassResults { get; init; }
        public required Dictionary<LocalVariable, Instruction> DefinitionOf { get; init; }
    }

    private const string ScratchKey = "call-prototype-facts";

    public static bool Run(MethodAnalysisContext method)
    {
        var changed = SeedResults(method);
        var context = InferenceContext.Build(method);
        var inferrer = new CallPrototypeInferrer();
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
            changed |= inferrer.Infer(instruction, context);
        return changed;
    }

    internal static bool SeedResults(MethodAnalysisContext method)
    {
        var changed = false;
        var instructions = method.ControlFlowGraph!.Instructions.ToList();
        foreach (var instruction in instructions)
            if (instruction.Destination is LocalVariable result && CallSiteSignature.Read(instruction) is { Method: var callee, ResultType: { } type }
                && !(LocalVariables.IsInjectedHelper(callee) && type.FullName == "System.Object")
                && type != method.AppContext.SystemTypes.SystemVoidType)
                changed |= LocalVariables.SetTypeIfUnknown(result, type);
        // Preserve a generic producer along its complete SSA copies before an interface consumer types them.
        // Generic parameters deliberately do not participate in the reference constraint solver.
        var definitions = instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!).ToDictionary(g => g.Key, g => g.Count());
        bool copied;
        do
        {
            copied = false;
            foreach (var instruction in instructions)
                if (instruction is { OpCode: OpCode.Move, MemoryAccessSize: 0, NativeMemoryAccess: null, NativeMemoryLane: null,
                        Operands: [LocalVariable { Type: null } destination, LocalVariable { Type: GenericParameterTypeAnalysisContext parameter }] }
                    && (instruction.IntegerMoveWidth == 0 || instruction.IntegerMoveWidth == method.AppContext.Binary.PointerSizeBytes * 8)
                    && definitions[destination] == 1)
                    copied |= LocalVariables.SetTypeIfUnknown(destination, parameter);
            changed |= copied;
        } while (copied);
        return changed;
    }

    public bool Infer(Instruction instruction, InferenceContext context)
    {
        if (!instruction.HasSignatureArguments || instruction.Operands[0] is not MethodAnalysisContext calledMethod)
            return false;

        var method = context.Method;
        var facts = FactsOf(context);
        var changed = false;

        // the injected helpers (SIMD anchors, MulHigh, diagnostics) declare object parameters as placeholders:
        // stamping those onto the arguments would erase the types the idioms need (a Vector4 in a Q register).
        // Their return types are real (MulHigh is a long), so only the parameters are skipped.
        if (LocalVariables.IsInjectedHelper(calledMethod))
        {
            if (instruction.Destination is LocalVariable helperResult && calledMethod.ReturnType is { } helperReturn && helperReturn != method.AppContext.SystemTypes.SystemVoidType && helperReturn.FullName != "System.Object")
                changed |= LocalVariables.SetTypeIfUnknown(helperResult, helperReturn);
            return changed;
        }

        if (LocalVariables.WatchedRegister != null && instruction.Destination is LocalVariable watchedResult && watchedResult.Register.ToString() == LocalVariables.WatchedRegister)
            Logging.Logger.VerboseNewline($"watch call result {watchedResult}: callee {calledMethod.GetType().Name} {calledMethod.FullName} returns {calledMethod.ReturnType?.FullName} ({calledMethod.ReturnType?.GetType().Name}) deferred={GenericTypePreservation.ShouldDeferSharedGenericTyping(instruction, calledMethod)} receiver={(instruction.Operands.Count > 2 ? instruction.Operands[2] : null)}", "Watch");

        if (CallSiteSignature.Read(instruction) is not { } signature)
            return false;

        // Return value: a constructor yields its declaring type, otherwise the declared return type.
        if (instruction.Destination is LocalVariable returnValue)
        {
            var producedType = signature.ResultType;

            if (producedType != method.AppContext.SystemTypes.SystemVoidType)
                changed |= LocalVariables.SetTypeIfUnknown(returnValue, producedType);
        }

        // Call operands: target, return value, this, parameters...; CallVoid: target, this, parameters...
        var thisParamIndex = instruction.OpCode == OpCode.CallVoid ? 1 : 2;

        if (!calledMethod.IsStatic && instruction.Operands[thisParamIndex] is LocalVariable thisParam && !IsKlassValue(thisParam, facts, []))
        {
            if (thisParam.Type == null)
            {
                var chain = facts.DefinitionOf.TryGetValue(thisParam, out var d) ? d.ToString() : "?";
                if (d is { OpCode: OpCode.Phi })
                    chain += " | inputs: " + string.Join(" ; ", d.Operands.Skip(1).Select(o => o is LocalVariable l && facts.DefinitionOf.TryGetValue(l, out var ld) ? ld.ToString() : o.ToString()));
                Logging.Logger.VerboseNewline($"this typing: {thisParam} := {chain} <- {calledMethod.DeclaringType?.FullName} ({calledMethod.Name})", "Typing");
            }
            changed |= LocalVariables.SetTypeIfUnknown(thisParam, signature.ReceiverType);
        }

        // Value type instance method, first arg is address of value, but we need to type the value
        if (!calledMethod.IsStatic && Addressed(instruction.Operands[thisParamIndex], facts) is { } addressedReceiver
            && signature.ReceiverType is { IsValueType: true } valueType)
            changed |= LocalVariables.SetTypeIfUnknown(addressedReceiver, valueType);

        // Remaining arguments map positionally onto the callee's declared parameters.
        var paramOffset = calledMethod.IsStatic ? 1 : 2;
        if (instruction.OpCode == OpCode.Call) // Skip the return value operand
            paramOffset += 1;

        for (var i = paramOffset; i < instruction.Operands.Count; i++)
        {
            var parameterIndex = i - paramOffset;
            if (parameterIndex > calledMethod.Parameters.Count - 1) // Probably MethodInfo*
                continue;

            var parameterType = signature.ParameterType(parameterIndex);

            if (parameterType is ByRefTypeAnalysisContext { ElementType: { } referencedType } && Addressed(instruction.Operands[i], facts) is { } referenced)
            {
                changed |= LocalVariables.SetTypeIfUnknown(referenced, referencedType);
                continue;
            }

            // an erased object passed where a precise reference type is expected was that type (backwards inference)
            if (instruction.Operands[i] is LocalVariable local && !IsKlassValue(local, facts, []))
                changed |= LocalVariables.SetTypeIfUnknown(local, parameterType) || LocalVariables.RefineErased(local, parameterType) || LocalVariables.RefineErasedValue(local, parameterType, facts.ValueRefinable);
        }

        return changed;
    }

    private static LocalVariable? Addressed(IOperand operand, Facts facts) => operand switch
    {
        AddressOf { Target: LocalVariable direct } => direct,
        LocalVariable local when facts.AddressesOf.TryGetValue(local, out var indirect) => indirect,
        _ => null,
    };

    // a value that is a klass on every path (init results, typeof usages, phis/copies of those) is never an object
    private static bool IsKlassValue(LocalVariable local, Facts facts, HashSet<LocalVariable> visited)
    {
        if (facts.KlassResults.Contains(local) || local.Type is RuntimeClassTypeAnalysisContext)
            return true;
        if (!visited.Add(local) || !facts.DefinitionOf.TryGetValue(local, out var definition))
            return false;
        return definition switch
        {
            { OpCode: OpCode.Move, Operands: [_, TypeAnalysisContext] } => true,
            { OpCode: OpCode.Move, Operands: [_, LocalVariable copied] } => IsKlassValue(copied, facts, visited),
            { OpCode: OpCode.Phi } => definition.Operands.Count > 1 && definition.Operands.Skip(1).All(o => o is LocalVariable input && IsKlassValue(input, facts, visited)),
            _ => false,
        };
    }

    private static Facts FactsOf(InferenceContext context)
    {
        if (context.Scratch.TryGetValue(ScratchKey, out var cached))
            return (Facts)cached;

        var method = context.Method;

        // locals that are never treated as a reference, so an object type on them is erasure rather than a box
        var notRefinable = new HashSet<LocalVariable>();
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.OpCode is OpCode.Box or OpCode.Newobj && instruction.Destination is LocalVariable boxed)
                notRefinable.Add(boxed);
            foreach (var operand in instruction.Operands)
                switch (operand)
                {
                    case MemoryOperand { Base: LocalVariable memoryBase }: notRefinable.Add(memoryBase); break;
                    case MemoryOperand { Index: LocalVariable memoryIndex }: notRefinable.Add(memoryIndex); break;
                    case FieldReference { Local: { } fieldLocal }: notRefinable.Add(fieldLocal); break;
                    case ArrayAccess { Array: { } arrayLocal }: notRefinable.Add(arrayLocal); break;
                    case ArrayLength { Array: { } lengthLocal }: notRefinable.Add(lengthLocal); break;
                    case AddressOf { Target: LocalVariable addressed }: notRefinable.Add(addressed); break;
                }
        }
        var valueRefinable = new HashSet<LocalVariable>(method.ControlFlowGraph!.Instructions
            .SelectMany(i => i.Operands).OfType<LocalVariable>().Where(l => !notRefinable.Contains(l)));

        // A lea and the call it's passed to are still separate here. The address only gets folded into the
        // call later, so an argument's address-of has to be found through the local carrying it.
        var addressesOf = new Dictionary<LocalVariable, LocalVariable>();
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
            if (instruction.OpCode == OpCode.Move && instruction.Operands[0] is LocalVariable pointer && instruction.Operands[1] is AddressOf { Target: LocalVariable pointee })
                addressesOf[pointer] = pointee;

        // a metadata-init result is a klass, never an object: with link-time dead-argument elimination the compiler
        // leaves it in x0 when calling a method that ignores its this, and that must not type it as the receiver
        var klassResults = new HashSet<LocalVariable>();
        var keyFunctions = method.AppContext.GetOrCreateKeyFunctionAddresses();
        var definitionOf = new Dictionary<LocalVariable, Instruction>();
        foreach (var instruction in method.ControlFlowGraph.Instructions)
        {
            if (instruction.Operands.Count > 0 && instruction.Operands[0] is LocalVariable defined && instruction.IsAssignment)
                definitionOf.TryAdd(defined, instruction);
            if (instruction is { OpCode: OpCode.Call, Operands: [var callee, LocalVariable klassResult, ..] } && LocalVariables.IsMetadataInit(callee, keyFunctions))
                klassResults.Add(klassResult);
        }

        var facts = new Facts { ValueRefinable = valueRefinable, AddressesOf = addressesOf, KlassResults = klassResults, DefinitionOf = definitionOf };
        context.Scratch[ScratchKey] = facts;
        return facts;
    }
}
