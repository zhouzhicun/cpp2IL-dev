using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis.Inference;

/// <summary>A producer fact or a use-site bound, with the native instruction retained for diagnostics.</summary>
public sealed record ReferenceTypeEvidence(TypeAnalysisContext Type, int Priority, string Rule, ulong Address,
    Instruction? UseSite = null);

public sealed record ReferenceTypeResolution(TypeAnalysisContext? Type, bool HasConflict,
    IReadOnlyList<ReferenceTypeEvidence> Evidence, bool PendingSource = false);

/// <summary>
/// Collect before choosing: consumers constrain a value, they do not each get to stamp their prototype onto it.
/// Only version-stable reference copies are equality edges. Phi, casts, boxes and pointer arithmetic are boundaries.
/// This runs again when field/call resolution exposes new producer facts.
/// </summary>
public static class ReferenceTypeConstraints
{
    private const int ReturnBound = 10, UseBound = 20, Exact = 40;
    internal const int Producer = 30;

    public static bool IsReference(TypeAnalysisContext? type) => type is { IsValueType: false }
        and not (GenericParameterTypeAnalysisContext or ByRefTypeAnalysisContext or PointerTypeAnalysisContext)
        && !LocalVariables.IsMetadataHandle(type);

    internal static bool Allows(LocalVariable local, TypeAnalysisContext? proposed)
    {
        // SSA destruction may release a constraint group with several definitions.
        // The public parameter contract survives that release: a narrowed temporary
        // on one branch must never retype the shared entry parameter on every branch.
        if ((local.IsThis || local.ParameterIndex >= 0) && local.Type != null && proposed != null
            && !Same(local.Type, proposed)) return false;
        return local.ReferenceTypeResolution is not { } resolution || proposed == null
            || !resolution.PendingSource && Same(resolution.Type, proposed);
    }

    public static bool Run(MethodAnalysisContext method)
    {
        var instructions = method.ControlFlowGraph!.Instructions.ToList();
        var definitions = new Dictionary<LocalVariable, List<Instruction>>();
        var locals = new HashSet<LocalVariable>(method.ParameterLocals);
        foreach (var instruction in instructions)
        {
            foreach (var operand in instruction.Operands)
                foreach (var local in OperandLocals(operand)) locals.Add(local);
            if (instruction.Destination is LocalVariable dest)
            {
                if (!definitions.TryGetValue(dest, out var list)) definitions[dest] = list = [];
                list.Add(instruction);
            }
        }

        // Native register-pair results may not have been typed yet. Their copies still carry aggregate bits;
        // IntegerAggregateReferenceProjection must extract a reference field before a consumer can constrain it.
        // isinst and box always produce managed references, including when their
        // metadata operand is T or a value type. A later copy to a generic local
        // must not propagate its non-reference classification back across this
        // producer boundary. Only a unique definition can establish this fact.
        var boxedReferences = definitions.Where(pair => pair.Value.Count == 1
            && pair.Value[0].OpCode is OpCode.IsInst or OpCode.ArrayElementIsInst or OpCode.Box).Select(pair => pair.Key).ToHashSet();
        var testedReferences = TypeTestResultInferrer.ProvenResults(instructions).Where(p => IsReference(p.Value)).ToDictionary(p => p.Key, p => p.Value);
        boxedReferences.UnionWith(testedReferences.Keys);
        var nonReferences = locals.Where(l => l.Type != null && !IsReference(l.Type) && !boxedReferences.Contains(l)).ToHashSet();
        var keyFunctions = method.AppContext.GetOrCreateKeyFunctionAddresses();
        foreach (var instruction in instructions)
        {
            if (instruction.Destination is not LocalVariable dest) continue;
            var produced = ProducedType(instruction);
            if (produced != null && !IsReference(produced)
                || instruction.IntegerAggregateLowLaneType != null || instruction.IntegerAggregateReturnCall != null
                || instruction.IsCall && LocalVariables.IsMetadataInit(instruction.Operands[0], keyFunctions))
                nonReferences.Add(dest);
        }
        bool grew;
        do
        {
            grew = false;
            foreach (var instruction in instructions)
            {
                if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable to, LocalVariable from] }
                    && (nonReferences.Contains(to) || nonReferences.Contains(from)))
                {
                    if (!boxedReferences.Contains(to)) grew |= nonReferences.Add(to);
                    if (!boxedReferences.Contains(from)) grew |= nonReferences.Add(from);
                }
                if (instruction is { OpCode: OpCode.Phi, Destination: LocalVariable joined }
                    && !boxedReferences.Contains(joined)
                    && instruction.Operands.Skip(1).OfType<LocalVariable>().Any(nonReferences.Contains))
                    grew |= nonReferences.Add(joined);
            }
        } while (grew);

        // Out of SSA a register can hold unrelated values on different paths. Do not connect such a register.
        var eligible = locals.Where(l => (l.Type == null || IsReference(l.Type) || boxedReferences.Contains(l))
            && !nonReferences.Contains(l)
            && (!definitions.TryGetValue(l, out var d) || d.Count == 1 || testedReferences.ContainsKey(l))).ToHashSet();
        var changed = false;
        void Release(LocalVariable local)
        {
            if (local.ReferenceTypeResolution is not { } old) return;
            if (Same(local.Type, old.Type) && !Same(local.Type, local.ReferenceTypeSeed))
            { local.Type = local.ReferenceTypeSeed; changed = true; }
            local.ReferenceTypeResolution = null;
        }
        foreach (var local in locals)
            if (!eligible.Contains(local)) Release(local);
        var parent = eligible.ToDictionary(l => l, l => l);
        LocalVariable Root(LocalVariable local)
        {
            var root = local;
            while (!ReferenceEquals(parent[root], root)) root = parent[root];
            while (!ReferenceEquals(local, root)) { var next = parent[local]; parent[local] = root; local = next; }
            return root;
        }
        foreach (var instruction in instructions)
            if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable to, LocalVariable from] }
                && eligible.Contains(to) && eligible.Contains(from)
                && (instruction.IntegerMoveWidth == 0 || instruction.IntegerMoveWidth == method.AppContext.Binary.PointerSizeBytes * 8))
                parent[Root(to)] = Root(from);

        var facts = new Dictionary<LocalVariable, List<ReferenceTypeEvidence>>();
        void Add(LocalVariable local, TypeAnalysisContext? type, int priority, string rule, ulong address = 0,
            Instruction? useSite = null)
        {
            if (!eligible.Contains(local) || !IsReference(type)) return;
            // Object is a weak static bound, except for an exact allocation/box/branch join.
            if (type!.FullName == "System.Object" && priority != Exact) priority = priority >= Producer ? 1 : 0;
            var root = Root(local);
            if (!facts.TryGetValue(root, out var list)) facts[root] = list = [];
            if (!list.Any(f => f.Priority == priority && f.Rule == rule && f.Address == address
                && ReferenceEquals(f.UseSite, useSite) && Same(f.Type, type)))
                list.Add(new(type, priority, rule, address, useSite));
        }

        foreach (var local in eligible)
        {
            if (!definitions.TryGetValue(local, out var d)
                || d[0] is not { OpCode: OpCode.Move, Operands: [_, LocalVariable] })
            {
                // Do not promote a previous consumer inference into independent producer evidence.
                if (local.ReferenceTypeResolution == null || !Same(local.Type, local.ReferenceTypeResolution.Type))
                    local.ReferenceTypeSeed = local.Type;
                // Array.CreateInstance, for example, declares Array but a dedicated recovery can prove string[,].
                // Keep independently established refinements compatible with the producer's static contract.
                var declared = d == null ? null : ProducedType(d[0]);
                if (declared == null || local.ReferenceTypeSeed != null && Assignable(local.ReferenceTypeSeed, declared))
                    Add(local, local.ReferenceTypeSeed, Producer, "existing-source");
            }
            if (method.ParameterLocals.Contains(local))
                Add(local, local.Type, Producer, "method-parameter");
        }

        var phiEvidence = ReferencePhiEvidence.Collect(definitions, method.AppContext.Binary.PointerSizeBytes * 8, ProducedType);
        foreach (var (local, type) in testedReferences) Add(local, type, Exact, "type-test-producer-boundary");
        foreach (var instruction in instructions)
        {
            var at = instruction.Address;
            if (NativeArrayAllocation.ResultType(instruction) is { } allocatedArray && instruction.Destination is LocalVariable allocation)
                Add(allocation, allocatedArray, Exact, "native-array-allocation", at);
            if (NativeArrayElementType(instruction) is { } nativeElement && instruction.Destination is LocalVariable element)
                Add(element, nativeElement, Producer, "native-array-element", at);
            switch (instruction)
            {
                case { OpCode: OpCode.ConstructObject, Operands: [LocalVariable dest, MethodAnalysisContext constructor, ..] }:
                    // Constructor recovery replaces Newobj after proving the allocation/receiver pair.
                    // Its exact producer fact must survive that rewrite: the old allocation resolution
                    // can have a null seed, so releasing it would erase the object's known field layout.
                    Add(dest, constructor.DeclaringType, Exact, "constructed-object", at);
                    break;
                case { OpCode: OpCode.Newobj, Operands: [LocalVariable dest, var klass, ..] }:
                    Add(dest, klass switch
                    {
                        LocalVariable { Type: RuntimeClassTypeAnalysisContext c } => c.RepresentedType,
                        RuntimeClassTypeAnalysisContext c => c.RepresentedType,
                        TypeAnalysisContext t => t,
                        _ => dest.Type
                    }, Exact, "allocation", at);
                    break;
                case { OpCode: OpCode.Box, Destination: LocalVariable dest }:
                    Add(dest, method.AppContext.SystemTypes.SystemObjectType, Exact, "boxed-object", at);
                    break;
                case { OpCode: OpCode.NewArr, Operands: [LocalVariable dest, TypeAnalysisContext array, ..] }:
                    Add(dest, array, Exact, "array-allocation", at);
                    break;
                case { OpCode: OpCode.ReadMemory or OpCode.Convert or OpCode.FloatToInteger or OpCode.IntegerToFloat or OpCode.RoundFloat or OpCode.FloatMinMax or OpCode.BitCast,
                    Operands: [LocalVariable dest, TypeAnalysisContext target, ..] }:
                    Add(dest, target, Producer, "explicit-read-or-conversion", at);
                    break;
                case { OpCode: OpCode.IsInst, Operands: [LocalVariable dest, TypeAnalysisContext target, _] }:
                    Add(dest, testedReferences.GetValueOrDefault(dest) ?? TypeTestResultInferrer.ResultType(target), Exact, "type-test-result", at);
                    break;
                case { OpCode: OpCode.ArrayElementIsInst, Operands: [LocalVariable dest, _, LocalVariable { Type: SzArrayTypeAnalysisContext array }] }:
                    Add(dest, array.ElementType, Producer, "dynamic-array-type-test", at);
                    break;
                case { OpCode: OpCode.Move, Operands: [LocalVariable dest, FieldReference field] }:
                    Add(dest, field.Field.FieldType, Producer, "field-load", at);
                    break;
                case { OpCode: OpCode.ReadSelectedStaticField or OpCode.AddressSelectedStaticField, Operands: [LocalVariable dest, _, StaticFieldChoices choices] }:
                    Add(dest, choices.FieldType, Producer, "selected-static-field-load", at);
                    break;
                case { OpCode: OpCode.Move, MemoryAccessSize: var width,
                    NativeMemoryAccess: { ByteCount: var nativeWidth, Ordered: false },
                    Operands: [LocalVariable dest, MemoryOperand { Index: null, Scale: 0, Addend: 0,
                        Base: LocalVariable { Type: ByRefTypeAnalysisContext { ElementType: { } referent } } }] }
                    when width == method.AppContext.Binary.PointerSizeBytes && nativeWidth == width
                         && referent.FullName != "System.Object":
                    // A full pointer-sized load through ref T is a T producer. Inlined List<T>
                    // methods often reload the list from a saved ref field on every branch;
                    // treating that load as unresolved leaves _items/_size/_version opaque.
                    // ref object carries no concrete class evidence and must retain the
                    // existing virtual-call recovery path for the loaded object's slot.
                    Add(dest, referent, Producer, "managed-byref-load", at);
                    break;
                case { OpCode: OpCode.Move, Operands: [LocalVariable dest, ArrayAccess { Array.Type: SzArrayTypeAnalysisContext array }] }:
                    Add(dest, array.ElementType, Producer, "array-load", at);
                    break;
                case { OpCode: OpCode.Move, Operands: [FieldReference field, LocalVariable value] }:
                    Add(value, field.Field.FieldType, UseBound, "field-store", at, instruction);
                    break;
                case { OpCode: OpCode.Return, Operands: [LocalVariable value] }:
                    Add(value, method.ReturnType, ReturnBound, "method-return", at, instruction);
                    break;
                case { OpCode: OpCode.Phi, Destination: LocalVariable dest }:
                    if (phiEvidence.TryGetValue(dest, out var types))
                        Add(dest, CommonType(types, method.AppContext.SystemTypes.SystemObjectType), Exact, "phi-join", at);
                    break;
            }

            if (CallSiteSignature.Read(instruction) is not { } signature || LocalVariables.IsInjectedHelper(signature.Method))
                continue;
            var callee = signature.Method;
            var first = instruction.OpCode == OpCode.CallVoid ? 1 : 2;
            if (instruction.Destination is LocalVariable result)
                Add(result, signature.ResultType, Producer, "call-result", at);
            if (!callee.IsStatic && first < instruction.Operands.Count && instruction.Operands[first] is LocalVariable receiver)
                Add(receiver, signature.ReceiverType, UseBound, "call-receiver", at, instruction);
            var start = first + (callee.IsStatic ? 0 : 1);
            for (var p = 0; p < callee.Parameters.Count && start + p < instruction.Operands.Count; p++)
            {
                var argument = instruction.Operands[start + p];
                if (signature.ParameterType(p) is ByRefTypeAnalysisContext byref)
                {
                    // ref/out declares the storage type, not merely a possible use of its old value.
                    // The address can still be a separate SSA local before simplification folds the lea.
                    if (argument is LocalVariable pointer && definitions.TryGetValue(pointer, out var addressDefinitions)
                        && addressDefinitions is [{ OpCode: OpCode.Move, Operands: [_, AddressOf address] }])
                        argument = address;
                    if (argument is AddressOf { Target: LocalVariable storage })
                        Add(storage, byref.ElementType, Producer, "byref-storage", at);
                }
                else if (argument is LocalVariable local)
                    Add(local, signature.ParameterType(p), UseBound, "call-argument", at, instruction);
            }
        }

        ReferenceUseScope? useScope = null;
        foreach (var group in eligible.GroupBy(Root))
        {
            if (!facts.TryGetValue(group.Key, out var evidence) || !evidence.Any(f => f.Priority > 0))
            {
                foreach (var local in group) Release(local);
                continue;
            }
            var members = group.ToHashSet();
            var groupPending = members.Any(l => definitions.TryGetValue(l, out var d) && Pending(d[0], members));
            // A concrete producer describes the value on every copy edge. A consumer
            // on one selector branch only describes executions reaching that use.
            // Do not let it narrow the entry copy used by an unrelated sibling branch.
            var hasProducer = evidence.Any(e => e.Priority >= Producer);
            var strongestPriority = evidence.Max(e => e.Priority);
            var strongestTypes = evidence.Where(e => e.Priority == strongestPriority).Select(e => e.Type).ToList();
            var strongType = strongestTypes.FirstOrDefault(t => strongestTypes.All(bound => Assignable(t, bound)));
            if (evidence.Any(e => e.UseSite != null
                && (!hasProducer || strongType == null || !Assignable(strongType, e.Type))))
            {
                useScope ??= new ReferenceUseScope(method.ControlFlowGraph, definitions);
                var applicable = members.ToDictionary(local => local, _ => new List<ReferenceTypeEvidence>());
                // Visit each use region once while it is hot in the bounded scope
                // cache. A member-first traversal would thrash on large copy groups
                // with more use blocks than the cache can retain.
                foreach (var fact in evidence)
                    foreach (var local in members)
                        if (fact.UseSite == null || useScope.Contains(local, fact.UseSite)) applicable[local].Add(fact);
                foreach (var local in members)
                {
                    Apply([local], applicable[local], groupPending);
                }
            }
            else Apply(members, evidence, groupPending);
        }
        return changed;

        void Apply(IEnumerable<LocalVariable> targets, List<ReferenceTypeEvidence> evidence, bool groupPending)
        {
            var highest = evidence.Count == 0 ? 0 : evidence.Max(f => f.Priority);
            var strongest = evidence.Where(f => f.Priority == highest).Select(f => f.Type).ToList();
            // A candidate must satisfy every equally strong bound; picking the first gives order-dependent layouts.
            var selected = strongest.FirstOrDefault(t => strongest.All(bound => Assignable(t, bound)));
            var conflict = highest > 0 && (selected == null || evidence.Any(e => e.Priority > 0 && !Assignable(selected, e.Type)));
            if (highest > 0) selected ??= method.AppContext.SystemTypes.SystemObjectType;
            // A field/call producer may be resolved later in this very iteration. Do not let a weak consumer
            // guess bind its members irreversibly before that source has had a chance to provide its type.
            // This snapshot covers the whole copy group until the next solve, including fields rewritten mid-pass.
            var pending = highest < Producer && groupPending;
            var resolution = new ReferenceTypeResolution(selected, conflict, evidence, pending);
            foreach (var local in targets)
            {
                // Signature locals describe the public managed contract, not a recovered temporary cast.
                if (method.ParameterLocals.Contains(local))
                {
                    local.ReferenceTypeResolution = new(local.Type, conflict, evidence);
                    continue;
                }
                local.ReferenceTypeResolution = resolution;
                var applied = pending ? local.ReferenceTypeSeed : selected;
                if (!Same(local.Type, applied)) { local.Type = applied; changed = true; }
            }
        }
    }

    private static bool Pending(Instruction instruction, HashSet<LocalVariable> copies) => instruction switch
    {
        { OpCode: OpCode.Move, Operands: [_, MemoryOperand] } => NativeArrayElementType(instruction) == null,
        { OpCode: OpCode.Call, Operands: [MethodAnalysisContext method, ..] } =>
            !instruction.HasSignatureArguments || GenericTypePreservation.ShouldDeferSharedGenericTyping(instruction, method),
        { OpCode: OpCode.Call or OpCode.IndirectCall } => true,
        { OpCode: OpCode.Phi } => instruction.Operands.Skip(1).Any(o => o is not Immediate { Value: 0 }
            && o is not LocalVariable { Type: not null } && !(o is LocalVariable self && copies.Contains(self))),
        _ => false
    };

    private static TypeAnalysisContext? ProducedType(Instruction instruction) => instruction switch
    {
        { OpCode: OpCode.ReadSelectedStaticField or OpCode.AddressSelectedStaticField, Operands: [_, _, StaticFieldChoices choices] } => choices.FieldType,
        { OpCode: OpCode.ConstructObject, Operands: [_, MethodAnalysisContext constructor, ..] } => constructor.DeclaringType,
        { OpCode: OpCode.Call, Operands: [MethodAnalysisContext, ..] } => CallSiteSignature.Read(instruction)?.ResultType,
        { OpCode: OpCode.Move, Operands: [_, FieldReference field] } => field.Field.FieldType,
        { OpCode: OpCode.Move, Operands: [_, ArrayAccess { Array.Type: SzArrayTypeAnalysisContext array }] } => array.ElementType,
        { OpCode: OpCode.ExtractFloatAggregate, Operands: [_, TypeAnalysisContext aggregate, _, Immediate lane] }
            when Arm64HfaLayout.Get(aggregate) is { } layout && lane.Value >= 0 && lane.Value < layout.Count => layout[(int)lane.Value].Type,
        { OpCode: OpCode.ReadMemory or OpCode.Convert or OpCode.FloatToInteger or OpCode.IntegerToFloat or OpCode.RoundFloat or OpCode.FloatMinMax or OpCode.BitCast or OpCode.PackIntegerPair or OpCode.PackFloatAggregate
            or OpCode.ExtractIntegerWord or OpCode.NewArr, Operands: [_, TypeAnalysisContext type, ..] } => type,
        _ => NativeArrayElementType(instruction)
    };

    private static TypeAnalysisContext? NativeArrayElementType(Instruction instruction)
    {
        if (instruction is not { OpCode: OpCode.Move, Operands: [LocalVariable, MemoryOperand { Base: LocalVariable { Type: SzArrayTypeAnalysisContext array } } access] }) return null;
        var size = array.AppContext.Binary.PointerSizeBytes;
        // Reference slots are pointer-sized. A scalar lane of a value-type element proves no reference type.
        if ((!IsReference(array.ElementType) && array.ElementType is not GenericParameterTypeAnalysisContext)
            || instruction.MemoryAccessSize != 0 && instruction.MemoryAccessSize != size
            || access.Index != null && access.Scale != size
            || access.Addend < 4L * size || (access.Addend - 4L * size) % size != 0) return null;
        return array.ElementType;
    }

    private static IEnumerable<LocalVariable> OperandLocals(IOperand operand)
    {
        switch (operand)
        {
            case LocalVariable l: yield return l; break;
            case FieldReference f: yield return f.Local; break;
            case MemoryOperand m:
                if (m.Base is LocalVariable b) yield return b;
                if (m.Index is LocalVariable i) yield return i;
                break;
            case ArrayAccess a:
                yield return a.Array;
                if (a.Index is LocalVariable index) yield return index;
                break;
            case AddressOf a:
                foreach (var l in OperandLocals(a.Target)) yield return l;
                break;
        }
    }

    internal static TypeAnalysisContext CommonType(List<TypeAnalysisContext> types, TypeAnalysisContext fallback)
    {
        var seen = new HashSet<TypeAnalysisContext>();
        for (var candidate = types[0]; candidate != null && seen.Add(candidate); candidate = Base(candidate))
            if (types.All(t => Assignable(t, candidate))) return candidate;
        return fallback;
    }

    private static TypeAnalysisContext? Base(TypeAnalysisContext type) =>
        type is GenericInstanceTypeAnalysisContext g && (type.BaseType ?? g.GenericType.BaseType) is { } b
            ? GenericInstantiation.Instantiate(b, g.GenericArguments, []) : type.BaseType;

    internal static bool Same(TypeAnalysisContext? a, TypeAnalysisContext? b)
    {
        if (ReferenceEquals(a, b)) return true;
        if (a == null || b == null || a.GetType() != b.GetType() || a.DeclaringAssembly != b.DeclaringAssembly) return false;
        if (a is GenericParameterTypeAnalysisContext pa && b is GenericParameterTypeAnalysisContext pb)
            return ReferenceEquals(pa.Owner, pb.Owner) && pa.Type == pb.Type && pa.Index == pb.Index;
        if (a is GenericInstanceTypeAnalysisContext ga && b is GenericInstanceTypeAnalysisContext gb)
            return Same(ga.GenericType, gb.GenericType) && ga.GenericArguments.Count == gb.GenericArguments.Count
                && ga.GenericArguments.Zip(gb.GenericArguments).All(p => Same(p.First, p.Second));
        if (a is ByRefTypeAnalysisContext ra && b is ByRefTypeAnalysisContext rb) return Same(ra.ElementType, rb.ElementType);
        if (a is PointerTypeAnalysisContext xa && b is PointerTypeAnalysisContext xb) return Same(xa.ElementType, xb.ElementType);
        if (a is SzArrayTypeAnalysisContext aa && b is SzArrayTypeAnalysisContext ab) return Same(aa.ElementType, ab.ElementType);
        if (a is ArrayTypeAnalysisContext ma && b is ArrayTypeAnalysisContext mb) return ma.Rank == mb.Rank && Same(ma.ElementType, mb.ElementType);
        return a.Definition != null || b.Definition != null ? a.Definition == b.Definition : a.FullName == b.FullName;
    }

    internal static bool Assignable(TypeAnalysisContext? type, TypeAnalysisContext bound)
    {
        if (type == null) return false;
        var pending = new Stack<TypeAnalysisContext>(); pending.Push(type);
        var visited = new HashSet<string>();
        while (pending.Count > 0 && visited.Count < 128)
        {
            var current = pending.Pop();
            if (Same(current, bound) || bound.FullName == "System.Object" && IsReference(current)) return true;
            if (!visited.Add(current.FullName)) continue;
            if (Base(current) is { } parent) pending.Push(parent);
            if (current is GenericInstanceTypeAnalysisContext g)
                foreach (var contract in g.GenericType.InterfaceContexts)
                    pending.Push(GenericInstantiation.Instantiate(contract, g.GenericArguments, []));
            else
                foreach (var contract in current.InterfaceContexts) pending.Push(contract);
        }
        return false;
    }
}
