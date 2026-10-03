using System.Linq;
using System.Collections.Generic;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Follows the runtime generic context chain and maps to actual values.
/// </summary>
public static class RgctxResolver
{
    public static bool Run(MethodAnalysisContext method)
    {
        var changed = false;

        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.OpCode != OpCode.Move || instruction.Operands.Count < 2)
                continue;

            if (instruction.Operands[0] is not LocalVariable destination)
                continue;

            if (instruction.Operands[1] is not MemoryOperand { Index: null, Scale: 0, Base: LocalVariable source } memory)
                continue;

            var resolved = ResolveLoad(source.Type, memory.Addend, method.AppContext.Binary.PointerSizeBytes);

            if (resolved == null)
                continue;

            // Wrappers are not unique objects, so compare what they contain, not references
            if (!DescribesSameThing(destination.Type, resolved))
                destination.Type = resolved;

            // The address read is meaningless in managed, so replace it
            instruction.SetOperand(1, resolved);
            changed = true;
        }

        return changed;
    }

    // Shared by native call preanalysis and the SSA fixed point. The load needs an already-proven metadata owner.
    internal static TypeAnalysisContext? ResolveLoad(TypeAnalysisContext? source, long offset, int pointerSize)
    {
        var klassOffset = RuntimeLayoutContract.Offset(source?.AppContext, "MethodInfo.klass", pointerSize == 4 ? 0x10 : 0x20);
        var rgctxOffset = RuntimeLayoutContract.Offset(source?.AppContext, "Il2CppClass.rgctx_data", pointerSize == 4 ? 0x60 : 0xC0);
        var methodRgctxOffset = RuntimeLayoutContract.Offset(source?.AppContext, "MethodInfo.rgctx_data", pointerSize == 4 ? 0x1C : 0x38);
        return source switch
            {
                // MethodInfo::klass - the instance the method belongs to, which is what carries the RGCTX
                RuntimeMethodInfoAnalysisContext info when offset == klassOffset && info.RepresentedMethod.DeclaringType is { } declaring
                    => new RuntimeClassTypeAnalysisContext(declaring, declaring.DeclaringAssembly),
                
                RuntimeMethodInfoAnalysisContext { RepresentedMethod: { } owningMethod } when offset == methodRgctxOffset && HasMethodRgctx(owningMethod)
                    => new MethodRgctxTableTypeAnalysisContext(owningMethod, owningMethod.CustomAttributeAssembly),

                RuntimeClassTypeAnalysisContext { RepresentedType: var owner } when offset == rgctxOffset
                    => new RgctxTableTypeAnalysisContext(owner, owner.DeclaringAssembly),

                RgctxTableTypeAnalysisContext table when offset >= 0 && offset / pointerSize <= int.MaxValue && offset % pointerSize == 0
                    => GetOrResolveEntry(table.ResolvedEntries, (int)(offset / pointerSize), () => ResolveTypeEntry(table.OwnerType, (int)(offset / pointerSize))),

                MethodRgctxTableTypeAnalysisContext table when offset >= 0 && offset / pointerSize <= int.MaxValue && offset % pointerSize == 0
                    => GetOrResolveEntry(table.ResolvedEntries, (int)(offset / pointerSize), () => ResolveMethodEntry(table.OwnerMethod, (int)(offset / pointerSize))),

                _ => null,
            };

    }

    private static bool DescribesSameThing(TypeAnalysisContext? existing, TypeAnalysisContext candidate) =>
        (existing, candidate) switch
        {
            (RuntimeClassTypeAnalysisContext a, RuntimeClassTypeAnalysisContext b) => ReferenceEquals(a.RepresentedType, b.RepresentedType),
            (RgctxTableTypeAnalysisContext a, RgctxTableTypeAnalysisContext b) => ReferenceEquals(a.OwnerType, b.OwnerType),
            (MethodRgctxTableTypeAnalysisContext a, MethodRgctxTableTypeAnalysisContext b) => ReferenceEquals(a.OwnerMethod, b.OwnerMethod),
            _ => ReferenceEquals(existing, candidate),
        };

    private static TypeAnalysisContext? GetOrResolveEntry(Dictionary<int, TypeAnalysisContext?> cache, int index, System.Func<TypeAnalysisContext?> resolve)
    {
        if (cache.TryGetValue(index, out var cached))
            return cached;

        return cache[index] = resolve();
    }

    private static TypeAnalysisContext? ResolveTypeEntry(TypeAnalysisContext instance, int index)
    {
        var definition = (instance as GenericInstanceTypeAnalysisContext)?.GenericType ?? instance;

        if (definition.Definition is not { } typeDefinition)
            return null;

        // an uninflated generic definition is shared code: its own parameters stand in for the arguments, so entries
        // that mention !0 inflate to T instead of failing
        IReadOnlyList<TypeAnalysisContext> typeArguments = (instance as GenericInstanceTypeAnalysisContext)?.GenericArguments
            ?? (definition.GenericParameters.Count > 0 ? definition.GenericParameters.Cast<TypeAnalysisContext>().ToList() : []);

        return ResolveEntry(typeDefinition.RgctXs, index, typeArguments, [], instance.AppContext);
    }

    // Only a generic method (or one on a generic type) gets a per-method rgctx table
    private static bool HasMethodRgctx(MethodAnalysisContext method) => method switch
    {
        ConcreteGenericMethodAnalysisContext concrete => concrete.MethodGenericParameters.Count > 0,
        _ => method.GenericParameters.Count > 0 || method.DeclaringType?.GenericParameters.Count > 0,
    };

    private static TypeAnalysisContext? ResolveMethodEntry(MethodAnalysisContext owner, int index)
    {
        // an uninflated definition is shared generic code, so its own parameters stand in for the arguments
        if (owner is not ConcreteGenericMethodAnalysisContext concrete)
        {
            return owner.Definition is not { } ownDefinition
                ? null
                : ResolveEntry(ownDefinition.RgctXs, index, owner.DeclaringType?.GenericParameters ?? [], owner.GenericParameters, owner.AppContext);
        }

        if (concrete.IsPartialInstantiation || concrete.BaseMethodContext.Definition is not { } definition)
            return null;

        return ResolveEntry(definition.RgctXs, index, concrete.TypeGenericParameters, concrete.MethodGenericParameters, concrete.AppContext);
    }

    private static TypeAnalysisContext? ResolveEntry(Il2CppRGCTXDefinition[] entries, int index, IReadOnlyList<TypeAnalysisContext> typeArguments, IReadOnlyList<TypeAnalysisContext> methodArguments, ApplicationAnalysisContext appContext)
    {
        if (index < 0 || index >= entries.Length)
        {
            Logging.Logger.VerboseNewline($"rgctx entry {index}: out of range ({entries.Length} entries)", "Rgctx");
            return null;
        }

        var entry = entries[index];

        // malformed/exotic metadata can make any of the lookups or inflations below throw, treat that as unresolvable
        try
        {
            switch (entry.type)
            {
                case Il2CppRGCTXDataType.IL2CPP_RGCTX_DATA_CLASS or Il2CppRGCTXDataType.IL2CPP_RGCTX_DATA_TYPE:
                {
                    var inflated = GenericInstantiation.Instantiate(appContext.ResolveIl2CppType(entry.Type), typeArguments, methodArguments);
                    return new RuntimeClassTypeAnalysisContext(inflated, inflated.DeclaringAssembly);
                }

                case Il2CppRGCTXDataType.IL2CPP_RGCTX_DATA_METHOD:
                {
                    var spec = entry.MethodSpec;

                    if (spec.MethodDefinition is not { } baseDefinition
                        || appContext.ResolveContextForMethod(baseDefinition) is not { DeclaringType: { } declaringType } baseContext)
                        return null;

                    var specTypeArguments = InflateAll(spec.GenericClassParams, typeArguments, methodArguments, appContext);
                    var specMethodArguments = InflateAll(spec.GenericMethodParams, typeArguments, methodArguments, appContext);

                    var inflatedMethod = specTypeArguments.Length == 0 && specMethodArguments.Length == 0
                        ? baseContext
                        : new ConcreteGenericMethodAnalysisContext(baseContext, specTypeArguments, specMethodArguments);

                    return new RuntimeMethodInfoAnalysisContext(inflatedMethod, declaringType.DeclaringAssembly);
                }

                default:
                    Logging.Logger.VerboseNewline($"rgctx entry {index}: unsupported kind {entry.type}", "Rgctx");
                    return null;
            }
        }
        catch (System.Exception e)
        {
            Logging.Logger.VerboseNewline($"rgctx entry {index}: {entry.type} failed: {e.Message}", "Rgctx");
            return null;
        }
    }

    private static TypeAnalysisContext[] InflateAll(Il2CppType[] types, IReadOnlyList<TypeAnalysisContext> typeArguments, IReadOnlyList<TypeAnalysisContext> methodArguments, ApplicationAnalysisContext appContext)
    {
        var result = new TypeAnalysisContext[types.Length];

        for (var i = 0; i < types.Length; i++)
        {
            result[i] = GenericInstantiation.Instantiate(appContext.ResolveIl2CppType(types[i]), typeArguments, methodArguments);
        }

        return result;
    }
}
