using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Finds exception throw helper functions. These eventually look up the type they throw by name
/// (via <c>Class::FromName(corlib, "System", "NullReferenceException")</c>), so the type name appears
/// as a plain C string in the helper's body.
/// </summary>
public static class ThrowHelperRecovery
{
    private const int MaxDepth = 5;
    private const int ShallowDepth = 2;
    private const int MaxRaiserDepth = 3;
    private const int MaxStringLength = 64;

    public static TypeAnalysisContext? GetThrownException(ApplicationAnalysisContext appContext, ulong address)
    {
        // A helper that names its exception itself, or through what it directly calls (the codegen raise/get
        // helpers), is one whether or not it returns (the "get" helpers hand the object back). A name that is only
        // reachable deeper down is a runtime function that can fail (metadata lookups raising out of memory):
        // that is a throw helper only if it is known never to return.
        var shallowName = ResolveName(appContext, address, 0, [], out _, ShallowDepth);
        var name = shallowName ?? (Utils.Arm64FunctionBoundaryProber.GetOrCreate(appContext).IsNoReturnTarget(address)
            ? ResolveName(appContext, address, 0, [])
            : null);

        if (name == null)
            return null;

        var type = appContext.LibCpp2IlContext.ReflectionCache.GetType(name);

        return type == null ? null : appContext.ResolveContextForType(type);
    }

    // Whether the provided method raises whatever exception it is handed
    // e.g. il2cpp_codegen_raise_exception, il2cpp_codegen_rethrow_exception, vm::Exception::Raise
    public static bool IsExceptionRaiser(ApplicationAnalysisContext appContext, ulong address)
    {
        if (address == 0)
            return false;

        if (appContext.ExceptionRaisersByAddress.TryGetValue(address, out var cached))
            return cached;

        var raise = appContext.GetOrCreateKeyFunctionAddresses().il2cpp_vm_exception_raise;

        if (raise == 0)
            return false;

        // grab the c++ exception raise method from the end of il2cpp::vm::Exception::Raise
        var nativeThrow = appContext.InstructionSet.InspectPotentialThrowHelper(appContext, raise).CallTargets.LastOrDefault();

        // and then check if we're calling it
        var result = nativeThrow != 0 && ReachesCall(appContext, address, nativeThrow, 0, []);

        appContext.ExceptionRaisersByAddress[address] = result;
        return result;
    }

    /// <summary>
    /// A thin wrapper that raises the exception object passed to it (il2cpp_codegen_raise_exception): its first
    /// call goes straight to vm::Exception::Raise, before any exception type is named.
    /// </summary>
    public static bool IsDirectRaiser(ApplicationAnalysisContext appContext, ulong address)
    {
        if (address == 0)
            return false;

        var raise = appContext.GetOrCreateKeyFunctionAddresses().il2cpp_vm_exception_raise;
        if (raise == 0)
            return false;

        if (address == raise)
            return true;

        var (dataReferences, callTargets) = appContext.InstructionSet.InspectPotentialThrowHelper(appContext, address);
        return callTargets.Count > 0 && callTargets[0] == raise && FindExceptionName(appContext, dataReferences) == null;
    }

    private static bool ReachesCall(ApplicationAnalysisContext appContext, ulong address, ulong wanted, int depth, HashSet<ulong> visited)
    {
        if (address == wanted)
            return true;

        if (depth >= MaxRaiserDepth || !visited.Add(address))
            return false;

        var (_, callTargets) = appContext.InstructionSet.InspectPotentialThrowHelper(appContext, address);

        return callTargets.Any(target => ReachesCall(appContext, target, wanted, depth + 1, visited));
    }

    // The cycle guard is the caller's own visited set: a process-wide "in progress" placeholder in the shared cache
    // would be read by another thread (analysing methods in parallel) as "not a throw helper" and silently change
    // that method's result. Only complete answers are published: a name is complete wherever it was found, but a
    // null reached by running out of depth or into the visited set is relative to this query's root, and caching it
    // would make a later, deeper query (from another root, on another thread) inherit an answer it never computed.
    private static string? ResolveName(ApplicationAnalysisContext appContext, ulong address, int depth, HashSet<ulong> visited)
        => ResolveName(appContext, address, depth, visited, out _, MaxDepth);

    private static string? ResolveName(ApplicationAnalysisContext appContext, ulong address, int depth, HashSet<ulong> visited, out bool complete, int maxDepth)
    {
        complete = true;
        if (appContext.ThrowHelperNamesByAddress.TryGetValue(address, out var cached))
            return cached;

        if (address == 0)
            return null;

        if (depth >= maxDepth || !visited.Add(address))
        {
            complete = false;
            return null;
        }

        var (dataReferences, callTargets) = appContext.InstructionSet.InspectPotentialThrowHelper(appContext, address);

        var name = FindExceptionName(appContext, dataReferences);

        if (name == null)
        {
            foreach (var target in callTargets)
            {
                name = ResolveName(appContext, target, depth + 1, visited, out var targetComplete, maxDepth);
                complete &= targetComplete;

                if (name != null)
                    break;
            }
        }

        // a null is only final when the full-depth walk finished without running into a limit
        if (name != null || (complete && maxDepth == MaxDepth))
            appContext.ThrowHelperNamesByAddress[address] = name;
        return name;
    }

    private static string? FindExceptionName(ApplicationAnalysisContext appContext, IReadOnlyList<ulong> dataReferences)
    {
        foreach (var address in dataReferences)
            if (ReadCStringAtVirtualAddress(appContext, address) is { } text && text.EndsWith("Exception", StringComparison.Ordinal))
                return text;

        return null;
    }

    //TODO didn't we have a helper for this somewhere? Can't find it. Maybe got deleted. Maybe it's just too late
    internal static string? ReadCStringAtVirtualAddress(ApplicationAnalysisContext appContext, ulong address, int maxLength = MaxStringLength)
    {
        long offset;

        try
        {
            offset = appContext.Binary.MapVirtualAddressToRaw(address, false);
        }
        catch
        {
            return null;
        }

        if (offset <= 0)
            return null;

        var content = appContext.Binary.GetRawBinaryContent();
        var end = offset;

        while (end < content.Length && end - offset < maxLength && content[(int)end] != 0)
        {
            var c = content[(int)end];

            if (c < 32 || c >= 127)
                return null;

            end++;
        }

        if (end == offset || end >= content.Length || content[(int)end] != 0)
            return null;

        var characters = new char[end - offset];

        for (var i = 0; i < characters.Length; i++)
            characters[i] = (char)content[(int)offset + i];

        return new string(characters);
    }
}
