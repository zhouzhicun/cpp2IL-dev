using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Il2CppApiFunctions;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Utils;

/// <summary>
/// One place that answers "what is at this address" from everything the inputs already say: the managed methods
/// the metadata names, the functions the ELF exports (.dynsym), the imports reached through PLT stubs
/// (.rela.plt), and the runtime key functions the analysis identified. A stripped libil2cpp has no .symtab, so
/// internal runtime functions that are none of these stay anonymous.
/// </summary>
public sealed class Arm64SymbolTable
{
    private const string CacheKey = "Arm64SymbolTable";

    private readonly ApplicationAnalysisContext _appContext;
    private readonly Dictionary<ulong, string> _exports;
    private readonly Dictionary<ulong, string> _keyFunctions;
    private readonly ConcurrentDictionary<ulong, string?> _resolved = new();

    public static Arm64SymbolTable GetOrCreate(ApplicationAnalysisContext appContext)
    {
        if (appContext.GetExtraData<Arm64SymbolTable>(CacheKey) is { } existing)
            return existing;

        lock (appContext)
        {
            if (appContext.GetExtraData<Arm64SymbolTable>(CacheKey) is { } raced)
                return raced;

            var table = new Arm64SymbolTable(appContext);
            appContext.PutExtraData(CacheKey, table);
            return table;
        }
    }

    private Arm64SymbolTable(ApplicationAnalysisContext appContext)
    {
        _appContext = appContext;

        _exports = new Dictionary<ulong, string>();
        foreach (var (name, address) in appContext.Binary.GetExportedFunctions())
            _exports.TryAdd(address, name);

        _keyFunctions = new Dictionary<ulong, string>();
        var keyFunctions = appContext.GetOrCreateKeyFunctionAddresses();
        foreach (var field in typeof(BaseKeyFunctionAddresses).GetFields(BindingFlags.Public | BindingFlags.Instance))
        {
            if (field.FieldType == typeof(ulong) && field.GetValue(keyFunctions) is ulong address and not 0)
                _keyFunctions.TryAdd(address, field.Name);
        }
    }

    /// <summary>Addresses the ELF exports as functions - extra function starts beyond what the metadata lists.</summary>
    public static IEnumerable<ulong> ExportedFunctionStarts(LibCpp2IL.Il2CppBinary binary) =>
        binary.GetExportedFunctions().Select(kv => kv.Value).Where(a => a != 0);

    public string? TryGetName(ulong address) => _resolved.GetOrAdd(address, Resolve);

    /// <summary>A name for messages: the symbol when there is one, the bare address otherwise.</summary>
    private static (ulong, ulong)? _managedRange;

    /// <summary>The address range managed method bodies occupy (their minimum and maximum start), which the runtime's own code lies outside of.</summary>
    public static (ulong Start, ulong End)? ManagedCodeRange(ApplicationAnalysisContext app)
    {
        if (_managedRange != null)
            return _managedRange;
        ulong min = ulong.MaxValue, max = 0;
        foreach (var address in app.MethodsByAddress.Keys)
        {
            if (address == 0) continue;
            if (address < min) min = address;
            if (address > max) max = address;
        }
        if (max == 0)
            return null;
        _managedRange = (min, max + 0x10000);
        return _managedRange;
    }

    public string Describe(ulong address) => TryGetName(address) is { } name ? $"{name} @{address:X}" : $"@{address:X}";

    public bool IsImport(ulong address) => Arm64ImportResolver.GetImportName(_appContext, address) != null;

    private string? Resolve(ulong address)
    {
        if (_appContext.MethodsByAddress.TryGetValue(address, out var methods) && methods.Count > 0)
            return methods[0].FullName;

        if (_keyFunctions.TryGetValue(address, out var keyFunction))
            return keyFunction;

        if (_exports.TryGetValue(address, out var export))
            return export;

        if (Arm64RuntimeHelperCatalog.GetOrCreate(_appContext).TryGetName(address) is { } helper)
            return helper;

        if (Arm64ImportResolver.GetImportName(_appContext, address) is { } import)
            return import + "@plt";

        return null;
    }
}
