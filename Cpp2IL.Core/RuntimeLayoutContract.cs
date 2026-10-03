using System;
using System.Collections.Generic;
using System.Collections.ObjectModel;
using System.Text.RegularExpressions;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core;

/// <summary>Validated runtime offsets for one input. Never share a mutable layout across applications.</summary>
public sealed class RuntimeLayoutContract
{
    public const string ContextKey = "ValidatedRuntimeLayout";
    public IReadOnlyDictionary<string, int> Offsets { get; }
    public sealed record BitField(int Offset, int FirstBit, int LastBit);
    private readonly Dictionary<string, BitField> _bitFields = new();
    private readonly bool _legacyCombinedInitializationFlag;
    public enum MethodInvokerAbi { Unknown = 0, BoxedReturn = 1, OutputBuffer = 2 }
    public MethodInvokerAbi InvokerAbi { get; }
    public RuntimeLayoutContract(IReadOnlyDictionary<string, int> offsets, string compilerRecords = "", bool legacyCombinedInitializationFlag = false,
        IReadOnlyDictionary<string, int>? nativeAbis = null)
    {
        Offsets = new ReadOnlyDictionary<string, int>(new Dictionary<string, int>(offsets));
        _legacyCombinedInitializationFlag = legacyCombinedInitializationFlag;
        if (nativeAbis?.TryGetValue("InvokerMethod.signature", out var invoker) == true && invoker is 1 or 2)
            InvokerAbi = (MethodInvokerAbi)invoker;
        ReadBitFields(compilerRecords);
    }
    public static void Attach(ApplicationAnalysisContext app, IReadOnlyDictionary<string, int> offsets, string compilerRecords = "", bool legacyCombinedInitializationFlag = true,
        IReadOnlyDictionary<string, int>? nativeAbis = null)
    {
        var contract = new RuntimeLayoutContract(offsets, compilerRecords, legacyCombinedInitializationFlag, nativeAbis);
        app.PutExtraData(ContextKey, contract);
    }
    public BitField? FindBitField(string key) => _bitFields.TryGetValue(key, out var value) ? value : null;
    public bool TryGetOffset(string key, out int offset)
    {
        if (Offsets.TryGetValue(key, out offset)) return true;
        // A verified semantic rename. Composite conditions and virtual entry strategies are
        // deliberately NOT aliases in this physical offsets dictionary.
        return key == "MethodInfo.klass" && Offsets.TryGetValue("MethodInfo.declaring_type", out offset);
    }
    public int MethodDeclaringTypeOffset => TryGetOffset("MethodInfo.klass", out var offset) ? offset
        : throw new InvalidOperationException("Missing method declaring-type field.");
    public int VirtualMethodEntryOffset => Offsets.TryGetValue("MethodInfo.virtualMethodPointer", out var offset) ? offset
        : Offsets.TryGetValue("MethodInfo.methodPointer", out offset) ? offset
        : throw new InvalidOperationException("Missing method entry field.");
    public bool IsMethodEntryOffset(long offset) =>
        Offsets.TryGetValue("MethodInfo.methodPointer", out var direct) && (offset == direct || offset == VirtualMethodEntryOffset);

    public RuntimeLayoutCondition InitializedAndNoError
    {
        get
        {
            if (BitTest("Il2CppClass.initialized_and_no_error") is { } combined) return combined;
            // Schema 1 explicitly requires this byte and mask 1, even when its optional
            // compiler dump was omitted. Schema 2 never takes this compatibility path.
            if (_legacyCombinedInitializationFlag && Offsets.TryGetValue("Il2CppClass.flags1", out var legacy))
                return new RuntimeLayoutCondition.NonZero(legacy, 1, 1);
            var initialized = BitTest("Il2CppClass.initialized")
                ?? throw new InvalidOperationException("Missing class initialization state.");
            if (BitTest("Il2CppClass.has_initialization_error") is { } error)
                return new RuntimeLayoutCondition.And(initialized, new RuntimeLayoutCondition.Not(error));
            if (Offsets.TryGetValue("Il2CppClass.initializationExceptionGCHandle", out _))
                throw new InvalidOperationException("Unverified split class initialization representation.");
            return initialized;
        }
    }

    // This is the version's 'no constructor work needed' predicate, not proof that an
    // earlier constructor succeeded. Exception/synchronization paths must remain intact.
    public RuntimeLayoutCondition ConstructorNeedsNoWork
    {
        get
        {
            if (Offsets.TryGetValue("Il2CppClass.cctor_finished_or_no_cctor", out var combined))
                return new RuntimeLayoutCondition.NonZero(combined, 4, uint.MaxValue);
            if (!Offsets.TryGetValue("Il2CppClass.cctor_finished", out var finished)
                || BitTest("Il2CppClass.has_cctor") is not { } hasConstructor)
                throw new InvalidOperationException("Missing constructor initialization representation.");
            return new RuntimeLayoutCondition.Or(new RuntimeLayoutCondition.Not(hasConstructor),
                new RuntimeLayoutCondition.NonZero(finished, 4, uint.MaxValue));
        }
    }

    private RuntimeLayoutCondition.NonZero? BitTest(string key) => FindBitField(key) is { } bit
        ? new RuntimeLayoutCondition.NonZero(bit.Offset, 1, ((1UL << (bit.LastBit - bit.FirstBit + 1)) - 1) << bit.FirstBit) : null;
    internal void ReadBitFields(string records)
    {
        // Optional evidence from the same target-ABI compiler dump as the validated profile.
        // No offset or bit-position guess when an explicit profile omits this evidence.
        foreach (var owner in new[] { "MethodInfo", "Il2CppClass", "Il2CppType" })
        {
        var block = Regex.Match(records, @"(?ms)^\s*0 \| struct " + owner + @"\r?\n(?<fields>.*?)(?=^\s*\| \[sizeof=)");
        if (!block.Success || !Offsets.TryGetValue(owner + ".size", out var size)) continue;
        foreach (Match match in Regex.Matches(block.Groups["fields"].Value,
            @"(?m)^\s*(\d+):(\d+)-(\d+) \|   (?:uint8_t|unsigned int) (\w+)\r?$"))
        {
            var offset = int.Parse(match.Groups[1].Value);
            var low = int.Parse(match.Groups[2].Value); var high = int.Parse(match.Groups[3].Value);
            if (offset < size && low <= high && high < 8)
                _bitFields[owner + "." + match.Groups[4].Value] = new(offset, low, high);
        }
        }
    }
    public static RuntimeLayoutContract? Get(ApplicationAnalysisContext? app) => app?.GetExtraData<RuntimeLayoutContract>(ContextKey);
    public static long Offset(ApplicationAnalysisContext? app, string key, long legacy)
    {
        var contract = Get(app);
        if (contract == null) return legacy; // direct analysis unit fixtures/legacy API; CLI preflight always installs a complete contract
        return contract.TryGetOffset(key, out var value) ? value
            : throw new InvalidOperationException("Validated runtime layout is incomplete: " + key);
    }
}
