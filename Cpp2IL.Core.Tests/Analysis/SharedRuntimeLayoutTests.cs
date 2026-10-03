using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.IO;
using System.Linq;
using System.Text.Json;
using Cpp2IL.Core;

namespace Cpp2IL.Core.Tests.Analysis;

public class SharedRuntimeLayoutTests
{
    private static string Library => Path.Combine(AppContext.BaseDirectory, "RuntimeLayoutLibrary");
    private static RuntimeLayoutLibrary.LibraryIndex Index => JsonSerializer.Deserialize(
        File.ReadAllText(Path.Combine(Library, "runtime-layout-index.json")), RuntimeLayoutJsonContext.Default.LibraryIndex)!;

    public static IEnumerable<object[]> KnownVersions => Index.versions.Select(p => new object[] { p.Key, (float)p.Value.metadata_majors[0] });

    private static RuntimeLayoutContract Contract(string version, float metadata)
    {
        var profile = RuntimeLayoutLibrary.Read(Library, version, metadata)!;
        return new RuntimeLayoutContract(profile.offsets, profile.compiler_record_layouts, nativeAbis: profile.native_abis);
    }

    [TestCaseSource(nameof(KnownVersions))]
    public void EverySdkProfileResolvesAndRoundTrips(string version, float metadata)
    {
        var profile = RuntimeLayoutLibrary.Read(Library, version, metadata)!;
        Assert.That(profile, Is.Not.Null);
        Assert.That(profile.schema_version, Is.EqualTo(2));
        var copy = JsonSerializer.Deserialize(JsonSerializer.Serialize(profile, RuntimeLayoutJsonContext.Default.Layout), RuntimeLayoutJsonContext.Default.Layout)!;
        Assert.DoesNotThrow(() => RuntimeLayoutStartup.Validate(copy, version, "", metadata));
        var contract = Contract(version, metadata);
        Assert.That(contract.InitializedAndNoError, Is.Not.Null);
        Assert.That(contract.ConstructorNeedsNoWork, Is.Not.Null);
        Assert.That(contract.IsMethodEntryOffset(0), Is.True);
        Assert.That(contract.InitializedAndNoError.Evaluate((_, _) => null), Is.Null);
        Assert.That(contract.ConstructorNeedsNoWork.Evaluate((_, _) => null), Is.Null);
    }

    [Test]
    public void LegacyMethodInfoUsesRealOwnerAndEntryWithoutInventedFields()
    {
        var old = Contract("2017.4.40f1", 24);
        Assert.That(old.Offsets.ContainsKey("MethodInfo.klass"), Is.False);
        Assert.That(old.MethodDeclaringTypeOffset, Is.EqualTo(0x18));
        Assert.That(old.Offsets.ContainsKey("MethodInfo.virtualMethodPointer"), Is.False);
        Assert.That(old.VirtualMethodEntryOffset, Is.Zero);
        Assert.That(old.IsMethodEntryOffset(8), Is.False, "offset 8 is an invoker, not the method's managed entry");
        var modern = Contract("2022.3.62f3", 31.1f);
        Assert.That(modern.VirtualMethodEntryOffset, Is.EqualTo(8));
        Assert.That(modern.IsMethodEntryOffset(8), Is.True);
    }

    [Test]
    public void EqualInvokerOffsetsDoNotImplyEqualNativeSignatures()
    {
        var old = Contract("2020.3.49f1", 27);
        var modern = Contract("2021.1.29f1", 27);
        Assert.That(old.Offsets["MethodInfo.invoker_method"], Is.EqualTo(modern.Offsets["MethodInfo.invoker_method"]));
        Assert.That(old.InvokerAbi, Is.EqualTo(RuntimeLayoutContract.MethodInvokerAbi.BoxedReturn));
        Assert.That(modern.InvokerAbi, Is.EqualTo(RuntimeLayoutContract.MethodInvokerAbi.OutputBuffer));
        Assert.That(new RuntimeLayoutContract(old.Offsets).InvokerAbi, Is.EqualTo(RuntimeLayoutContract.MethodInvokerAbi.Unknown));
    }

    [TestCase("unknown")]
    [TestCase("missing-offset")]
    [TestCase("extra-capability")]
    [TestCase("invoker-width")]
    [TestCase("size-width")]
    public void InvalidInvokerCapabilityFailsValidation(string change)
    {
        var profile = RuntimeLayoutLibrary.Read(Library, "2022.3.62f3", 31.1f)!;
        if (change == "unknown") profile.native_abis!["InvokerMethod.signature"] = 3;
        if (change == "missing-offset") profile.offsets.Remove("MethodInfo.invoker_method");
        if (change == "extra-capability") profile.native_abis!["Unverified.signature"] = 2;
        if (change == "invoker-width") profile.field_widths!["MethodInfo.invoker_method"] = 4;
        if (change == "size-width") profile.field_widths!["Il2CppClass.stack_slot_size"] = 1;
        Assert.Catch<Exception>(() => RuntimeLayoutStartup.Validate(profile, "2022.3.62f3", "", 31.1f));
    }

    [TestCase(false, false, false)]
    [TestCase(false, true, false)]
    [TestCase(true, false, true)]
    [TestCase(true, true, false)]
    public void SplitInitializationRequiresSuccessAndAbsenceOfError(bool initialized, bool error, bool expected)
    {
        var contract = Contract("2018.2.21f1", 24);
        Assert.That(contract.Offsets.ContainsKey("Il2CppClass.flags1"), Is.False);
        // Independent values from this SDK's compiler layout: 0x129 bit 1 and 0x12A bit 4.
        ulong? Read(int offset, int width) => width != 1 ? null : offset switch
        {
            0x129 => initialized ? 2UL : 0UL,
            0x12A => error ? 16UL : 0UL,
            _ => null
        };
        Assert.That(contract.InitializedAndNoError.Evaluate(Read), Is.EqualTo(expected));
    }

    [TestCase(false, false, true)]
    [TestCase(false, true, true)]
    [TestCase(true, false, false)]
    [TestCase(true, true, true)]
    public void LegacyConstructorPredicateCombinesTwoRealFields(bool hasConstructor, bool finished, bool expected)
    {
        var contract = Contract("2017.4.40f1", 24);
        Assert.That(contract.Offsets.ContainsKey("Il2CppClass.cctor_finished_or_no_cctor"), Is.False);
        ulong? Read(int offset, int width) => (offset, width) switch
        {
            (0x10A, 1) => hasConstructor ? 1UL : 0UL,
            (0xBC, 4) => finished ? 1UL : 0UL,
            _ => null
        };
        Assert.That(contract.ConstructorNeedsNoWork.Evaluate(Read), Is.EqualTo(expected));
    }

    [Test]
    public void UnknownPartsAreNotInventedButShortCircuitingStillWorks()
    {
        var contract = Contract("2017.4.40f1", 24);
        Assert.That(contract.ConstructorNeedsNoWork.Evaluate((offset, _) => offset == 0x10A ? 0UL : null), Is.True);
        Assert.That(contract.ConstructorNeedsNoWork.Evaluate((offset, _) => offset == 0x10A ? 1UL : null), Is.Null);
    }

    [Test]
    public void UnsupportedVersionAndMetadataCannotSelectAdjacentProfile()
    {
        Assert.Throws<InvalidDataException>(() => RuntimeLayoutLibrary.Read(Library, "6000.6.3f1", 39));
        Assert.That(RuntimeLayoutLibrary.Read(Library, "2022.3.62f4", 31.1f), Is.Null);
        Assert.Throws<InvalidDataException>(() => RuntimeLayoutLibrary.Read(Library, "2022.3.62f3", 29));
    }

    [Test]
    public void NormalLookupPrefersSharedSdkAndRetainsKnownLegacyProfiles()
    {
        Assert.That(RuntimeLayoutStartup.ReadLibraryTemplate(Library, "2022.3.62f3", 31.1f)!.schema_version, Is.EqualTo(2));
        var legacy = RuntimeLayoutStartup.ReadLibraryTemplate(Library, "2021.3.56f2", 31)!;
        Assert.That(legacy.schema_version, Is.EqualTo(1));
        Assert.DoesNotThrow(() => RuntimeLayoutStartup.Validate(legacy, "2021.3.56f2", "", 31));
        Assert.Throws<InvalidDataException>(() => RuntimeLayoutStartup.ReadLibraryTemplate(Library, "6000.6.3f1", 39));
    }

    [Test]
    public void VerifiedF2SdkSelectsCompleteLayoutInsteadOfLegacySubset()
    {
        var profile = RuntimeLayoutStartup.ReadLibraryTemplate(Library, "2022.3.62f2", 31.1f)!;
        Assert.That(profile.schema_version, Is.EqualTo(2));
        Assert.That(profile.offsets["Il2CppClass.stack_slot_size"], Is.EqualTo(0xFC));
        Assert.That(profile.field_widths!["Il2CppClass.stack_slot_size"], Is.EqualTo(4));
        Assert.That(profile.offsets["Il2CppClass.element_size"], Is.EqualTo(0x104));
        Assert.That(profile.offsets["Il2CppClass.fields"], Is.EqualTo(0x80));
        var contract = new RuntimeLayoutContract(profile.offsets, profile.compiler_record_layouts, nativeAbis: profile.native_abis);
        Assert.That(contract.InvokerAbi, Is.EqualTo(RuntimeLayoutContract.MethodInvokerAbi.OutputBuffer));
        // Preserve every previously validated offset while enabling the SDK's additional capabilities.
        var legacy = JsonSerializer.Deserialize(File.ReadAllText(Path.Combine(Library,
            "2022.3.62f2-android-arm64-m31.1.json")), RuntimeLayoutJsonContext.Default.Layout)!;
        foreach (var (field, offset) in legacy.offsets)
            Assert.That(profile.offsets[field], Is.EqualTo(offset), field);
        Assert.That(RuntimeLayoutLibrary.Read(Library, "2022.3.62f4", 31.1f), Is.Null);
    }

    [Test]
    public void ResolvedDocumentsAreIsolatedAndDoNotModifySharedTemplates()
    {
        var first = RuntimeLayoutLibrary.Read(Library, "2022.3.62f3", 31.1f)!;
        first.offsets["Il2CppClass.parent"] = 0;
        var second = RuntimeLayoutLibrary.Read(Library, "2022.3.62f3", 31.1f)!;
        Assert.That(second.offsets["Il2CppClass.parent"], Is.EqualTo(0x58));
        Assert.That(second.binary_sha256, Is.Empty);
    }

    [TestCaseSource(nameof(KnownVersions))]
    public void AdaptiveCompilerProbeReproducesIndependentSdkCatalog(string version, float metadata)
    {
        var root = Environment.GetEnvironmentVariable("CPP2IL_LAYOUT_SDK_CATALOG");
        var compiler = Environment.GetEnvironmentVariable("CPP2IL_LAYOUT_TEST_CLANG");
        if (root == null || compiler == null) Assert.Ignore("SDK integration requires the downloaded catalog and Android NDK clang.");
        var temporary = Path.Combine(Path.GetTempPath(), "cpp2il-probe-test-" + Guid.NewGuid().ToString("N"));
        Directory.CreateDirectory(temporary);
        try
        {
            var cpp = Path.Combine(temporary, "probe.cpp"); var llvm = Path.Combine(temporary, "probe.ll");
            File.WriteAllText(cpp, RuntimeLayoutStartup.BuildAdaptiveProbe());
            var start = new ProcessStartInfo(compiler!) { RedirectStandardOutput = true, RedirectStandardError = true, UseShellExecute = false };
            foreach (var arg in new[] { "--target=aarch64-linux-android23", "-std=c++17", "-DIL2CPP_DEBUG=0", "-I" + Path.Combine(root!, version, "libil2cpp"),
                "-Wno-invalid offsetof", "-Xclang", "-fdump-record-layouts", "-S", "-emit-llvm", cpp, "-o", llvm }) start.ArgumentList.Add(arg.Replace("invalid offsetof", "invalid-offset" + "of"));
            using var process = Process.Start(start)!;
            var stdout = process.StandardOutput.ReadToEndAsync(); var stderr = process.StandardError.ReadToEndAsync();
            if (!process.WaitForExit(30000)) { process.Kill(true); Assert.Fail("SDK compiler timed out."); }
            var records = stdout.GetAwaiter().GetResult(); var errors = stderr.GetAwaiter().GetResult();
            Assert.That(process.ExitCode, Is.Zero, errors);
            var decoded = RuntimeLayoutStartup.DecodeCompilerLayout(File.ReadAllText(llvm), records);
            decoded.unity_version = version; decoded.metadata_version = metadata;
            Assert.DoesNotThrow(() => RuntimeLayoutStartup.Validate(decoded, version, "", metadata));
            var expected = RuntimeLayoutLibrary.Read(Library, version, metadata)!;
            foreach (var (key, offset) in decoded.offsets)
                Assert.That(offset, Is.EqualTo(expected.offsets[key]), key);
            foreach (var (key, width) in decoded.field_widths!)
                Assert.That(width, Is.EqualTo(expected.field_widths![key]), key);
            Assert.That(decoded.native_abis, Is.EqualTo(expected.native_abis));
        }
        finally { Directory.Delete(temporary, true); }
    }

    [TestCase("mask")]
    [TestCase("width")]
    [TestCase("owner")]
    [TestCase("constructor")]
    public void IncompleteSemanticRepresentationsFailBeforeRecovery(string change)
    {
        var document = RuntimeLayoutLibrary.Read(Library, "2018.2.21f1", 24)!;
        switch (change)
        {
            case "mask": document.initialized_and_no_error_mask = 1; break;
            case "width": document.field_widths!["Il2CppClass.cctor_finished"] = 8; break;
            case "owner": document.offsets.Remove("MethodInfo.klass"); break;
            case "constructor": document.offsets.Remove("Il2CppClass.cctor_finished"); break;
        }
        Assert.Catch<Exception>(() => RuntimeLayoutStartup.Validate(document, "2018.2.21f1", "", 24));
    }

    [Test]
    public void ExistingExplicitSchemaOneRetainsItsDeclaredMaskWithoutOptionalCompilerDump()
    {
        var oldFormat = new RuntimeLayoutContract(new Dictionary<string, int>
        { ["Il2CppClass.flags1"] = 0x135 }, legacyCombinedInitializationFlag: true);
        Assert.That(oldFormat.InitializedAndNoError.Evaluate((offset, width) => offset == 0x135 && width == 1 ? 1UL : null), Is.True);
        var newFormat = new RuntimeLayoutContract(new Dictionary<string, int> { ["Il2CppClass.flags1"] = 0x135 });
        Assert.Throws<InvalidOperationException>(() => _ = newFormat.InitializedAndNoError);
    }
}
