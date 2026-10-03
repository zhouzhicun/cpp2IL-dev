using System;
using System.IO;
using Cpp2IL.Core;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Exceptions;
#if NET10_0_OR_GREATER
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;
using System.Linq;
using System.Security.Cryptography;
using System.Text.Json;
using System.Text.Json.Serialization;
using System.Text.RegularExpressions;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Logging;
#endif

namespace Cpp2IL;

internal static class RuntimeLayoutStartup
{
    internal static void Prepare(ApplicationAnalysisContext app, string? supplied, string output)
    {
#if NET10_0_OR_GREATER
        try
        {
            if (app.InstructionSet is not NewArmV8InstructionSet || app.Binary is not LibCpp2IL.Elf.ElfFile || app.Binary.PointerSizeBytes != 8 || !app.Binary.IsLittleEndian)
                throw new InvalidDataException("Runtime layout validation currently supports Android ARM64 only.");
            var hash = Convert.ToHexString(SHA256.HashData(app.Binary.GetRawBinaryContent())).ToLowerInvariant();
            Layout document;
            if (supplied != null)
            {
                // Explicit configuration is authoritative: do not inspect SDKs, invoke clang or run detection.
                document = JsonSerializer.Deserialize(File.ReadAllText(supplied), RuntimeLayoutJsonContext.Default.Layout) ?? throw new InvalidDataException("Empty layout JSON.");
                Logger.InfoNewline("Using explicit runtime layout; automatic computation skipped: " + supplied, "RuntimeLayout");
            }
            else document = FromLibrary(app, hash) ?? Compute(app, hash);
            Validate(document, app.UnityVersion.ToString(), hash, app.MetadataVersion);
            Directory.CreateDirectory(output);
            File.WriteAllText(Path.Combine(output, "runtime-layout.json"), JsonSerializer.Serialize(document, RuntimeLayoutJsonContext.Default.Layout));
            RuntimeLayoutContract.Attach(app, document.offsets, document.compiler_record_layouts, document.schema_version == 1, document.native_abis);
            Logger.InfoNewline($"Validated {document.offsets.Count} runtime layout entries before method analysis.", "RuntimeLayout");
        }
        catch (Exception e) when (e is not SoftException)
        {
            throw new SoftException("Runtime layout preflight failed; recovery has not started. " + e.Message
                + " Supply a complete, verified configuration with --runtime-layout <file.json>. No default offsets were used.");
        }
#else
        throw new SoftException("Runtime layout preflight requires the net10.0 build of Cpp2IL.");
#endif
    }
#if NET10_0_OR_GREATER
    private const string Probe = """
#include "il2cpp-config.h"
#include "il2cpp-class-internals.h"
#include "il2cpp-object-internals.h"
#include <stddef.h>
#define P(type, field) extern "C" const unsigned layout_##type##__##field = offsetof(type, field)
#define S(type) extern "C" const unsigned layout_##type##__size = sizeof(type)
P(Il2CppClass, element_class);P(Il2CppClass, castClass);P(Il2CppClass, parent);
P(Il2CppClass, interfaceOffsets);P(Il2CppClass, static_fields);P(Il2CppClass, rgctx_data);P(Il2CppClass, typeHierarchy);
P(Il2CppClass, typeHierarchyDepth);P(Il2CppClass, interface_offsets_count);P(Il2CppClass, vtable);
P(Il2CppClass, cctor_finished_or_no_cctor);P(Il2CppClass, thread_static_fields_offset);
P(MethodInfo, methodPointer);P(MethodInfo, virtualMethodPointer);P(MethodInfo, klass);P(MethodInfo, rgctx_data);P(MethodInfo, slot);
P(VirtualInvokeData, methodPtr);P(VirtualInvokeData, method);
P(Il2CppRuntimeInterfaceOffsetPair, interfaceType);P(Il2CppRuntimeInterfaceOffsetPair, offset);
P(Il2CppArray, bounds);P(Il2CppArray, max_length);P(Il2CppArraySize, vector);
P(Il2CppString, length);P(Il2CppString, chars);
S(Il2CppClass);S(MethodInfo);S(VirtualInvokeData);S(Il2CppRuntimeInterfaceOffsetPair);S(Il2CppObject);S(Il2CppArray);S(Il2CppString);
""";
    private static readonly string[] Required = Regex.Matches(Probe, @"P\((\w+), (\w+)\)")
        .Where(m => m.Groups[1].Value != "type").Select(m => m.Groups[1].Value + "." + m.Groups[2].Value)
        .Concat(Regex.Matches(Probe, @"S\((\w+)\)").Where(m => m.Groups[1].Value != "type").Select(m => m.Groups[1].Value + ".size"))
        .Concat(["Il2CppClass.flags1", "Il2CppClass.flags2"]).ToArray();
    internal static string ProfileFileName(string version, float metadataVersion) => version + "-android-arm64-m" + metadataVersion.ToString(CultureInfo.InvariantCulture) + ".json";

    internal static string BuildAdaptiveProbe()
    {
        var source = new System.Text.StringBuilder("""
#include "il2cpp-config.h"
#include "il2cpp-class-internals.h"
#include "il2cpp-object-internals.h"
#include <stddef.h>
#include <type_traits>
static_assert(sizeof(void*) == 8, "Expected ARM64 pointers");
static_assert(__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__, "Expected little endian");
#if !defined(__aarch64__) || !defined(__ANDROID__)
#error Expected Android ARM64 target
#endif
template<class T> struct invoker_abi { static constexpr int signature=0; };
template<> struct invoker_abi<void* (*)(Il2CppMethodPointer, const MethodInfo*, void*, void**)> { static constexpr int signature=1; };
template<> struct invoker_abi<void (*)(Il2CppMethodPointer, const MethodInfo*, void*, void**, void*)> { static constexpr int signature=2; };
extern "C" const int abi_InvokerMethod__signature = invoker_abi<InvokerMethod>::signature;

""");
        var fields = Required.Where(k => !k.EndsWith(".size") && k is not ("Il2CppClass.flags1" or "Il2CppClass.flags2"))
            .Concat(["MethodInfo.declaring_type", "MethodInfo.invoker_method", "Il2CppClass.stack_slot_size", "Il2CppClass.cctor_finished", "Il2CppClass.initializationExceptionGCHandle"]);
        foreach (var key in fields)
        {
            var parts = key.Split('.'); var type = parts[0]; var field = parts[1]; var id = type + "__" + field;
            // SFINAE reports genuine absence; no modern field is placed at a guessed legacy offset.
            source.AppendLine($"template<class T, class=void> struct probe_{id} {{ static constexpr int offset=-1, width=-1; }};");
            source.AppendLine($"template<class T> struct probe_{id}<T, std::void_t<decltype(T::{field})>> {{ static constexpr int offset=offsetof(T, {field}), width=sizeof(((T*)0)->{field}); }};");
            source.AppendLine($"extern \"C\" const int layout_{id} = probe_{id}<{type}>::offset;");
            source.AppendLine($"extern \"C\" const int width_{id} = probe_{id}<{type}>::width;");
        }
        foreach (var key in Required.Where(k => k.EndsWith(".size")).Append("Il2CppArraySize.size"))
        {
            var type = key.Split('.')[0];
            source.AppendLine($"extern \"C\" const int layout_{type}__size = sizeof({type});");
        }
        return source.ToString();
    }

    internal static Layout DecodeCompilerLayout(string llvm, string records)
    {
        Dictionary<string, int> Values(string prefix) => Regex.Matches(llvm, @"@" + prefix + @"_(\w+)__(\w+) = [^\r\n]*constant i32 (-?\d+)")
            .Where(m => int.Parse(m.Groups[3].Value) >= 0)
            .ToDictionary(m => m.Groups[1].Value + "." + m.Groups[2].Value, m => int.Parse(m.Groups[3].Value));
        var offsets = Values("layout"); var widths = Values("width");
        var contract = new RuntimeLayoutContract(offsets, records);
        var mask = 0;
        if (contract.FindBitField("Il2CppClass.initialized_and_no_error") is { } combined)
        {
            offsets["Il2CppClass.flags1"] = combined.Offset; widths["Il2CppClass.flags1"] = 1;
            mask = ((1 << (combined.LastBit - combined.FirstBit + 1)) - 1) << combined.FirstBit;
        }
        var size = contract.FindBitField("Il2CppClass.size_inited") ?? throw new InvalidDataException("Missing class size-initialization bitfield.");
        offsets["Il2CppClass.flags2"] = size.Offset; widths["Il2CppClass.flags2"] = 1;
        return new Layout { schema_version = 2, offsets = offsets, field_widths = widths, native_abis = Values("abi"),
            initialized_and_no_error_mask = mask, compiler_record_layouts = records };
    }

    internal static Layout? ReadLibraryTemplate(string library, string version, float metadataVersion)
    {
        var shared = RuntimeLayoutLibrary.Read(library, version, metadataVersion);
        if (shared != null) return shared;
        var file = Path.Combine(library, ProfileFileName(version, metadataVersion));
        if (!File.Exists(file)) return null;
        return JsonSerializer.Deserialize(File.ReadAllText(file), RuntimeLayoutJsonContext.Default.Layout)
            ?? throw new InvalidDataException("Empty local runtime layout profile: " + file);
    }

    private static Layout? FromLibrary(ApplicationAnalysisContext app, string hash)
    {
        var library = Environment.GetEnvironmentVariable("CPP2IL_RUNTIME_LAYOUT_LIBRARY") ?? Path.Combine(AppContext.BaseDirectory, "runtime-layouts");
        var file = Path.Combine(library, ProfileFileName(app.UnityVersion.ToString(), app.MetadataVersion));
        var document = ReadLibraryTemplate(library, app.UnityVersion.ToString(), app.MetadataVersion);
        if (document == null) return null;
        // A version profile is reusable. Only the resolved output configuration is bound to an individual binary.
        Validate(document, app.UnityVersion.ToString(), "", app.MetadataVersion);
        var evidence = RuntimeClassLayout.For(app);
        if (evidence.Contradicts(document.offsets["Il2CppClass.typeHierarchy"], document.offsets["Il2CppClass.typeHierarchyDepth"]))
            throw new InvalidDataException("Native hierarchy checks contradict the local runtime layout profile: " + file);
        document.binary_sha256 = hash;
        document.native_cross_checks = evidence.EvidenceCount;
        document.source = document.schema_version == 2 ? document.source
            : "local standard-Unity runtime layout profile: " + Path.GetFileName(file);
        Logger.InfoNewline($"Selected {document.source}; SDK compilation skipped; matching native cross-checks={evidence.EvidenceCount}.", "RuntimeLayout");
        return document;
    }

    private static Layout Compute(ApplicationAnalysisContext app, string hash)
    {
        var version = app.UnityVersion.ToString();
        var editor = Environment.GetEnvironmentVariable("CPP2IL_UNITY_EDITOR_ROOT")
            ?? "/Applications/Unity/Hub/Editor/" + version + "/Unity.app/Contents";
        var headers = Path.Combine(editor, "il2cpp/libil2cpp");
        var clang = Path.Combine(editor, "PlaybackEngines/AndroidPlayer/NDK/toolchains/llvm/prebuilt/darwin-x86_64/bin/clang++");
        if (!File.Exists(Path.Combine(headers, "il2cpp-class-internals.h")) || !File.Exists(clang))
            throw new FileNotFoundException("Cannot calculate the full ABI layout: matching Unity " + version + " runtime headers and Android ARM64 clang are unavailable.");
        // The caller may supply an alternate installation root, but it still must identify the exact Unity version.
        if (!editor.Contains(version, StringComparison.Ordinal)) throw new InvalidDataException("SDK path does not identify the exact Unity version " + version);
        var temporary = Path.Combine(Path.GetTempPath(), "cpp2il-layout-" + Guid.NewGuid().ToString("N"));
        Directory.CreateDirectory(temporary);
        try
        {
            var source = Path.Combine(temporary, "layout.cpp"); var llvm = Path.Combine(temporary, "layout.ll");
            File.WriteAllText(source, BuildAdaptiveProbe());
            var start = new ProcessStartInfo(clang) { UseShellExecute = false, RedirectStandardOutput = true, RedirectStandardError = true };
            foreach (var argument in new[] { "--target=aarch64-linux-android23", "-std=c++17", "-DIL2CPP_DEBUG=0", "-I" + headers, "-Wno-invalid-offsetof",
                "-Xclang", "-fdump-record-layouts", "-S", "-emit-llvm", source, "-o", llvm }) start.ArgumentList.Add(argument);
            using var compiler = Process.Start(start) ?? throw new IOException("Cannot start layout compiler.");
            var stdout = compiler.StandardOutput.ReadToEndAsync(); var stderr = compiler.StandardError.ReadToEndAsync();
            if (!compiler.WaitForExit(30000)) { compiler.Kill(true); throw new TimeoutException("Runtime layout compiler timed out."); }
            var records = stdout.GetAwaiter().GetResult(); var errors = stderr.GetAwaiter().GetResult();
            if (compiler.ExitCode != 0) throw new InvalidDataException("Runtime headers could not be compiled for the target ABI: " + errors);
            var document = DecodeCompilerLayout(File.ReadAllText(llvm), records);
            var offsets = document.offsets;
            var evidence = RuntimeClassLayout.For(app);
            if (evidence.EvidenceCount < 2 || evidence.DetectedDepth != offsets["Il2CppClass.typeHierarchyDepth"]
                || evidence.DetectedTable != offsets["Il2CppClass.typeHierarchy"])
                throw new InvalidDataException("Compiled runtime layout lacks consistent native hierarchy-check evidence, or disagrees with it.");
            Logger.InfoNewline($"Computed runtime layout from Unity {version} headers and Android ARM64 ABI; native cross-checks={evidence.EvidenceCount}.", "RuntimeLayout");
            document.unity_version = version; document.binary_sha256 = hash; document.metadata_version = app.MetadataVersion;
            document.source = "matching Unity runtime headers compiled for Android ARM64 Release; native hierarchy checks agree";
            document.header_sha256 = Convert.ToHexString(SHA256.HashData(File.ReadAllBytes(Path.Combine(headers, "il2cpp-class-internals.h")))).ToLowerInvariant();
            document.native_cross_checks = evidence.EvidenceCount;
            return document;
        }
        finally { Directory.Delete(temporary, true); }
    }
    internal static void Validate(Layout doc, string version, string hash, float metadataVersion)
    {
        if (doc.schema_version is not (1 or 2) || doc.architecture != "arm64" || doc.pointer_size != 8 || doc.byte_order != "little"
            || doc.schema_version == 1 && doc.initialized_and_no_error_mask != 1
            || doc.platform != "android" || doc.abi_profile != "unity-default/android-aarch64" || doc.metadata_version != metadataVersion
            || doc.unity_version != version || doc.binary_sha256 != hash)
            throw new InvalidDataException("Layout identity/schema does not match the binary, Unity version or target ABI.");
        if (doc.offsets == null) throw new InvalidDataException("Missing runtime offsets table.");
        if (doc.native_abis != null && (doc.native_abis.Count != 1
            || !doc.native_abis.TryGetValue("InvokerMethod.signature", out var invoker) || invoker is not (1 or 2)
            || !doc.offsets.ContainsKey("MethodInfo.invoker_method")))
            throw new InvalidDataException("Unsupported or incomplete native invoker ABI.");
        var contract = new RuntimeLayoutContract(doc.offsets, doc.compiler_record_layouts);
        var semanticKeys = new[] { "MethodInfo.klass", "MethodInfo.virtualMethodPointer", "Il2CppClass.cctor_finished_or_no_cctor", "Il2CppClass.flags1" };
        var required = doc.schema_version == 2 ? Required.Except(semanticKeys).ToArray() : Required;
        var missing = required.Where(k => !doc.offsets.ContainsKey(k)).ToArray();
        if (missing.Length > 0) throw new InvalidDataException("Unconfirmed required layout fields: " + string.Join(", ", missing));
        if (doc.offsets.Any(p => p.Value is < 0 or > 65536)) throw new InvalidDataException("Runtime layout contains an invalid offset.");
        foreach (var (key, value) in new[] { ("Il2CppObject.size",16), ("Il2CppArray.bounds",16), ("Il2CppArray.max_length",24),
            ("Il2CppArraySize.vector",32), ("VirtualInvokeData.size",16), ("VirtualInvokeData.methodPtr",0), ("VirtualInvokeData.method",8),
            ("Il2CppRuntimeInterfaceOffsetPair.size",16), ("Il2CppRuntimeInterfaceOffsetPair.interfaceType",0), ("Il2CppRuntimeInterfaceOffsetPair.offset",8),
            ("MethodInfo.methodPointer",0), ("MethodInfo.virtualMethodPointer",8), ("Il2CppString.length",16), ("Il2CppString.chars",20) })
            if (doc.schema_version == 2 && key == "MethodInfo.virtualMethodPointer" && !doc.offsets.ContainsKey(key)) continue;
            else if (doc.offsets[key] != value) throw new InvalidDataException("Unsupported target ABI representation for " + key);
        if (doc.schema_version == 2)
        {
            if (doc.offsets.Keys.Any(k => k.StartsWith("FieldInfo.", StringComparison.Ordinal)))
            {
                foreach (var (key, width) in new[] { ("FieldInfo.name", 8), ("FieldInfo.type", 8),
                    ("FieldInfo.parent", 8), ("FieldInfo.offset", 4), ("FieldInfo.token", 4) })
                    if (!doc.offsets.ContainsKey(key) || doc.field_widths?.TryGetValue(key, out var actual) != true || actual != width)
                        throw new InvalidDataException("Incomplete or invalid field metadata layout: " + key);
                if (!doc.offsets.ContainsKey("FieldInfo.size"))
                    throw new InvalidDataException("Missing field metadata stride.");
            }
            _ = contract.MethodDeclaringTypeOffset;
            _ = contract.VirtualMethodEntryOffset;
            _ = contract.InitializedAndNoError;
            _ = contract.ConstructorNeedsNoWork;
            if (doc.field_widths == null) throw new InvalidDataException("Missing schema 2 physical field widths.");
            var combinedBit = contract.FindBitField("Il2CppClass.initialized_and_no_error");
            var expectedMask = combinedBit == null ? 0 : ((1 << (combinedBit.LastBit - combinedBit.FirstBit + 1)) - 1) << combinedBit.FirstBit;
            if (doc.initialized_and_no_error_mask != expectedMask
                || combinedBit != null && (!doc.offsets.TryGetValue("Il2CppClass.flags1", out var flags1) || flags1 != combinedBit.Offset)
                || contract.FindBitField("Il2CppClass.size_inited") is not { } sizeBit || doc.offsets["Il2CppClass.flags2"] != sizeBit.Offset)
                throw new InvalidDataException("Initialization aliases/masks disagree with compiler bitfields.");
            foreach (var key in doc.offsets.Keys.Where(k => k is "MethodInfo.klass" or "MethodInfo.declaring_type" or "MethodInfo.virtualMethodPointer"
                         or "MethodInfo.invoker_method" or "Il2CppClass.stack_slot_size"
                         or "Il2CppClass.cctor_finished" or "Il2CppClass.cctor_finished_or_no_cctor"))
                if (!doc.field_widths.TryGetValue(key, out var fieldWidth) || fieldWidth != (key.StartsWith("MethodInfo.") ? 8 : 4))
                    throw new InvalidDataException("Invalid semantic field width: " + key);
            foreach (var (key, offset) in doc.offsets.Where(p => !p.Key.EndsWith(".size")))
            {
                if (!doc.field_widths.TryGetValue(key, out var width) || width < 0 || width > 65536
                    || !doc.offsets.TryGetValue(key.Split('.')[0] + ".size", out var size)
                    || offset > size - width || width > 0 && offset % Math.Min(width, 8) != 0
                    || width == 0 && key is not ("Il2CppClass.vtable" or "Il2CppArraySize.vector" or "Il2CppString.chars"))
                    throw new InvalidDataException("Invalid physical field extent: " + key);
            }
            if (doc.offsets["Il2CppClass.vtable"] != doc.offsets["Il2CppClass.size"])
                throw new InvalidDataException("Invalid schema 2 flexible vtable extent.");
        }
        foreach (var key in required.Where(k => !k.EndsWith(".size")))
        {
            if (key == "Il2CppArraySize.vector") continue; // flexible member, constrained above
            var owner = key.Split('.')[0];
            var offset = doc.offsets[key];
            var size = doc.offsets[owner + ".size"];
            if (key == "Il2CppClass.vtable")
            {
                if (offset != size || offset % 8 != 0) throw new InvalidDataException("Invalid flexible vtable layout.");
                continue;
            }
            var width = key.EndsWith(".flags1") || key.EndsWith(".flags2") || key.EndsWith(".typeHierarchyDepth") ? 1
                : key.EndsWith(".interface_offsets_count") || key.EndsWith(".slot") || key.EndsWith(".chars") ? 2
                : key.EndsWith(".cctor_finished_or_no_cctor") || key.EndsWith(".thread_static_fields_offset") || key.EndsWith(".offset") || key.EndsWith(".length") ? 4 : 8;
            if (offset % width != 0 || offset > size - width)
                throw new InvalidDataException("Misaligned or out-of-bounds runtime field: " + key);
        }
    }
    public sealed class Layout
    {
        [JsonRequired] public int schema_version { get; set; } = 1;
        [JsonRequired] public string architecture { get; set; } = "arm64";
        [JsonRequired] public int pointer_size { get; set; } = 8;
        [JsonRequired] public string byte_order { get; set; } = "little";
        [JsonRequired] public string platform { get; set; } = "android";
        [JsonRequired] public string abi_profile { get; set; } = "unity-default/android-aarch64";
        [JsonRequired] public float metadata_version { get; set; }
        [JsonRequired] public string unity_version { get; set; } = "";
        [JsonRequired] public string binary_sha256 { get; set; } = "";
        [JsonRequired] public int initialized_and_no_error_mask { get; set; }
        public string source { get; set; } = "";
        public string header_sha256 { get; set; } = "";
        public int native_cross_checks { get; set; }
        [JsonRequired] public Dictionary<string, int> offsets { get; set; } = new();
        public Dictionary<string, int>? field_widths { get; set; }
        public Dictionary<string, int>? native_abis { get; set; }
        public string compiler_record_layouts { get; set; } = "";
    }
#endif
}

#if NET10_0_OR_GREATER
[JsonSourceGenerationOptions(WriteIndented = true)]
[JsonSerializable(typeof(RuntimeLayoutStartup.Layout))]
[JsonSerializable(typeof(RuntimeLayoutLibrary.LibraryIndex))]
internal partial class RuntimeLayoutJsonContext : JsonSerializerContext { }
#endif
