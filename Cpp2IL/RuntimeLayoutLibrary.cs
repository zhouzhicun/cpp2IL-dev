#if NET10_0_OR_GREATER
using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Security.Cryptography;
using System.Text.Json;
using System.Text.Json.Serialization;
using System.Text.RegularExpressions;

namespace Cpp2IL;

internal static class RuntimeLayoutLibrary
{
    internal static RuntimeLayoutStartup.Layout? Read(string directory, string version, float metadataVersion)
    {
        var manifest = Path.Combine(directory, "runtime-layout-index.json");
        if (!File.Exists(manifest)) return null;
        var index = JsonSerializer.Deserialize(File.ReadAllText(manifest), RuntimeLayoutJsonContext.Default.LibraryIndex)
            ?? throw new InvalidDataException("Empty runtime layout library index.");
        if (index.schema_version != 1 || index.platform != "android" || index.architecture != "arm64" || index.il2cpp_debug != 0)
            throw new InvalidDataException("Unsupported shared runtime layout library identity.");
        if (index.excluded_versions.TryGetValue(version, out var reason))
            throw new InvalidDataException("Runtime layout is deliberately unsupported for Unity " + version + ": " + reason);
        if (!index.versions.TryGetValue(version, out var entry)) return null;
        if (!float.IsFinite(metadataVersion) || !entry.metadata_majors.Contains((int)Math.Floor(metadataVersion)))
            throw new InvalidDataException("Runtime layout SDK metadata major does not match the input.");
        if (!Regex.IsMatch(entry.configuration_id, @"\Ashared-[a-f0-9]{16}\z") || !Regex.IsMatch(entry.sha256, @"\A[a-f0-9]{64}\z"))
            throw new InvalidDataException("Invalid shared runtime layout reference.");
        var file = Path.Combine(directory, entry.configuration_id + ".json");
        var bytes = File.ReadAllBytes(file);
        if (!string.Equals(Convert.ToHexString(SHA256.HashData(bytes)), entry.sha256, StringComparison.OrdinalIgnoreCase))
            throw new InvalidDataException("Shared runtime layout checksum mismatch: " + file);
        var document = JsonSerializer.Deserialize(bytes, RuntimeLayoutJsonContext.Default.Layout)
            ?? throw new InvalidDataException("Empty shared runtime layout: " + file);
        if (document.schema_version != 2 || document.unity_version != "" || document.metadata_version != 0 || document.binary_sha256 != "")
            throw new InvalidDataException("Shared template must be unbound schema 2.");
        // The ABI is selected by exact SDK version. LibCpp2IL metadata subversions are
        // properties of its metadata parser, not different C++ pointer layouts.
        document.unity_version = version;
        document.metadata_version = metadataVersion;
        document.header_sha256 = entry.header_sha256;
        document.source = "shared Android ARM64 Release SDK layout: " + entry.configuration_id;
        RuntimeLayoutStartup.Validate(document, version, "", metadataVersion);
        return document;
    }

    public sealed class LibraryIndex
    {
        [JsonRequired] public int schema_version { get; set; }
        [JsonRequired] public string platform { get; set; } = "";
        [JsonRequired] public string architecture { get; set; } = "";
        [JsonRequired] public int il2cpp_debug { get; set; }
        [JsonRequired] public Dictionary<string, Entry> versions { get; set; } = new();
        [JsonRequired] public Dictionary<string, string> excluded_versions { get; set; } = new();
    }

    public sealed class Entry
    {
        [JsonRequired] public string configuration_id { get; set; } = "";
        [JsonRequired] public string sha256 { get; set; } = "";
        [JsonRequired] public string header_sha256 { get; set; } = "";
        [JsonRequired] public int[] metadata_majors { get; set; } = [];
    }
}
#endif
