using System;
using System.Buffers.Binary;
using System.Collections.Generic;
using System.IO;
using System.Text.Json;
using Cpp2IL.Core.Analysis;

namespace Cpp2IL.Core.Tests.Analysis;

public class RuntimeLayoutTests
{
    private static RuntimeLayoutStartup.Layout Profile() => JsonSerializer.Deserialize(
        File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "Fixtures/runtime-layout.json")), RuntimeLayoutJsonContext.Default.Layout)!;

    [Test]
    public void KnownProfileRoundTripsWithoutReflection()
    {
        var profile = Profile();
        var copy = JsonSerializer.Deserialize(JsonSerializer.Serialize(profile, RuntimeLayoutJsonContext.Default.Layout), RuntimeLayoutJsonContext.Default.Layout)!;
        Assert.DoesNotThrow(() => RuntimeLayoutStartup.Validate(copy, "2022.3.62f2", "", 31.1f));
        Assert.That(copy.offsets["Il2CppClass.typeHierarchyDepth"], Is.EqualTo(0x130));
        Assert.That(copy.offsets["Il2CppClass.interface_offsets_count"], Is.EqualTo(0x12E));
        Assert.That(copy.offsets["Il2CppClass.thread_static_fields_offset"], Is.EqualTo(0x114));
    }

    [Test]
    public void Unity2021ProfilePreservesItsDistinctRuntimeLayout()
    {
        var profile = JsonSerializer.Deserialize(File.ReadAllText(Path.Combine(AppContext.BaseDirectory,
            "Fixtures/runtime-layout-2021.json")), RuntimeLayoutJsonContext.Default.Layout)!;
        Assert.DoesNotThrow(() => RuntimeLayoutStartup.Validate(profile, "2021.3.56f2", "", 31f));
        Assert.That(RuntimeLayoutStartup.ProfileFileName(profile.unity_version, profile.metadata_version),
            Is.EqualTo("2021.3.56f2-android-arm64-m31.json"));
        Assert.That(profile.offsets["Il2CppClass.typeHierarchyDepth"], Is.EqualTo(0x12C));
        Assert.That(profile.offsets["Il2CppClass.interface_offsets_count"], Is.EqualTo(0x12A));
        Assert.That(profile.offsets["Il2CppClass.thread_static_fields_offset"], Is.EqualTo(0x110));
        Assert.That(profile.offsets["Il2CppClass.flags1"], Is.EqualTo(0x132));
        Assert.That(profile.offsets["Il2CppClass.flags2"], Is.EqualTo(0x133));
        Assert.That(profile.offsets["Il2CppClass.size"], Is.EqualTo(0x138));
        Assert.That(profile.offsets["Il2CppString.size"], Is.EqualTo(24));
        Assert.Throws<InvalidDataException>(() => RuntimeLayoutStartup.Validate(profile, "2021.3.56f2", "", 31.1f));
        Assert.Throws<InvalidDataException>(() => RuntimeLayoutStartup.Validate(profile, "2022.3.62f2", "", 31f));
        var contract = new RuntimeLayoutContract(profile.offsets);
        contract.ReadBitFields(profile.compiler_record_layouts);
        Assert.That(contract.FindBitField("MethodInfo.is_inflated"), Is.EqualTo(new RuntimeLayoutContract.BitField(83, 1, 1)));
    }

    [TestCase("version")] [TestCase("architecture")] [TestCase("metadata")] [TestCase("hash")]
    [TestCase("field")] [TestCase("range")] [TestCase("alignment")] [TestCase("mask")]
    [TestCase("platform")] [TestCase("abi")]
    public void IncompleteOrIncompatibleProfilesFail(string change)
    {
        var profile = Profile();
        switch (change)
        {
            case "version": profile.unity_version = "2022.3.61f1"; break;
            case "architecture": profile.architecture = "x64"; break;
            case "metadata": profile.metadata_version = 31; break;
            case "hash": profile.binary_sha256 = "different-binary"; break;
            case "field": profile.offsets.Remove("MethodInfo.slot"); break;
            case "range": profile.offsets["Il2CppClass.typeHierarchyDepth"] = profile.offsets["Il2CppClass.size"]; break;
            case "alignment": profile.offsets["Il2CppClass.parent"]++; break;
            case "mask": profile.initialized_and_no_error_mask = 2; break;
            case "platform": profile.platform = "ios"; break;
            case "abi": profile.abi_profile = "custom"; break;
        }
        Assert.Throws<InvalidDataException>(() => RuntimeLayoutStartup.Validate(profile, "2022.3.62f2", "", 31.1f));
    }

    [Test]
    public void JsonMustDeclareIdentityRatherThanInheritDefaults()
        => Assert.Throws<JsonException>(() => JsonSerializer.Deserialize("{}", RuntimeLayoutJsonContext.Default.Layout));

    [Test]
    public void ContractCopiesAndProtectsInputOffsets()
    {
        var input = new Dictionary<string, int> { ["test"] = 123 };
        var contract = new RuntimeLayoutContract(input);
        input["test"] = 456;
        Assert.That(contract.Offsets["test"], Is.EqualTo(123));
        Assert.Throws<NotSupportedException>(() => ((IDictionary<string, int>)contract.Offsets)["test"] = 789);
    }

    private static byte[] Sequence(int depth)
    {
        // ldrb w8,[x0,#depth]; ldrb w9,[x1,#depth]; cmp w8,w9; b.lo +52;
        // ldr x10,[x0,#0xc8]; sub x11,x9,#1; ldr x12,[x10,x11,lsl #3]; cmp x12,x1; b.ne +32.
        uint[] words = [0x39400008U | (uint)depth << 10, 0x39400029U | (uint)depth << 10,
            0x6B09011FU, 0x540001A3U, 0xF940640AU, 0xD100052BU, 0xF86B794CU, 0xEB01019FU, 0x54000101U];
        var bytes = new byte[36];
        for (var i = 0; i < words.Length; i++) BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(i * 4), words[i]);
        return bytes;
    }

    [TestCase(83, 1)] [TestCase(75, 3)]
    public void MethodFlagsComeFromTargetCompilerLayout(int offset, int bit)
    {
        var contract = new RuntimeLayoutContract(new Dictionary<string, int> { ["MethodInfo.size"] = 88 });
        contract.ReadBitFields($"         0 | struct MethodInfo\n    {offset}:{bit}-{bit} |   uint8_t is_inflated\n           | [sizeof=88, align=8]\n");
        Assert.That(contract.FindBitField("MethodInfo.is_inflated"), Is.EqualTo(new RuntimeLayoutContract.BitField(offset, bit, bit)));
    }

    [TestCase("Other", 83, 1, 88)] [TestCase("MethodInfo", 88, 1, 88)]
    [TestCase("MethodInfo", 83, 8, 88)] [TestCase("MethodInfo", 83, 1, 0)]
    public void UnprovedBitLayoutDoesNotReceiveAFallback(string type, int offset, int bit, int size)
    {
        var contract = new RuntimeLayoutContract(new Dictionary<string, int> { ["MethodInfo.size"] = size });
        contract.ReadBitFields($"         0 | struct {type}\n    {offset}:{bit}-{bit} |   uint8_t is_inflated\n           | [sizeof=88, align=8]\n");
        Assert.That(contract.FindBitField("MethodInfo.is_inflated"), Is.Null);
    }

    [Test] public void RealCompilerProfileSuppliesMethodFlags()
    {
        var profile = Profile();
        var contract = new RuntimeLayoutContract(profile.offsets);
        contract.ReadBitFields(profile.compiler_record_layouts);
        Assert.That(contract.FindBitField("MethodInfo.is_inflated"), Is.EqualTo(new RuntimeLayoutContract.BitField(83, 1, 1)));
    }

    [TestCase(0x12C)] [TestCase(0x130)]
    public void NativeEvidenceExtractsActualOffsetRatherThanAssumingVersion(int depth)
        => Assert.That(RuntimeClassLayout.Decode(Sequence(depth)), Is.EqualTo(((int Table, int Depth)?)(0xC8, depth)));

    [TestCase(3, 1)] // wrong branch condition
    [TestCase(8, 32)] // different failure destination
    [TestCase(1, 1024)] // different source and target depth offsets
    [TestCase(6, 65536)] // index register does not come from target depth
    [TestCase(0, 9)] // overwrite target klass (w8 -> w1)
    public void NearMatchesCannotBecomeNativeLayoutEvidence(int instruction, int xor)
    {
        var bytes = Sequence(0x130);
        var span = bytes.AsSpan(instruction * 4);
        BinaryPrimitives.WriteUInt32LittleEndian(span, BinaryPrimitives.ReadUInt32LittleEndian(span) ^ (uint)xor);
        Assert.That(RuntimeClassLayout.Decode(bytes), Is.Null);
    }
}
