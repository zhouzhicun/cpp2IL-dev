using System;
using System.Buffers.Binary;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Tests.Analysis;

public class Arm64UnwindResumeProofTests
{
    // Independent native words for the source-backed LLVM ARM64 ABI contract, relocated to
    // synthetic code/data addresses. These are not obtained from the production pattern table.
    private sealed class Fixture
    {
        internal readonly Dictionary<ulong, uint[]> Bodies = new();
        internal readonly Dictionary<ulong, uint[]> Leaves = new();
        internal readonly Dictionary<ulong, string> Names = new();
        internal readonly Dictionary<ulong, string> Strings = new();
        internal readonly Dictionary<ulong, ulong> Pointers = new();
        internal readonly HashSet<ulong> Bounded = new();
        internal readonly ulong Shift;
        internal bool ReadOnlyVtable = true;
        internal bool StderrImport = true;
        internal ulong Entry => 0x10000 + Shift;
        internal ulong Table => 0x9000 + Shift;
        internal Arm64UnwindResumeProof.Readers Reader => new(
            at => Bodies.GetValueOrDefault(at),
            (at, count) => Leaves.TryGetValue(at, out var code) && code.Length == count ? code : null,
            at => Names.GetValueOrDefault(at), at => Strings.TryGetValue(at, out var text)
                ? Arm64UnwindResumeProof.ReadDiagnosticCString(System.Text.Encoding.ASCII.GetBytes(text + "\0")) : null,
            at => ReadOnlyVtable && Pointers.TryGetValue(at, out var pointer) ? pointer : null,
            at => StderrImport && at == 0x7000 + Shift ? "__sF" : null,
            Bounded.Contains);
        internal bool Prove() => Arm64UnwindResumeProof.Describe(Entry, Reader);
        internal uint[] Code(ulong at) => Bodies[at + Shift];
        internal Fixture(ulong shift = 0)
        {
            Shift = shift; // Page-aligned relocation changes every identity without changing machine semantics.
            void Body(ulong at, string words) => Bodies.Add(at + shift, Parse(words));
            void Leaf(ulong at, string words) => Leaves.Add(at + shift, Parse(words));
            // Resume
            Body(0x10000, """
                D503233F A9BE7BFD A9014FFC 910003FD D11203FF AA0003F3 9109C3E0 940067F9
                F9400A63 B50000C3 9109C3E0 910003E1 AA1303E2 97FFF7F3 14000006 F9400E64
                9109C3E0 910003E1 AA1303E2 94000FED F0FFFFA8 F9400108 90FFFFC1 90FFFFC2
                90FFFFC3 9104C113 91040021 91080042 910C0063 AA1303E0 9400BFE2 AA1303E0
                9400C3E0 9400C7DF
                """);
            // Phase2
            Body(0xE000, """
                D503233F D10203FF A9057BFD A90657F6 A9074FF4 910143FD AA0103F3 AA0003E1
                AA1303E0 AA0203F4 94001FF6 AA1303E0 94002FF4 340005E0 52800055 528000D6
                14000004 AA1303E0 94002FEE 34000520 37F805C0 D10023A2 12800021 AA1303E0
                940027E8 910003E1 AA1303E0 940037E5 350004C0 F9400FE8 B4FFFE68 F85F83A9
                F9400E8A F9400282 52800020 AA1403E3 EB0A013F 1A9502C1 AA1303E4 D63F0100
                7100201F 540002A1 F85F83A8 F9400E89 EB09011F 54FFFC81 B0FFFFC8 F9400108
                D0FFFFC1 D0FFFFC2 D0FFFFC3 9104C113 91040021 91100042 91140063 AA1303E0
                9400C7C8 AA1303E0 9400CBC6 9400CFC5 528000A0 14000006 71001C1F 54000061
                AA1303E0 94003FBF 52800040 A9474FF4 A94657F6 A9457BFD 910203FF D50323BF
                D65F03C0
                """);
            // Forced
            Body(0x14000, """
                D503233F D10203FF A9057BFD A90657F6 A9074FF4 910143FD AA0103F5 AA0003E1
                AA1503E0 AA0403F4 AA0303F3 AA0203F6 940007F4 AA1503E0 940017F2 7100001F
                5400038D 910023E1 AA1503E0 94001FED 350003E0 F94002C2 52800020 52800141
                AA1603E3 AA1503E4 AA1403E5 D63F0260 350002E0 F94013E8 B4FFFDE8 F94002C2
                52800020 52800141 AA1603E3 AA1503E4 D63F0100 7100201F 54FFFCE0 71001C1F
                54000161 AA1503E0 940027D6 17FFFFE2 F94002C2 52800020 52800341 AA1603E3
                AA1503E4 AA1403E5 D63F0260 A9474FF4 A94657F6 A9457BFD 910203FF D50323BF
                D65F03C0
                """);
            // Initialize
            Body(0x16000, """
                D503233F A9BE7BFD A9014FF4 910003FD F0FFFF88 90FFFFA9 91000108 91000129
                AA0003F4 A8812408 52802202 AA0103F3 9400B3F4 AD498261 AD488E62 91088288
                6F00E404 AD0A0281 AD090E82 AD4B8261 AD4A8E62 AA1403E0 2A1F03E1 AD0C0281
                AD0B0E82 AD4D8261 AD4C8E62 AD0E0281 AD0D0E82 AD4F8660 AD4E8A63 AD111284
                AD100680 AD0F0A83 3C83B104 AD121284 94007FDC A9414FF4 2A1F03E0 A8C27BFD
                D50323BF D65F03C0
                """);
            // GetRegister
            Body(0x18000, """
                D503233F A9BD7BFD F9000BF5 A9024FF4 910003FD F9400008 AA0203F3 AA0003F4
                2A0103F5 F9400908 D63F0100 36000140 F9400288 AA1403E0 2A1503E1 F9400D08
                D63F0100 AA0003E8 2A1F03E0 F9000268 14000002 128331A0 A9424FF4 F9400BF5
                A8C37BFD D50323BF D65F03C0
                """);
            // Step
            Body(0x1A000, """
                D503245F F9400008 F9402110 D61F0200
                """);
            // GetInfo
            Body(0x1C000, """
                D503233F A9BE7BFD F9000BF3 910003FD F9400008 AA0103F3 F9402508 D63F0100
                F9400668 F9400BF3 F100011F 12833288 1A9F0100 A8C27BFD D50323BF D65F03C0
                """);
            // ResumeCursor
            Body(0x1E000, """
                D503233F A9BF7BFD 910003FD F9400008 F9402908 D63F0100 12833160 A8C17BFD
                D50323BF D65F03C0
                """);
            // ValidRegister
            Body(0x20000, """
                D503245F 31000C3F 54000069 52800020 D65F03C0 71017C3F 54000069 2A1F03E0
                D65F03C0 7100883F 54000061 52800020 D65F03C0 121B6828 7100811F 1A9F07E0
                D65F03C0
                """);
            // RegisterValue
            Body(0x22000, """
                D503233F A9BE7BFD F9000BF3 910003FD 3100083F 540000E0 7100883F 540000E0
                3100043F 540000E1 91044008 14000009 91042008 14000007 91046008 14000005
                71007C3F 54000108 8B214C08 91004108 F9400100 F9400BF3 A8C27BFD D50323BF
                D65F03C0 B0FFFF28 F9400108 D0FFFF21 D0FFFF22 D0FFFF23 9104C113 91040021
                91180042 911C0063 AA1303E0 940077DD AA1303E0 94007BDB 94007FDA
                """);
            // StepCursor
            Body(0x24000, """
                D503233F A9BD7BFD F9000BFC A9024FF4 910003FD D10843FF 3949A008 34000128
                2A1F03F4 2A1403E0 910843FF A9424FF4 F9400BFC A8C37BFD D50323BF D65F03C0
                3949A808 AA0003F3 34000188 910003E0 52804202 2A1F03E1 94007FEA 910003E1
                AA1303E0 94004BE7 2A0003F4 7100041F 54FFFDA1 1400000F A9405268 12800001
                AA1303E0 F9400D08 D63F0100 F9412E62 AA0003E1 91004263 9109A664 AA1403E0
                94004FD8 2A0003F4 7100041F 54FFFBC1 F9400268 52800021 AA1303E0 F9403508
                D63F0100 3949A268 35FFFAC8 17FFFFD6
                """);
            // InfoCursor
            Body(0x26000, """
                D503245F 3949A008 340000C8 6F00E400 F900203F AD010020 AD000020 D65F03C0
                3DC08800 3D800020 F9413008 AD520001 3DC08C02 F9002028 AD010021 3D800422
                D65F03C0
                """);
            // JumpCursor
            Body(0x28000, """
                D503245F 91004000 14000FFE
                """);
            // Capture
            Leaf(0x2A000, """
                D503245F A9000400 A9010C02 A9021404 A9031C06 A9042408 A9052C0A A906340C
                A9073C0E A9084410 A9094C12 A90A5414 A90B5C16 A90C6418 A90D6C1A A90E741C
                F900781E 910003E1 F9007C01 F900801E 6D110400 6D120C02 6D131404 6D141C06
                6D152408 6D162C0A 6D17340C 6D183C0E 6D194410 6D1A4C12 6D1B5414 6D1C5C16
                6D1D6418 6D1E6C1A 6D1F741C FD01001E FD01041F D2800000 D65F03C0
                """);
            // Restore
            Leaf(0x2C000, """
                D503245F A9410C02 A9421404 A9431C06 A9442408 A9452C0A A946340C A9473C0E
                A9494C12 A94A5414 A94B5C16 A94C6418 A94D6C1A A94E741C F940801E 6D510400
                6D520C02 6D531404 6D541C06 6D552408 6D562C0A 6D57340C 6D583C0E 6D594410
                6D5A4C12 6D5B5414 6D5C5C16 6D5D6418 6D5E6C1A 6D5F741C FD41001E FD41041F
                F9407C10 A9400400 9100021F D65F03C0
                """);
            // SDK SetInfo: complete named function body.
            Body(0x36000, """
                D503233F A9BD7BFD A90157FC A9024FF4 910003FD D11AC3FF F9400008 3909A81F
                2A0103F4 12800001 F9400D08 AA0003F3 D63F0100 B4000CE0 F9400668 92400289
                CB090014 D0000000 9101A3EA 91331000 910263E1 A909ABE8 F90057F4 945CDA96
                34000120 F9403FE8 B40000E8 9101A3E2 AA1303E0 AA1403E1 2A1F03E3 940009B7
                37000AC0 B000E880 91229000 945CDA8E B000D728 B000D729 F945C908 F945CD29
                14000002 91008108 EB09011F 54000602 F940050A EB14015F 54FFFF68 F940090A
                EB14015F 54FFFF09 F9400D15 B000E880 91229000 945CDA80 B4000515 F9400660
                9100E3E2 910003E3 AA1503E1 97FFFE77 B5000440 910263E0 5280C302 2A1F03E1
                945CD14D F9400660 9100E3E1 910003E2 910263E5 52800084 AA1403E3 94000134
                360002C0 3CC503E0 91088269 3D808A60 F94033E8 F9011A68 F94013E8 F9000D28
                B940ABE8 F9012268 52A06008 F900153F B9025268 F9401FE8 F9001D28 F94023E8
                B9003528 F901327F 1400001C B000E880 91229000 945CDA58 F9400268 12800001
                AA1303E0 F9400D08 D63F0100 B9400008 52822D09 72BA5009 6B09011F 540001A1
                B9400408 52800029 72BA8009 6B09011F 54000101 6F00E400 52800028 F901327F
                AD120260 AD110260 3909AA68 14000003 52800028 3909A268 911AC3FF A9424FF4
                A94157FC A8C37BFD D50323BF D65F03C0
                """);
            // SDK SignalStep: complete named function body.
            Body(0x37000, """
                D503245F F9408409 AA0003E8 F9409D2A F900080A F940A12A F9000C0A F940A52A
                F900100A F940A92A F900140A F940AD2A F900180A F940B12A F9001C0A F940B52A
                F900200A F940B92A F900240A F940BD2A F900280A F940C12A F9002C0A F940C52A
                F900300A F940C92A F900340A F940CD2A F900380A F940D12A F9003C0A F940D52A
                F900400A F940D92A F900440A F940DD2A F900480A F940E12A F9004C0A F940E52A
                F900500A F940E92A F900540A F940ED2A F900580A F940F12A F9005C0A F940F52A
                F900600A F940F92A F900640A F940FD2A F900680A F941012A F9006C0A F941052A
                F900700A F941092A F900740A F9410D2A F900780A F941112A F9007C0A F941152A
                F900800A F941192A F900840A F9411D29 5280002A F9008809 52800020 3909A50A
                D65F03C0
                """);
            // SDK DwarfStep: complete named function body.
            Body(0x38000, """
                D503233F A9BA7BFD A9016FFC A90267FA A9035FF8 A90457F6 A9054FF4 910003FD
                D12243FF AA0203E8 AA0303F3 AA0103F6 D100C3A2 D101A3A3 AA0803E1 AA0403F4
                AA0003F5 97FFFDD9 B50003A0 910843E0 5280C302 2A1F03E1 910843F8 945CD0AE
                D100C3A1 D101A3A2 910843E5 52800084 AA1503E0 AA1603E3 94000095 36000200
                910843E1 AA1503E0 AA1303E2 9400053D AA0003F6 910003E0 52804202 AA1303E1
                910003F9 945CD098 AA1F03FA AA1F03F7 9104227B 91006318 14000011 12833220
                912243FF A9454FF4 A94457F6 A9435FF8 A94267FA A9416FFC A8C67BFD D50323BF
                D65F03C0 8B080E69 F9400137 9100075A F101835F 91004318 540007A0 B9400309
                34000169 121B6748 7101011F 54000221 7100153F 54000440 7100093F 540009A1
                F9400708 8B160100 14000022 385CA3A8 EB08035F 54FFFDC1 7100891F AA1B03E9
                54FFFD40 71007D1F 54FFFCE9 1400004B 385CA3A9 EB09035F 54000101 AA1503E0
                AA1303E1 AA1603E2 AA1803E3 9400053E AA0003F7 17FFFFDE F1008B5F 54000221
                AA1503E0 AA1303E1 AA1603E2 AA1803E3 94000535 F90087E0 17FFFFD5 F9400700
                AA1503E1 AA1303E2 AA1603E3 94000644 FD400000 8B1A0F28 FC110100 17FFFFCC
                7100811F 54000420 AA1503E0 AA1303E1 AA1603E2 AA1803E3 94000523 F1007F5F
                540005A8 F83A7B20 17FFFFC1 385C83A8 F9007FF6 39000288 B40001B7 F9422BE8
                B4000168 385CB3A8 340000A8 AA1703F1 AA1603F0 D50321DF 14000004 AA1703F1
                AA1603F0 D503219F AA1103F7 910003E1 52804202 AA1303E0 F90083F7 945CD032
                52800020 17FFFF9F 128331A0 17FFFF9D D000C9C8 F9463508 D0FF8E61 D0FF8D02
                F0FF8C43 91111021 9111F442 9104C113 910FAC63 14000011 D000C9C8 F9463508
                D0FF8E61 B0FF9082 91111021 91310842 14000007 D000C9C8 F9463508 D0FF8E61
                90FF8DE2 91111021 913D3842 B0FF8CC3 9104C113 9119C863 AA1303E0 945CD152
                AA1303E0 945CD480 945CD213
                """);
            Names[0x40000 + shift] = "fprintf"; Names[0x41000 + shift] = "fflush";
            Names[0x42000 + shift] = "abort"; Names[0x43000 + shift] = "memcpy";
            Names[0x44000 + shift] = "memset";
            Strings[0x8100 + shift] = "libunwind: %s - %s\n";
            Strings[0x8200 + shift] = "_Unwind_Resume";
            Strings[0x8300 + shift] = "_Unwind_Resume() can't return";
            Strings[0x8400 + shift] = "unwind_phase2";
            Strings[0x8500 + shift] = "during phase1 personality function said it would stop here, but now in phase2 it did not stop here";
            Strings[0x8600 + shift] = "getRegister";
            Strings[0x8700 + shift] = "unsupported arm64 register";
            Pointers[Table + 0x10] = 0x20000 + shift; Pointers[Table + 0x18] = 0x22000 + shift;
            Pointers[Table + 0x40] = 0x24000 + shift; Pointers[Table + 0x48] = 0x26000 + shift;
            Pointers[Table + 0x50] = 0x28000 + shift; Pointers[Table + 0x68] = 0x36000 + shift;
            Bounded.UnionWith(new ulong[] { 0x36000 + shift, 0x37000 + shift, 0x38000 + shift });
        }
        private static uint[] Parse(string words) => words.Split((char[]?)null, StringSplitOptions.RemoveEmptyEntries)
            .Select(w => uint.Parse(w, NumberStyles.HexNumber, CultureInfo.InvariantCulture)).ToArray();
    }

    [TestCase(0UL)]
    [TestCase(0x1234000000UL)]
    public void ProvesTheCompleteRuntimeContractAcrossRelocation(ulong relocation)
        => Assert.That(new Fixture(relocation).Prove(), Is.True);

    [TestCase(0x10000UL, 5, 0xAA0103F3U)] // Preserve X1 instead of original exception X0.
    [TestCase(0x10000UL, 8, 0xB9400A63U)] // Truncate forced-stop pointer to 32 bits.
    [TestCase(0x10000UL, 9, 0xB40000C3U)] // Invert private_1 normal/forced selection.
    [TestCase(0x10000UL, 11, 0x910023E1U)] // Normal path uses a different cursor address.
    [TestCase(0x10000UL, 15, 0xF9400A64U)] // Forced stop argument comes from wrong private field.
    [TestCase(0x10000UL, 14, 0x14000007U)] // Skip one diagnostic operation.
    [TestCase(0xE000UL, 35, 0xAA0003E3U)] // Personality receives a new X0 instead of original exception.
    [TestCase(0xE000UL, 37, 0x1A9602A1U)] // Reverse cleanup/handler-frame actions.
    [TestCase(0xE000UL, 41, 0x540002A0U)] // Reverse personality-result branch.
    [TestCase(0x14000UL, 23, 0x52800101U)] // FORCE_UNWIND missing CLEANUP_PHASE.
    [TestCase(0x14000UL, 26, 0xAA1503E5U)] // Stop parameter incorrectly becomes cursor.
    [TestCase(0x14000UL, 46, 0x52800141U)] // End-of-stack callback missing END_OF_STACK.
    [TestCase(0x16000UL, 9, 0xA8812808U)] // Cursor vptr initialized from another register.
    [TestCase(0x16000UL, 10, 0x52802002U)] // Incomplete integer context copy (0x100 instead of 0x110).
    [TestCase(0x1A000UL, 2, 0xF9402510U)] // Step dispatches to procinfo slot.
    [TestCase(0x1E000UL, 4, 0xF9402508U)] // Resume dispatches to procinfo instead of register restore.
    [TestCase(0x26000UL, 14, 0xAD000421U)] // Last half of procinfo goes to wrong output range.
    public void RejectsWrongObjectWidthsBranchesActionsAndCursorSlots(ulong address, int instruction, uint word)
    {
        var f = new Fixture(); f.Code(address)[instruction] = word;
        Assert.That(f.Prove(), Is.False);
    }

    [Test] public void EveryRequiredFdeBodyMustBePresentAndComplete()
    {
        var reference = new Fixture();
        foreach (var at in reference.Bodies.Keys)
        {
            var missing = new Fixture(); missing.Bodies.Remove(at);
            Assert.That(missing.Prove(), Is.False, $"Missing exact FDE at {at:X}");
            var shortBody = new Fixture(); shortBody.Bodies[at] = shortBody.Bodies[at][..^1];
            Assert.That(shortBody.Prove(), Is.False, $"Truncated body at {at:X}");
            var trailing = new Fixture(); trailing.Bodies[at] = [..trailing.Bodies[at], 0xD503201FU];
            Assert.That(trailing.Prove(), Is.False, $"Unaccounted native instruction at {at:X}");
        }
    }

    [Test] public void AssemblyLeavesMustPreserveExactRegistersWidthsAndTerminalControlFlow()
    {
        var f = new Fixture(); f.Leaves[0x2A000][18] = 0xB900FC01; // STR W1 instead of saved 64-bit SP.
        Assert.That(f.Prove(), Is.False);
        f = new Fixture(); f.Leaves[0x2C000][34] = 0x9100023F; // Restore SP from X17, not captured X16.
        Assert.That(f.Prove(), Is.False);
        f = new Fixture(); f.Leaves[0x2C000][35] = 0xD65F0020; // Return through X1, not saved PC in LR.
        Assert.That(f.Prove(), Is.False);
        f = new Fixture(); f.Leaves.Remove(0x2A000);
        Assert.That(f.Prove(), Is.False);
    }

    [Test] public void SharedPrimitiveTargetsCannotBeReplacedByUnrelatedFunctions()
    {
        var f = new Fixture();
        // A complete cloned step body still does not establish the SAME initialized cursor primitive.
        f.Bodies[0x3A000] = (uint[])f.Code(0x1A000).Clone();
        f.Code(0x14000)[14] = Branch(0x14000 + 14 * 4, 0x3A000, link: true);
        Assert.That(f.Prove(), Is.False);
        f = new Fixture(); f.Pointers[f.Table + 0x68] = 0x37000;
        Assert.That(f.Prove(), Is.False, "Constructor and step update different cursor layouts");
        f = new Fixture(); f.Pointers[f.Table + 0x50] = 0x26000;
        Assert.That(f.Prove(), Is.False, "A valid procinfo body is not a restore body");
    }

    [Test] public void WritableVtableAndUnboundedLowerLayerDoNotSupplyProof()
    {
        var f = new Fixture { ReadOnlyVtable = false };
        Assert.That(f.Prove(), Is.False);
        foreach (var at in new ulong[] { 0x36000, 0x37000, 0x38000 })
        { f = new Fixture(); f.Bounded.Remove(at); Assert.That(f.Prove(), Is.False); }
    }

    [Test] public void RuntimeNamesAndPrintfTextAloneDoNotProveResume()
    {
        var f = new Fixture(); f.Bodies.Clear();
        Assert.That(f.Prove(), Is.False, "The strings still exist but there is no data/control-flow proof");
        f = new Fixture { StderrImport = false };
        Assert.That(f.Prove(), Is.False);
        foreach (var at in new ulong[] { 0x8100, 0x8200, 0x8300, 0x8400, 0x8500, 0x8600, 0x8700 })
        { f = new Fixture(); f.Strings.Remove(at); Assert.That(f.Prove(), Is.False); }
        foreach (var at in new ulong[] { 0x40000, 0x41000, 0x42000, 0x43000, 0x44000 })
        { f = new Fixture(); f.Names[at] = "unknown"; Assert.That(f.Prove(), Is.False); }
    }

    [Test] public void OnlyAnExactImportedOrExportedRuntimeAbiNameIsSufficient()
    {
        var f = new Fixture(); f.Bodies.Clear(); f.Names[f.Entry] = "_Unwind_Resume";
        Assert.That(f.Prove(), Is.True);
        f.Names[f.Entry] = "_Unwind_Resume_or_Rethrow";
        Assert.That(f.Prove(), Is.False);
        f.Names[f.Entry] = "fake_Unwind_Resume";
        Assert.That(f.Prove(), Is.False);
    }

    [Test] public void PureBoundedTailThunksPreserveIdentityButCyclesAndExtraWritesDoNot()
    {
        var f = new Fixture(); f.Bodies[0x5000] = [Branch(0x5000, f.Entry, false)];
        Assert.That(Arm64UnwindResumeProof.Describe(0x5000, f.Reader), Is.True);
        f.Bodies[0x5000] = [0xAA0103E0, Branch(0x5004, f.Entry, false)];
        Assert.That(Arm64UnwindResumeProof.Describe(0x5000, f.Reader), Is.False);
        f.Bodies[0x5000] = [Branch(0x5000, 0x5000, false)];
        Assert.That(Arm64UnwindResumeProof.Describe(0x5000, f.Reader), Is.False);
        Assert.That(Arm64UnwindResumeProof.Describe(0, f.Reader), Is.False);
        Assert.That(Arm64UnwindResumeProof.Describe(0x10001, f.Reader), Is.False);
    }

    [Test] public void SwappingDistinctSignalAndDwarfTargetsIsRejectedByRoleBodyIdentity()
    {
        var f = new Fixture();
        f.Code(0x24000)[25] = Branch(0x24000 + 25 * 4, 0x38000, true);
        f.Code(0x24000)[40] = Branch(0x24000 + 40 * 4, 0x37000, true);
        Assert.That(f.Prove(), Is.False);
        f = new Fixture(); f.Code(0x37000)[0] = 0xD503201F;
        Assert.That(f.Prove(), Is.False, "Full role body must match, not just FDE, size or symbol-like text");
    }

    private static byte[] ElfWithSegment(uint flags = 5, ulong virtualSize = 0x100, ulong fileSize = 0x100)
    {
        var image = new byte[0x500];
        BinaryPrimitives.WriteUInt32LittleEndian(image, 0x464C457F);
        image[4] = 2; image[5] = 1; image[6] = 1;
        BinaryPrimitives.WriteUInt16LittleEndian(image.AsSpan(18), 183);
        BinaryPrimitives.WriteUInt64LittleEndian(image.AsSpan(32), 64);
        BinaryPrimitives.WriteUInt16LittleEndian(image.AsSpan(54), 56);
        BinaryPrimitives.WriteUInt16LittleEndian(image.AsSpan(56), 1);
        BinaryPrimitives.WriteUInt32LittleEndian(image.AsSpan(64), 1);
        BinaryPrimitives.WriteUInt32LittleEndian(image.AsSpan(68), flags);
        BinaryPrimitives.WriteUInt64LittleEndian(image.AsSpan(72), 0x200);
        BinaryPrimitives.WriteUInt64LittleEndian(image.AsSpan(80), 0x1000);
        BinaryPrimitives.WriteUInt64LittleEndian(image.AsSpan(96), fileSize);
        BinaryPrimitives.WriteUInt64LittleEndian(image.AsSpan(104), virtualSize);
        return image;
    }

    [Test] public void NativeReaderRequiresExecutableFileBackedCoverageOfTheWholeBody()
    {
        Assert.That(Arm64UnwindResumeProof.IsExecutableRange(ElfWithSegment(), 0x1000, 0x100), Is.True);
        Assert.That(Arm64UnwindResumeProof.IsExecutableRange(ElfWithSegment(flags: 4), 0x1000, 0x100), Is.False);
        Assert.That(Arm64UnwindResumeProof.IsExecutableRange(ElfWithSegment(), 0x1000, 0x104), Is.False);
        Assert.That(Arm64UnwindResumeProof.IsExecutableRange(ElfWithSegment(virtualSize: 0x200), 0x1100, 4), Is.False);
        Assert.That(Arm64UnwindResumeProof.IsExecutableRange(ElfWithSegment(), 0x1000, 0), Is.False);
        Assert.That(Arm64UnwindResumeProof.IsExecutableRange(ElfWithSegment(), ulong.MaxValue - 1, 4), Is.False);
        Assert.That(Arm64UnwindResumeProof.IsExecutableRange(ElfWithSegment(fileSize: 0x1000), 0x1000, 4), Is.False);
    }

    [Test] public void MalformedOrOverlappingElfMappingsCannotSupplyExecutableEvidence()
    {
        var image = ElfWithSegment(); image[5] = 2;
        Assert.That(Arm64UnwindResumeProof.IsExecutableRange(image, 0x1000, 4), Is.False);
        image = ElfWithSegment(); BinaryPrimitives.WriteUInt64LittleEndian(image.AsSpan(32), ulong.MaxValue);
        Assert.That(Arm64UnwindResumeProof.IsExecutableRange(image, 0x1000, 4), Is.False);
        image = ElfWithSegment(); BinaryPrimitives.WriteUInt64LittleEndian(image.AsSpan(80), ulong.MaxValue - 4);
        Assert.That(Arm64UnwindResumeProof.IsExecutableRange(image, 0x1000, 4), Is.False);
        image = ElfWithSegment(); image.AsSpan(64, 56).CopyTo(image.AsSpan(120, 56));
        BinaryPrimitives.WriteUInt16LittleEndian(image.AsSpan(56), 2);
        Assert.That(Arm64UnwindResumeProof.IsExecutableRange(image, 0x1000, 4), Is.False);
    }

    [Test] public void DiagnosticByteReaderPreservesPrintfNewlineAndRequiresTheCompleteLiteral()
    {
        var bytes = System.Text.Encoding.ASCII.GetBytes("libunwind: %s - %s\n\0");
        Assert.That(Arm64UnwindResumeProof.ReadDiagnosticCString(bytes), Is.EqualTo("libunwind: %s - %s\n"));
        Assert.That(Arm64UnwindResumeProof.ReadDiagnosticCString(bytes, bytes.Length - 1), Is.EqualTo("libunwind: %s - %s\n"));
        Assert.That(Arm64UnwindResumeProof.ReadDiagnosticCString(bytes, bytes.Length - 2), Is.Null);
        Assert.That(Arm64UnwindResumeProof.ReadDiagnosticCString(bytes[..^1]), Is.Null);
        Assert.That(Arm64UnwindResumeProof.ReadDiagnosticCString("line\r\n\tvalue\0"u8), Is.EqualTo("line\r\n\tvalue"));
        Assert.That(Arm64UnwindResumeProof.ReadDiagnosticCString("line\u0001value\0"u8), Is.Null);
        Assert.That(Arm64UnwindResumeProof.ReadDiagnosticCString(new byte[] { 0x41, 0x80, 0 }), Is.Null);
        Assert.That(Arm64UnwindResumeProof.ReadDiagnosticCString(new byte[] { 0 }), Is.Null);
        var f = new Fixture(); f.Strings[0x8100] = "libunwind: %s - %s";
        Assert.That(f.Prove(), Is.False, "The reader must not normalize away or invent a newline");
    }

    private static uint Branch(ulong pc, ulong target, bool link) =>
        (link ? 0x94000000U : 0x14000000U) | (unchecked((uint)((long)target - (long)pc) / 4) & 0x03FFFFFF);
}
