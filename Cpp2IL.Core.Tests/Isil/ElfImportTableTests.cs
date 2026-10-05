using System;
using System.IO;
using System.Text;
using LibCpp2IL.Elf;

namespace Cpp2IL.Core.Tests.Isil;

public class ElfImportTableTests
{
    // A standalone ELF fixture: symbol 80 lies beyond the bogus bound inferred from DT_STRSZ=0x400.
    // The relocated VA variant also checks that string addresses are mapped, not used as file offsets.
    private static byte[] Image(ulong imageBase, bool includeDynsym, bool invalidIndex = false)
    {
        var data = new byte[0x2000];
        using var writer = new BinaryWriter(new MemoryStream(data));
        void At(int offset) => writer.BaseStream.Position = offset;
        At(0); writer.Write(new byte[] { 0x7f, (byte)'E', (byte)'L', (byte)'F', 2, 1, 1 });
        At(16); writer.Write((ushort)3); writer.Write((ushort)183); writer.Write(1U);
        writer.Write(0UL); writer.Write(64UL); writer.Write(0x1800UL); writer.Write(0U);
        writer.Write((ushort)64); writer.Write((ushort)56); writer.Write((ushort)2);
        writer.Write((ushort)64); writer.Write((ushort)3); writer.Write(ushort.MaxValue);
        void Program(int position, uint kind, ulong offset, ulong size)
        {
            At(position); writer.Write(kind); writer.Write(7U); writer.Write(offset);
            writer.Write(imageBase + offset); writer.Write(imageBase + offset);
            writer.Write(size); writer.Write(size); writer.Write(8UL);
        }
        Program(64,1,0,(ulong)data.Length);
        Program(120,2,0x100,6*16);
        At(0x100);
        void Dynamic(long tag, ulong value) { writer.Write(tag); writer.Write(value); }
        Dynamic(6,imageBase+0x300); Dynamic(11,24); Dynamic(5,imageBase+0xc00);
        Dynamic(10,0x400); Dynamic(2,24); Dynamic(0,0);
        At(0x300+80*24); writer.Write(1U); writer.Write((byte)0x12); writer.Write((byte)0);
        writer.Write((ushort)0); writer.Write(0UL); writer.Write(0UL);
        if (invalidIndex)
        {
            At(0x300+81*24); writer.Write(1U); writer.Write((byte)0x12);
        }
        At(0xc00); writer.Write(Encoding.ASCII.GetBytes("\0__cxa_throw\0"));
        At(0xd00); writer.Write(imageBase+0xe00);
        writer.Write(((invalidIndex ? 81UL : 80UL)<<32)|1026UL); writer.Write(0L);
        void Section(int position, uint kind, ulong offset, ulong size, ulong stride)
        {
            At(position); writer.Write(0U); writer.Write(kind); writer.Write(2UL);
            writer.Write(imageBase+offset); writer.Write(offset); writer.Write(size);
            writer.Write(0U); writer.Write(0U); writer.Write(8UL); writer.Write(stride);
        }
        Section(0x1840,includeDynsym ? 11U : 0U,0x300,81*24,24);
        Section(0x1880,4,0xd00,24,24);
        return data;
    }

    [TestCase(0UL,true)]
    [TestCase(0x10000UL,true)]
    [TestCase(0UL,false)]
    [TestCase(0x10000UL,false)]
    public void RelocationSymbolIsNotTruncatedBySizeValuedDynamicEntries(ulong imageBase, bool dynsym)
    {
        var image = Image(imageBase,dynsym);
        using var stream = new MemoryStream(image,0,image.Length,true,true);
        var elf = new ElfFile(stream);
        Assert.That(elf.GetImportNameForGotEntry(imageBase+0xe00),Is.EqualTo("__cxa_throw"));
    }

    [Test]
    public void SymbolOutsideDynsymSectionIsRejected()
    {
        var image = Image(0,true,true);
        using var stream = new MemoryStream(image,0,image.Length,true,true);
        var elf = new ElfFile(stream);
        Assert.That(elf.GetImportNameForGotEntry(0xe00),Is.Null);
    }

    [TestCase(0UL)] [TestCase(0x10000UL)]
    public void BssIsMappedMemoryWithoutBecomingFileBacked(ulong imageBase)
    {
        var image=Image(imageBase,true);
        BitConverter.GetBytes(0x3000UL).CopyTo(image,64+40); // PT_LOAD p_memsz exceeds p_filesz
        using var stream=new MemoryStream(image,0,image.Length,true,true);
        var elf=new ElfFile(stream);
        Assert.That(elf.IsMappedVirtualRange(imageBase+0x2ff8,8),Is.True);
        Assert.That(elf.TryMapVirtualAddressToRaw(imageBase+0x2ff8,out _),Is.False);
        Assert.That(elf.IsMappedVirtualRange(imageBase+0x2ff8,9),Is.False);
        Assert.That(elf.IsMappedVirtualRange(imageBase+0x3000,1),Is.False);
        Assert.That(elf.IsMappedVirtualRange(ulong.MaxValue-3,8),Is.False);
        Assert.That(elf.IsMappedVirtualRange(imageBase,0),Is.False);
    }
}
