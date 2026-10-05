using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Text.Json;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Tests.Analysis;

public class Arm64UnwindNdk29Tests
{
    // Independent linked ELF evidence. No test body is read from production profiles.
    private sealed class Fixture
    {
        internal readonly Dictionary<ulong,uint[]> Bodies = new(), Leaves = new();
        internal readonly Dictionary<ulong,string> Names = new(), Strings = new(), Imports = new();
        internal readonly Dictionary<ulong,ulong> Pointers = new();
        internal readonly Dictionary<string,ulong> Roles = new();
        internal readonly HashSet<ulong> Bounded = new(), WritablePointers = new();
        internal readonly ulong Shift, Entry, Table;
        internal Fixture(ulong shift = 0)
        {
            Shift=shift;
            using var json=JsonDocument.Parse(File.ReadAllText(Path.Combine(AppContext.BaseDirectory,"Fixtures/unwind-ndk29.json")));
            var root=json.RootElement;
            ulong Address(string value)=>Convert.ToUInt64(value[2..],16)+shift;
            Entry=Address(root.GetProperty("entry").GetString()!);Table=Address(root.GetProperty("table").GetString()!);
            foreach(var (key,dict) in new[]{("bodies",Bodies),("leaves",Leaves)})
                foreach(var row in root.GetProperty(key).EnumerateObject())dict.Add(Address(row.Name),row.Value.EnumerateArray().Select(w=>w.GetUInt32()).ToArray());
            foreach(var (key,dict) in new[]{("names",Names),("strings",Strings),("imports",Imports)})
                foreach(var row in root.GetProperty(key).EnumerateObject())dict.Add(Address(row.Name),row.Value.GetString()!);
            foreach(var row in root.GetProperty("pointers").EnumerateObject())Pointers.Add(Address(row.Name),Address(row.Value.GetString()!));
            foreach(var row in root.GetProperty("roles").EnumerateObject())Roles.Add(row.Name,Address(row.Value.GetString()!));
            Bounded.UnionWith(Bodies.Keys);
        }
        internal uint[] Code(string role)=>Bodies.GetValueOrDefault(Roles[role]) ?? Leaves[Roles[role]];
        internal Arm64UnwindResumeProof.Readers Reader => new(
            at=>Bounded.Contains(at)?Bodies.GetValueOrDefault(at):null,
            (at,count)=>Leaves.TryGetValue(at,out var words)&&words.Length==count?words:null,
            Names.GetValueOrDefault,Strings.GetValueOrDefault,
            at=>!WritablePointers.Contains(at)&&Pointers.TryGetValue(at,out var value)?value:null,
            Imports.GetValueOrDefault,Bounded.Contains);
        internal bool Prove()=>Arm64UnwindResumeProof.Describe(Entry,Reader);
    }
    [TestCase(0UL)] [TestCase(0x40000000UL)] [TestCase(0x1000000000UL)]
    public void IdentifiesCompleteSdkContractAfterRelocation(ulong shift)
    { Assert.That(new Fixture(shift).Prove(),Is.True); }

    [Test] public void EveryMachineInstructionRetainsItsOpcodeAndWidth()
    {
        var f=new Fixture();Assert.That(f.Prove(),Is.True);var checkedWords=0;
        foreach(var role in f.Roles.Keys)
        {
            var code=f.Code(role);
            for(var n=0;n<code.Length;n++)
            {
                var original=code[n];code[n]^=0x80000000;
                var accepted=f.Prove();code[n]=original;
                Assert.That(accepted,Is.False,$"{role}+0x{n*4:X}: changed opcode/width was accepted");checkedWords++;
            }
        }
        Assert.That(checkedWords,Is.EqualTo(1061));
    }
    [Test] public void EveryCxxFunctionNeedsItsCompleteBoundary()
    {
        var f=new Fixture();
        foreach(var at in f.Bounded.ToArray())
        {
            f.Bounded.Remove(at);var accepted=f.Prove();f.Bounded.Add(at);
            Assert.That(accepted,Is.False,$"Missing complete FDE at 0x{at:X}");
            var words=f.Bodies[at];f.Bodies[at]=words[..^1];accepted=f.Prove();f.Bodies[at]=words;
            Assert.That(accepted,Is.False,$"Truncated body at 0x{at:X}");
        }
    }
    [Test] public void EveryVirtualDispatchSlotMustBeReadonlyAndHaveTheRightBody()
    {
        var f=new Fixture();
        foreach(var slot in f.Pointers.Keys.ToArray())
        {
            f.WritablePointers.Add(slot);var accepted=f.Prove();f.WritablePointers.Remove(slot);
            Assert.That(accepted,Is.False,$"Writable vtable slot 0x{slot:X}");
            var value=f.Pointers[slot];f.Pointers[slot]=f.Entry;accepted=f.Prove();f.Pointers[slot]=value;
            Assert.That(accepted,Is.False,$"Wrong dispatch target in slot 0x{slot:X}");
        }
    }
    [Test] public void CorruptedRuntimeNamesOrDiagnosticBindingsAreRejected()
    {
        var f=new Fixture();
        foreach(var map in new[]{f.Names,f.Strings,f.Imports})
        foreach(var at in map.Keys.ToArray())
        {
            var original=map[at];map[at]="different runtime contract";var accepted=f.Prove();map[at]=original;
            Assert.That(accepted,Is.False,$"Changed runtime binding at 0x{at:X}");
        }
    }
    [TestCase("Resume",7)] [TestCase("Resume",13)] [TestCase("Resume",19)]
    [TestCase("Phase2",13)] [TestCase("Phase2",20)] [TestCase("Phase2",44)]
    [TestCase("Phase2",47)] [TestCase("Phase2",134)] [TestCase("Phase2",136)]
    [TestCase("Forced",14)] [TestCase("Forced",16)] [TestCase("Forced",23)]
    [TestCase("Forced",25)] [TestCase("Forced",30)] [TestCase("Forced",36)]
    [TestCase("Initialize",36)] [TestCase("StepCursor",45)]
    public void ChangedUnwindDependencyCannotBorrowAnotherValidFunction(string role,int index)
    {
        var f=new Fixture();var at=f.Roles[role]+(uint)index*4;
        var original=f.Code(role)[index];
        Assert.That(original&0xFC000000,Is.EqualTo(0x94000000U),"Fixture must point to a BL");
        var originalTarget=(ulong)((long)at+((int)(original<<6)>>4));
        var replacement=f.Roles[originalTarget==f.Roles["GetInfo"]?"GetRegister":"GetInfo"];
        f.Code(role)[index]=0x94000000|((uint)((long)replacement-(long)at)>>2&0x3FFFFFF);
        Assert.That(f.Code(role)[index],Is.Not.EqualTo(original));
        Assert.That(f.Prove(),Is.False);
    }
    [TestCase(false)] [TestCase(true)]
    public void GotAndPageRelaxationsMustStillResolveToTheCompleteRestoreLeaf(bool direct)
    {
        var f=new Fixture();var code=f.Code("CetJumpTarget");var at=f.Roles["CetJumpTarget"];
        var slot=0x4D00000UL;var target=direct?f.Roles["Restore"]:slot;
        var pageDelta=((long)(target&~0xFFFUL)-(long)((at+4)&~0xFFFUL))>>12;
        var imm=(uint)pageDelta&0x1FFFFF;
        code[1]=0x90000000|((imm&3)<<29)|((imm>>2)<<5);
        code[2]=direct?0x91000000|((uint)(target&0xFFF)<<10):0xF9400000|((uint)(target&0xFFF)/8<<10);
        if(!direct)f.Pointers[slot]=f.Roles["Restore"];
        Assert.That(f.Prove(),Is.True);
        if(!direct){f.WritablePointers.Add(slot);Assert.That(f.Prove(),Is.False);f.WritablePointers.Clear();}
        f.Leaves.Remove(f.Roles["Restore"]);Assert.That(f.Prove(),Is.False);
    }
    [Test] public void NopAdrRelaxationKeepsItsRegisterAndCannotSkipAnInstruction()
    {
        var f=new Fixture();var words=f.Code("SetInfo");Assert.That(words[20],Is.EqualTo(0xD503201FU));
        words[21]^=1;Assert.That(f.Prove(),Is.False);
        f=new();f.Code("SetInfo")[20]=0xD503203F;Assert.That(f.Prove(),Is.False);
    }
}
