using System;
using System.Collections.Generic;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Utils;

/// <summary>RET-only code and complete one-instruction tail thunks to it.
/// Names never establish emptiness; every entry needs an exact independent FDE.</summary>
internal static class Arm64EmptyFunctionProof
{
    internal static bool Find(ApplicationAnalysisContext app,ulong entry)
    {
        const string key="Arm64EmptyFunctionProof";
        Dictionary<ulong,bool> cache;
        lock(app)
        {
            cache=app.GetExtraData<Dictionary<ulong,bool>>(key)??new();
            app.PutExtraData(key,cache);
        }
        lock(cache) return FindLocked();
        bool FindLocked()
        {
        if(cache.TryGetValue(entry,out var result))return result;
        var prober=Arm64FunctionBoundaryProber.GetOrCreate(app);
        return cache[entry]=Describe(entry,at=>
        {
            var boundary=prober.Probe(at);
            return boundary.UnwindIssue==null?boundary.Unwind:null;
        },at=>app.Binary.TryMapVirtualAddressToRaw(at,out var raw) && raw>=0 && raw<=app.Binary.RawLength-4
            ?BitConverter.ToUInt32(app.Binary.GetRawBinaryContent().Slice((int)raw,4)):null);
        }
    }

    internal static bool Describe(ulong entry,Func<ulong,ElfUnwindIndex.Frame?> frame,Func<ulong,uint?> word)
    {
        var seen=new HashSet<ulong>();
        for(var depth=0;depth<8 && seen.Add(entry);depth++)
        {
            if((entry&3)!=0 || frame(entry) is not {ExceptionDataIssue:null,ActionDataIssue:null} f
                || f.Start!=entry || f.End-f.Start!=4 || f.CallSites.Count!=0 || word(entry) is not { } bits)return false;
            if(bits==0xd65f03c0)return true;
            if((bits&0xfc000000)!=0x14000000)return false;
            entry=unchecked((ulong)((long)entry+((long)((int)(bits<<6)>>6)<<2)));
        }
        return false;
    }
}
