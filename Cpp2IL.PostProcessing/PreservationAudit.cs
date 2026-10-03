using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Reflection.PortableExecutable;
namespace Cpp2IL.PostProcessing;

/// <summary>Conservative publication gate: existing metadata and unrelated bodies cannot change.</summary>
public static class PreservationAudit
{
    public static void FreezeUnchangedHeaders(AsmResolver.DotNet.ModuleDefinition module,IReadOnlyCollection<int> approvedTokens)
    {
        // Reading existing CIL enables automatic stack recomputation in AsmResolver.
        // Preserve even a pre-existing zero MaxStack; only approved bodies may be rebuilt.
        foreach(var method in module.GetAllTypes().SelectMany(t=>t.Methods))
            if(method.CilMethodBody is {} body&&!approvedTokens.Contains(method.MetadataToken.ToInt32()))body.ComputeMaxStackOnBuild=false;
    }
    public static void Verify(byte[] original,byte[] candidate,IReadOnlyCollection<int> approvedTokens)
    {
        using var before=new PEReader(new MemoryStream(original));
        using var after=new PEReader(new MemoryStream(candidate));
        var a=before.GetMetadataReader();var b=after.GetMetadataReader();
        var ma=before.GetMetadata().GetContent();var mb=after.GetMetadata().GetContent();
        foreach(var table in Enum.GetValues<TableIndex>())
        {
            int rows=a.GetTableRowCount(table);if(rows==0)continue;
            int width=a.GetTableRowSize(table);
            if(b.GetTableRowCount(table)<rows||b.GetTableRowSize(table)!=width)throw new InvalidDataException("Metadata table changed shape: "+table);
            int first=a.GetTableMetadataOffset(table),second=b.GetTableMetadataOffset(table);
            for(int row=0;row<rows;row++)
            {
                // A method's PE address changes when serialized. Every other old column stays exact.
                int skip=table==TableIndex.MethodDef?4:0;
                if(!ma.AsSpan(first+row*width+skip,width-skip).SequenceEqual(mb.AsSpan(second+row*width+skip,width-skip)))
                    throw new InvalidDataException($"Existing metadata row changed: {table} {row+1}");
            }
        }
        foreach(var heap in Enum.GetValues<HeapIndex>())
        {
            int size=a.GetHeapSize(heap);if(size==0)continue;
            if(b.GetHeapSize(heap)<size||!ma.AsSpan(a.GetHeapMetadataOffset(heap),size).SequenceEqual(mb.AsSpan(b.GetHeapMetadataOffset(heap),size)))
                throw new InvalidDataException("Existing metadata heap changed: "+heap);
        }
        var found=new HashSet<int>();
        foreach(var handle in a.MethodDefinitions)
        {
            var token=MetadataTokens.GetToken(handle);var am=a.GetMethodDefinition(handle);var bm=b.GetMethodDefinition(handle);
            if((am.RelativeVirtualAddress==0)!=(bm.RelativeVirtualAddress==0))throw new InvalidDataException("Method body presence changed: "+token);
            if(approvedTokens.Contains(token)){found.Add(token);continue;}
            if(am.RelativeVirtualAddress==0)continue;
            var ab=before.GetMethodBody(am.RelativeVirtualAddress);var bb=after.GetMethodBody(bm.RelativeVirtualAddress);
            if(!ab.GetILContent().AsSpan().SequenceEqual(bb.GetILContent().AsSpan())||ab.LocalSignature!=bb.LocalSignature
                ||ab.LocalVariablesInitialized!=bb.LocalVariablesInitialized||ab.MaxStack!=bb.MaxStack
                ||!ab.ExceptionRegions.SequenceEqual(bb.ExceptionRegions))
                throw new InvalidDataException($"Unapproved method body changed: 0x{token:X8}");
        }
        if(found.Count!=approvedTokens.Count)throw new InvalidDataException("Approved token missing or duplicated");
    }
}
