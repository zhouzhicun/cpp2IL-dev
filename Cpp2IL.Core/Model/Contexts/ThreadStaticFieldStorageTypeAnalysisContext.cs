using System.Linq;
using System.Reflection;

namespace Cpp2IL.Core.Model.Contexts;

/// <summary>The per-thread block returned by il2cpp_codegen_get_thread_static_data, distinct from static_fields.</summary>
public sealed class ThreadStaticFieldStorageTypeAnalysisContext(TypeAnalysisContext owner)
    : StaticFieldStorageTypeAnalysisContext(owner, owner.DeclaringAssembly)
{
    public override string DefaultName => $"Il2CppThreadStaticFields<{OwnerType.FullName}>";

    // IL2CPP records the thread-static tag in bit 31. -1 means no offset, not a field at 0x7fffffff.
    // Only a proven thread-storage base permits stripping the tag; ordinary static offset zero is separate.
    public FieldAnalysisContext? FindField(long offset) => offset is >= 0 and < int.MaxValue
        ? OwnerType.Fields.FirstOrDefault(f => f.IsStatic && (f.Attributes & FieldAttributes.Literal) == 0
            && f.Offset < -1 && (f.Offset & int.MaxValue) == offset)
        : null;
}
