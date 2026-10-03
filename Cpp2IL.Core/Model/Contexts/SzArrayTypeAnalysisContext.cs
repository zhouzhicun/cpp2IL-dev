using System;
using Cpp2IL.Core.Utils;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Model.Contexts;

public class SzArrayTypeAnalysisContext(TypeAnalysisContext elementType)
    : WrappedTypeAnalysisContext(elementType)
{
    public SzArrayTypeAnalysisContext(Il2CppType rawType, ApplicationAnalysisContext context)
        : this(context.ResolveIl2CppType(rawType.GetEncapsulatedType()))
    {
    }

    public sealed override Il2CppTypeEnum Type => Il2CppTypeEnum.IL2CPP_TYPE_SZARRAY;

    public sealed override string DefaultName => $"{ElementType.DefaultName}[]";

    public sealed override string? OverrideName
    {
        get => $"{ElementType.Name}[]";
        set => throw new NotSupportedException();
    }

    public sealed override bool IsValueType => false;

    // Array wrappers have no Il2CppTypeDefinition of their own, but their managed base
    // is still System.Array. Do not mistake a valid Array/Object receiver for a foreign value.
    public sealed override TypeAnalysisContext? DefaultBaseType =>
        AppContext.SystemTypes.SystemObjectType.DeclaringAssembly.GetTypeByFullName("System.Array");
}
