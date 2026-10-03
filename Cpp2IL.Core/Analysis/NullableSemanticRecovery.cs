using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>Expose core-library value-reader contracts after native field ranges have been resolved.</summary>
internal static class NullableSemanticRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        var changed = NullablePackedFieldRecovery.Run(method);
        return RecoverReads(method, false) || changed;
    }
    internal static bool RunKeyValuePairs(MethodAnalysisContext method) => RecoverReads(method, true);

    private static bool RecoverReads(MethodAnalysisContext method, bool keyValuePair)
    {
        var changed = false;
        foreach (var block in method.ControlFlowGraph!.Blocks)
        foreach (var instruction in block.Instructions.ToArray())
        {
            if (instruction.OpCode is OpCode.Phi or OpCode.Nop || instruction.NativeMemoryAccess is { Ordered: true }) continue;
            for (var p = 0; p < instruction.Operands.Count; p++)
            {
                if (instruction.Operands[p] is not FieldReference field
                    || !instruction.SourcesAndConstants.Any(o => ReferenceEquals(o, field))
                    || instruction.OpCode == OpCode.Move && p == 0) continue;
                var ownerType = field.Local.Type is ByRefTypeAnalysisContext byref ? byref.ElementType : field.Local.Type;
                if (ownerType is not GenericInstanceTypeAnalysisContext nullable
                    || nullable.GenericType.FullName != (keyValuePair ? "System.Collections.Generic.KeyValuePair`2" : "System.Nullable`1")
                    || nullable.GenericArguments.Count != (keyValuePair ? 2 : 1)
                    || !ReferenceEquals(nullable.GenericType.DeclaringAssembly, method.AppContext.SystemTypes.SystemObjectType.DeclaringAssembly)
                    || nullable.GenericType.Definition == null || nullable.HasAnyGenericParameters() || !nullable.IsValueType
                    || !keyValuePair && !nullable.GenericArguments[0].IsValueType
                    || field.Field.DeclaringType.FullName != nullable.FullName) continue;
                var layout = GenericInstanceFieldLayout.Layout(nullable, method.AppContext.Binary.PointerSizeBytes).ToArray();
                // Mono and newer core libraries put these two members in different orders.
                if (layout.Length != 2) continue;
                if (keyValuePair)
                {
                    if (layout.Count(f => f.Field.Name == "key" && f.Type.FullName == nullable.GenericArguments[0].FullName) != 1
                        || layout.Count(f => f.Field.Name == "value" && f.Type.FullName == nullable.GenericArguments[1].FullName) != 1) continue;
                }
                else if (layout.Count(f => f.Field.Name is "hasValue" or "has_value" && f.Type.FullName == "System.Boolean") != 1
                    || layout.Count(f => f.Field.Name == "value" && f.Type.FullName == nullable.GenericArguments[0].FullName) != 1) continue;
                var member = layout.FirstOrDefault(f => f.Offset == field.Offset && f.Field.Name == field.Field.Name
                    && f.Type.FullName == field.Field.FieldType.FullName
                    && f.Field is ConcreteGenericFieldAnalysisContext expected && field.Field is ConcreteGenericFieldAnalysisContext actual
                    && ReferenceEquals(expected.BaseFieldContext, actual.BaseFieldContext));
                if (member.Field == null || TypeSizes.SizeAndAlignment(member.Type, method.AppContext.Binary.PointerSizeBytes) is not { } extent
                    || instruction.MemoryAccessSize != 0 && instruction.MemoryAccessSize != extent.Size
                    || instruction.NativeMemoryAccess is { } native && native.ByteCount != extent.Size) continue;
                // GetValueOrDefault() reads the stored value without adding Value's null exception.
                var name = keyValuePair ? member.Field.Name == "key" ? "get_Key" : "get_Value"
                    : member.Field.Name == "value" ? "GetValueOrDefault" : "get_HasValue";
                var candidates = nullable.GenericType.Methods.Where(m => !m.IsStatic && m.Visibility == System.Reflection.MethodAttributes.Public && m.Name == name
                    && m.Parameters.Count == 0 && m.GenericParameters.Count == 0).ToArray();
                if (candidates.Length != 1) continue;
                var accessor = MetadataQueryIndex.GetOrCreate(method.AppContext).GetInstantiation(candidates[0], nullable.GenericArguments, []);
                if (accessor.ReturnType.FullName != member.Type.FullName) continue;
                var value = new LocalVariable(keyValuePair ? "pairMember" : "nullableMember",
                    new Register(null, $"{(keyValuePair ? "PAIR" : "NULLABLE")}_MEMBER_{method.Locals.Count}"), member.Type);
                method.Locals.Add(value);
                IOperand receiver = field.Local.Type is ByRefTypeAnalysisContext ? field.Local : new AddressOf(field.Local);
                block.Instructions.Insert(block.Instructions.IndexOf(instruction), new Instruction(-1, OpCode.Call, accessor, value, receiver)
                    { Address = instruction.Address, CallArgumentLayout = CallArgumentLayout.Signature });
                instruction.SetOperand(p, value);
                changed = true;
            }
        }
        return changed;
    }
}
