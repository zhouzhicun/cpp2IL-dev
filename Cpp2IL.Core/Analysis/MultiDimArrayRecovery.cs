using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Rectangular arrays (<c>T[,]</c>): IL2CPP keeps the per-dimension lengths in a bounds table the array header
/// points to (<c>[array + 0x10]</c>, 16 bytes per dimension: length, lower bound) and addresses an element by the
/// flattened index <c>i * length1 + j</c>. The bounds reads become <c>Array.GetLength(k)</c> and the element
/// accesses <c>Array.GetValue(i, j)</c> / <c>SetValue(value, i, j)</c>, which read as <c>array[i, j]</c>.
/// Runs after the single-dimension recovery, post-SSA, once copies are folded.
/// </summary>
public static class MultiDimArrayRecovery
{
    public static void Run(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var pointerSize = method.AppContext.Binary.PointerSizeBytes;
        var boundsOffset = 2L * pointerSize;
        var elementsOffset = 4L * pointerSize;
        var int32 = method.AppContext.SystemTypes.SystemInt32Type;
        var objectType = method.AppContext.SystemTypes.SystemObjectType;

        var index = MetadataQueryIndex.GetOrCreate(method.AppContext);
        var arrayType = index.FindType("System.Array");
        var getLength = arrayType?.Methods.FirstOrDefault(m => m.Name == "GetLength" && !m.IsStatic && m.Parameters.Count == 1);
        var getLowerBound = arrayType?.Methods.FirstOrDefault(m => m.Name == "GetLowerBound" && !m.IsStatic && m.Parameters.Count == 1);
        var getValue = arrayType?.Methods.FirstOrDefault(m => m.Name == "GetValue" && !m.IsStatic && m.Parameters.Count == 2 && m.Parameters.All(p => p.ParameterType.FullName == "System.Int32"));
        var setValue = arrayType?.Methods.FirstOrDefault(m => m.Name == "SetValue" && !m.IsStatic && m.Parameters.Count == 3 && m.Parameters[0].ParameterType.FullName == "System.Object"
            && m.Parameters.Skip(1).All(p => p.ParameterType.FullName == "System.Int32"));
        var getValue3 = arrayType?.Methods.FirstOrDefault(m => m.Name == "GetValue" && !m.IsStatic && m.Parameters.Count == 3 && m.Parameters.All(p => p.ParameterType.FullName == "System.Int32"));
        var setValue3 = arrayType?.Methods.FirstOrDefault(m => m.Name == "SetValue" && !m.IsStatic && m.Parameters.Count == 4 && m.Parameters[0].ParameterType.FullName == "System.Object"
            && m.Parameters.Skip(1).All(p => p.ParameterType.FullName == "System.Int32"));
        if (getLength == null || getValue == null || setValue == null)
            return;

        var definitions = new Dictionary<LocalVariable, Instruction?>();
        foreach (var instruction in cfg.Instructions)
            if (instruction.Destination is LocalVariable destination)
                definitions[destination] = definitions.ContainsKey(destination) ? null : instruction;

        // bounds pointers: local = [array + 0x10]
        var boundsOf = new Dictionary<LocalVariable, LocalVariable>();
        foreach (var instruction in cfg.Instructions)
            if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable bounds, MemoryOperand { Index: null, Scale: 0, Base: LocalVariable { Type: ArrayTypeAnalysisContext { Rank: >= 2 } } array } load] }
                && load.Addend == boundsOffset)
                boundsOf[bounds] = array;

        var insertions = new List<(Instruction Before, Instruction Inserted)>();
        var lengths = new Dictionary<LocalVariable, (LocalVariable Array, int Dimension)>();
        foreach (var instruction in cfg.Instructions)
            if (instruction is { OpCode: OpCode.Call, Operands: [MethodAnalysisContext { Name: "GetLength", DeclaringType.FullName: "System.Array" }, LocalVariable result, LocalVariable { Type: ArrayTypeAnalysisContext { Rank: 2 or 3 } } array, Immediate dimension] }
                && dimension.Value >= 0 && dimension.Value < ((ArrayTypeAnalysisContext)array.Type).Rank)
                lengths[result] = (array, (int)dimension.Value);

        // 1. bounds reads -> GetLength / GetLowerBound
        foreach (var instruction in cfg.Instructions.ToList())
        {
            for (var i = 0; i < instruction.Operands.Count; i++)
            {
                if (instruction.Operands[i] is not MemoryOperand { Index: null, Scale: 0, Base: LocalVariable bounds } read || !boundsOf.TryGetValue(bounds, out var array))
                    continue;
                if (read.Addend < 0 || read.Addend % (2 * pointerSize) is not (0 or 8) && pointerSize == 8)
                    continue;

                var dimension = (int)(read.Addend / (2 * pointerSize));
                var lowerBound = read.Addend % (2 * pointerSize) != 0;
                var callee = lowerBound ? getLowerBound : getLength;
                if (callee == null)
                    continue;

                var result = new LocalVariable(lowerBound ? "lowerBound" : "length", new Register(null, lowerBound ? "MDLOWER" : "MDLEN"), int32);
                insertions.Add((instruction, new Instruction(-1, OpCode.Call, callee, result, array, new Immediate(dimension)) { Address = instruction.Address }));
                instruction.SetOperand(i, result);
                if (!lowerBound)
                {
                    lengths[result] = (array, dimension);
                    if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable copy, _] })
                        lengths[copy] = (array, dimension);
                }
            }
        }

        // 2. element accesses -> GetValue / SetValue
        foreach (var instruction in cfg.Instructions.ToList())
        {
            for (var i = 0; i < instruction.Operands.Count; i++)
            {
                if (instruction.Operands[i] is not MemoryOperand memory)
                    continue;
                if (RecoverField(method, instruction, i, memory, definitions, lengths, getValue, setValue, insertions))
                {
                    if (instruction.OpCode == OpCode.CallVoid) break;
                    continue;
                }
                LocalVariable array;
                IOperand[] indices;
                MethodAnalysisContext getter, setter;
                if (RectangularArrayAddress.ElementOf(memory, definitions, lengths, pointerSize, elementsOffset) is var (array2, first, second))
                { array = array2; indices = [first, second]; getter = getValue; setter = setValue; }
                else if (getValue3 != null && setValue3 != null && RankThreeArrayAddress.ElementOf(memory, definitions, lengths, pointerSize, elementsOffset) is var (array3, indices3))
                { array = array3; indices = indices3; getter = getValue3; setter = setValue3; }
                else continue;

                var elementType = ((ArrayTypeAnalysisContext)array.Type!).ElementType;
                // The first field shares its address with the whole value. A native partial transfer
                // must not become a GetValue/SetValue of that entire struct if field recovery failed.
                if (elementType.IsValueType && ArrayRecovery.ElementSize(elementType, pointerSize) == 0
                    && instruction.MemoryAccessSize > 0
                    && instruction.MemoryAccessSize < TypeSizes.UnboxedSize(elementType, pointerSize)) continue;
                if (instruction.OpCode == OpCode.Move && i == 0)
                {
                    IOperand stored = instruction.Operands[1];
                    if (elementType.IsValueType)
                    {
                        var boxed = new LocalVariable("boxedElement", new Register(null, "MD_BOX_" + method.Locals.Count), objectType);
                        method.Locals.Add(boxed);
                        insertions.Add((instruction, new Instruction(-1, OpCode.Box, boxed, elementType, stored) { Address = instruction.Address }));
                        stored = boxed;
                    }
                    instruction.OpCode = OpCode.CallVoid;
                    instruction.SetOperands(new IOperand[] { setter, array, stored }.Concat(indices).ToList());
                    break;
                }

                // System.Array.GetValue returns a boxed object, even when the native load was a scalar.
                var boxedElement = new LocalVariable("boxedElement", new Register(null, "MD_GET_" + method.Locals.Count), objectType);
                method.Locals.Add(boxedElement);
                insertions.Add((instruction, new Instruction(-1, OpCode.Call, new IOperand[] { getter, boxedElement, array }.Concat(indices).ToList()) { Address = instruction.Address }));
                // unbox.any also performs castclass semantics for a reference element type.
                var conversion = OpCode.Unbox;
                if (instruction.OpCode == OpCode.Move && i == 1 && instruction.Operands[0] is LocalVariable loaded)
                {
                    loaded.Type = elementType;
                    instruction.OpCode = conversion;
                    instruction.SetOperands(loaded, elementType, boxedElement);
                    break;
                }
                var element = new LocalVariable("element", new Register(null, "MDELEM_" + method.Locals.Count), elementType);
                method.Locals.Add(element);
                insertions.Add((instruction, new Instruction(-1, conversion, element, elementType, boxedElement) { Address = instruction.Address }));
                instruction.SetOperand(i, element);
            }
        }

        if (insertions.Count == 0)
            return;

        var homeBlock = new Dictionary<Instruction, Block>();
        foreach (var block in cfg.Blocks)
            foreach (var instruction in block.Instructions)
                homeBlock[instruction] = block;

        foreach (var (before, inserted) in insertions)
        {
            if (!homeBlock.TryGetValue(before, out var block))
                continue;
            var at = block.Instructions.IndexOf(before);
            if (at >= 0)
                block.Instructions.Insert(at, inserted);
        }
    }

    private static bool RecoverField(MethodAnalysisContext method, Instruction instruction, int operand, MemoryOperand memory,
        Dictionary<LocalVariable, Instruction?> definitions, Dictionary<LocalVariable, (LocalVariable Array, int Dimension)> lengths,
        MethodAnalysisContext getter, MethodAnalysisContext setter, List<(Instruction Before, Instruction Inserted)> insertions)
    {
        var width = instruction.MemoryAccessSize;
        var pointerSize = method.AppContext.Binary.PointerSizeBytes;
        if (instruction.OpCode != OpCode.Move || width <= 0
            || instruction.NativeMemoryAccess is not { Ordered: false } native || native.ByteCount != width
            || RectangularArrayAddress.FieldOf(memory, definitions, lengths, pointerSize, 4L * pointerSize) is not { } address
            || address.Array.Type is not ArrayTypeAnalysisContext { ElementType: { IsValueType: true, IsEnumType: false } elementType }
            || ArrayRecovery.ElementSize(elementType, pointerSize) != 0
            || RecursiveFieldAccess.Path(elementType, address.Offset, width, pointerSize, 0) is not { Count: 1 } path
            || TypeSizes.SizeAndAlignment(path[0].Field.FieldType, pointerSize)?.Size != width
            || native.Floating != (path[0].Field.FieldType.FullName is "System.Single" or "System.Double")) return false;

        var objectType = method.AppContext.SystemTypes.SystemObjectType;
        var boxed = new LocalVariable("boxedElement", new Register(null, "MD_FIELD_BOX_" + method.Locals.Count), objectType);
        method.Locals.Add(boxed);
        var element = new LocalVariable("element", new Register(null, "MD_FIELD_VALUE_" + method.Locals.Count), elementType);
        method.Locals.Add(element);
        void Before(Instruction added) { added.Address = instruction.Address; insertions.Add((instruction, added)); }
        Before(new(-1, OpCode.Call, getter, boxed, address.Array, address.First, address.Second));
        Before(new(-1, OpCode.Unbox, element, elementType, boxed));
        var field = new FieldReference(path[0].Field, element, checked((int)address.Offset));
        if (operand == 0)
        {
            // Read the surrounding value at the store, after any preceding call: only the native
            // field is replaced, so changes to its siblings made by that call are preserved.
            Before(new(-1, OpCode.Move, field, instruction.Operands[1]));
            var updated = new LocalVariable("boxedUpdatedElement", new Register(null, "MD_FIELD_STORE_" + method.Locals.Count), objectType);
            method.Locals.Add(updated);
            Before(new(-1, OpCode.Box, updated, elementType, element));
            instruction.OpCode = OpCode.CallVoid;
            instruction.SetOperands(setter, address.Array, updated, address.First, address.Second);
        }
        else instruction.SetOperand(operand, field);
        return true;
    }

    /// <summary>
    /// <c>il2cpp_array_new_full(klass, lengths, null)</c> -> <c>Array.CreateInstance(typeof(T), n0, n1, ...)</c>. Runs
    /// early (SSA form), while the stores of the lengths into the stack array the helper reads are still there: the
    /// address is taken of an earlier slot version, so once out of SSA those stores look dead.
    /// </summary>
    public static void RecoverAllocations(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var definitions = new Dictionary<LocalVariable, Instruction?>();
        foreach (var instruction in cfg.Instructions)
            if (instruction.Destination is LocalVariable destination)
                definitions[destination] = definitions.ContainsKey(destination) ? null : instruction;

        var insertions = new List<(Instruction Before, Instruction Inserted)>();
        RecoverAllocations(method, cfg, definitions, insertions);
        if (insertions.Count == 0)
            return;

        var homeBlock = new Dictionary<Instruction, Block>();
        foreach (var block in cfg.Blocks)
            foreach (var instruction in block.Instructions)
                homeBlock[instruction] = block;

        foreach (var (before, inserted) in insertions)
        {
            if (!homeBlock.TryGetValue(before, out var block))
                continue;
            var at = block.Instructions.IndexOf(before);
            if (at >= 0)
                block.Instructions.Insert(at, inserted);
        }
    }

    private static void RecoverAllocations(MethodAnalysisContext method, ISILControlFlowGraph cfg, Dictionary<LocalVariable, Instruction?> definitions, List<(Instruction Before, Instruction Inserted)> insertions)
    {
        var appContext = method.AppContext;
        var symbols = Utils.Arm64SymbolTable.GetOrCreate(appContext);
        var index = MetadataQueryIndex.GetOrCreate(appContext);
        var arrayType = index.FindType("System.Array");
        var typeType = index.FindType("System.Type");
        var getTypeFromHandle = typeType?.Methods.FirstOrDefault(m => m.Name == "GetTypeFromHandle" && m.IsStatic && m.Parameters.Count == 1);
        if (arrayType == null || getTypeFromHandle == null)
            return;

        var ordered = cfg.Instructions.ToList();
        var position = new Dictionary<Instruction, int>();
        for (var i = 0; i < ordered.Count; i++)
            position[ordered[i]] = i;

        foreach (var instruction in ordered)
        {
            // the lengths: the nearest preceding store into each slot of the stack array
            var stores = new Dictionary<long, IOperand>();
            foreach (var store in ordered)
            {
                if (position[store] >= position[instruction])
                    break;
                if (store is { OpCode: OpCode.Move, Operands: [LocalVariable slot, var value] } && FrameSlots.OffsetOf(slot) is { } offset)
                    stores[offset] = value;
            }

            if (instruction.OpCode != OpCode.Call || instruction.Operands.Count < 4 || instruction.Operands[0] is not Immediate target
                || symbols.TryGetName(target.UnsignedValue) is not { } helper || !helper.Contains("il2cpp_array_new_full"))
                continue;

            Logging.Logger.VerboseNewline($"array_new_full in {method.Name}: {instruction}", "MdArray");
            if (instruction.Operands is not [_, LocalVariable result, var createdOperand, var lengthsOperand, ..])
                continue;

            // in SSA form the arguments are still the locals the typeof/lea defined
            var created = createdOperand as TypeAnalysisContext ?? (createdOperand is LocalVariable createdLocal && definitions.TryGetValue(createdLocal, out var createdDefinition)
                && createdDefinition is { OpCode: OpCode.Move, Operands: [_, TypeAnalysisContext loadedType] } ? loadedType : null);
            var lengthsPointer = lengthsOperand is AddressOf ? lengthsOperand : lengthsOperand is LocalVariable pointerLocal && definitions.TryGetValue(pointerLocal, out var pointerDefinition)
                && pointerDefinition is { OpCode: OpCode.Move, Operands: [_, AddressOf address] } ? address : null;
            if (created == null || lengthsPointer == null)
            {
                Logging.Logger.VerboseNewline($"array_new_full in {method.Name}: operand shapes [{string.Join(", ", instruction.Operands.Take(4).Select(o => o.GetType().Name))}]", "MdArray");
                continue;
            }

            var arrayContext = (created is RuntimeClassTypeAnalysisContext { RepresentedType: { } represented } ? represented : created) as ArrayTypeAnalysisContext;
            if (arrayContext == null || arrayContext.Rank < 2 || arrayContext.Rank > 3)
            {
                Logging.Logger.VerboseNewline($"array_new_full in {method.Name}: created {created.GetType().Name} {created.FullName}", "MdArray");
                continue;
            }

            if (lengthsPointer is not AddressOf { Target: LocalVariable lengthsSlot } || FrameSlots.OffsetOf(lengthsSlot) is not { } baseOffset)
            {
                Logging.Logger.VerboseNewline($"array_new_full in {method.Name}: lengths pointer {lengthsPointer} ({lengthsPointer.GetType().Name})", "MdArray");
                continue;
            }

            var lengths = new List<IOperand>();
            for (var dimension = 0; dimension < arrayContext.Rank; dimension++)
            {
                if (!stores.TryGetValue(baseOffset + 8L * dimension, out var stored) || ConstantOrLocal(stored, definitions, appContext) is not { } length)
                    break;
                lengths.Add(length);
            }
            if (lengths.Count != arrayContext.Rank)
            {
                Logging.Logger.VerboseNewline($"array_new_full in {method.Name}: lengths {lengths.Count}/{arrayContext.Rank} from slot {baseOffset:X} (stores at [{string.Join(",", stores.Keys.Select(k => k.ToString("X")))}]); slot mentions: [{string.Join(" | ", ordered.Where(x => x.ToString().Contains(lengthsSlot.Register.Name)).Take(6))}]", "MdArray");
                continue;
            }

            var createInstance = arrayType.Methods.FirstOrDefault(m => m.Name == "CreateInstance" && m.IsStatic && m.Parameters.Count == 1 + arrayContext.Rank
                && m.Parameters[0].ParameterType.FullName == "System.Type" && m.Parameters.Skip(1).All(p => p.ParameterType.FullName == "System.Int32"));
            if (createInstance == null)
                continue;

            var elementTypeLocal = new LocalVariable("elementType", new Register(null, "MDTYPE"), typeType);
            insertions.Add((instruction, new Instruction(-1, OpCode.Call, getTypeFromHandle, elementTypeLocal, arrayContext.ElementType)));
            var operands = new List<IOperand> { createInstance, result, elementTypeLocal };
            operands.AddRange(lengths);
            instruction.SetOperands(operands);
            instruction.CallArgumentLayout = CallArgumentLayout.Signature;
            result.Type = arrayContext; // CreateInstance returns Array; the created type is known exactly
        }
    }

    // a length: a constant, a constant the code loaded from the binary's read-only data, or a local
    private static IOperand? ConstantOrLocal(IOperand value, Dictionary<LocalVariable, Instruction?> definitions, ApplicationAnalysisContext appContext)
    {
        var visited = new HashSet<LocalVariable>();
        while (value is LocalVariable local && visited.Add(local) && definitions.TryGetValue(local, out var definition) && definition != null)
        {
            switch (definition)
            {
                case { OpCode: OpCode.Move, Operands: [_, Immediate] or [_, LocalVariable] }:
                    value = definition.Operands[1];
                    continue;
                case { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Index: null } absolute] }
                    when absolute.Base == null || absolute.Base is LocalVariable addressLocal && definitions.TryGetValue(addressLocal, out var addressDefinition)
                        && addressDefinition is { OpCode: OpCode.Move, Operands: [_, Immediate { Value: > 0x10000 }] }:
                {
                    // a constant the compiler placed in the binary's data (adrp/add of a literal, then a load)
                    var address = (ulong)absolute.Addend + (absolute.Base is LocalVariable ? (ulong)((Immediate)definitions[(LocalVariable)absolute.Base]!.Operands[1]).Value : 0UL);
                    try
                    {
                        if (appContext.Binary.TryMapVirtualAddressToRaw(address, out var raw) && raw >= 0)
                            return new Immediate((long)appContext.Binary.ReadPointerAtVirtualAddress(address));
                    }
                    catch
                    {
                        // unreadable: fall through
                    }
                    return null;
                }
                default:
                    return value;
            }
        }

        return value is Immediate or LocalVariable ? value : null;
    }

}
