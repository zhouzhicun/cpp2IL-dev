using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Utils.AsmResolver;

namespace Cpp2IL.Core;

public static class IlGenerator
{
    // Parameter names are display metadata and may be empty, duplicated, or changed after SSA.
    // Keep argument ownership alongside this emission's locals instead of looking it up by name.
    private sealed class EmissionLocals : Dictionary<LocalVariable, CilLocalVariable>
    {
        public readonly Dictionary<LocalVariable, AsmResolver.DotNet.Collections.Parameter> Parameters = [];

        public EmissionLocals(MethodAnalysisContext context, MethodDefinition method)
        {
            var incoming = context.ParameterLocals.Where(p => !p.IsThis && !p.IsMethodInfo).ToArray();
            // Injected analysis contexts can supply a complete signature-ordered list without ordinals.
            // A shortened list cannot establish the positions of unused earlier arguments.
            var completeOrderedList = incoming.Length == context.Parameters.Count
                && incoming.Select((p, i) => p.ParameterIndex < 0 || p.ParameterIndex == i).All(ordered => ordered);
            for (var i = 0; i < incoming.Length; i++)
            {
                var local = incoming[i];
                var ordinal = local.ParameterIndex;
                if (ordinal < 0)
                {
                    var abiMatches = Enumerable.Range(0, context.Parameters.Count).Where(p =>
                        p + (context.IsStatic ? 0 : 1) < context.ParameterOperands.Count
                        && context.ParameterOperands[p + (context.IsStatic ? 0 : 1)] is Register register
                        && register == local.Register).ToArray();
                    if (abiMatches.Length == 1) ordinal = abiMatches[0];
                    else if (abiMatches.Length == 0 && completeOrderedList) ordinal = i;
                }
                if (ordinal < 0 || ordinal >= method.Parameters.Count)
                    throw new System.InvalidOperationException($"Missing signature parameter identity for {context.FullName}: {local.Register}");
                Parameters.Add(local, method.Parameters[ordinal]);
            }
        }
    }

    private const string HelpersNamespace = "Cpp2ILInjected";
    private const string HelpersTypeName = "Cpp2ILHelpers";
    private const string NoteIssueMethodName = "NoteDecompilerIssue";

    public static void InjectHelpersType(ApplicationAnalysisContext appContext)
    {
        var helpersType = appContext.InjectTypeIntoAllAssemblies(
            HelpersNamespace,
            HelpersTypeName,
            null,
            TypeAttributes.Public | TypeAttributes.Class | TypeAttributes.Abstract | TypeAttributes.Sealed);

        helpersType.InjectMethodToAllAssemblies(
            NoteIssueMethodName,
            appContext.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.Static,
            [appContext.SystemTypes.SystemStringType]);

        // Scalar math the hardware does in one instruction (fsqrt, frintm, ...) maps to System.Math, but IL2CPP strips
        // those intrinsics from the metadata; these stand in so the lifter can still express the operation as a call.
        foreach (var scalar in new[] { appContext.SystemTypes.SystemDoubleType, appContext.SystemTypes.SystemSingleType })
        {
            foreach (var unary in new[] { "Sqrt", "Abs", "Floor", "Ceiling", "Round", "Truncate" })
                helpersType.InjectMethodToAllAssemblies(unary, scalar, MethodAttributes.Public | MethodAttributes.Static, [scalar]);

            foreach (var binary in new[] { "Min", "Max" })
                helpersType.InjectMethodToAllAssemblies(binary, scalar, MethodAttributes.Public | MethodAttributes.Static, [scalar, scalar]);
        }

        // runtime functions rendered by name when nothing better can be made of them (see RuntimeHelperCallRendering)
        foreach (var (helperName, arity) in Analysis.RuntimeHelperCallRendering.Helpers)
            helpersType.InjectMethodToAllAssemblies(helperName, appContext.SystemTypes.SystemObjectType, MethodAttributes.Public | MethodAttributes.Static,
                Enumerable.Repeat(appContext.SystemTypes.SystemObjectType, arity).ToArray());

        // Advanced SIMD data processing (vector arrangements), which IL cannot express
        foreach (var (simdName, simdArity) in Utils.SimdHelperCatalog.Helpers)
            helpersType.InjectMethodToAllAssemblies(simdName, appContext.SystemTypes.SystemObjectType, MethodAttributes.Public | MethodAttributes.Static,
                Enumerable.Repeat(appContext.SystemTypes.SystemObjectType, simdArity).ToArray());

        // the lanes of a homogeneous float aggregate argument (Vector2/3/4 in s0..s3), gathered for the call
        for (var lanes = 2; lanes <= 4; lanes++)
            helpersType.InjectMethodToAllAssemblies($"HfaPack{lanes}", appContext.SystemTypes.SystemObjectType, MethodAttributes.Public | MethodAttributes.Static,
                Enumerable.Repeat(appContext.SystemTypes.SystemObjectType, lanes).ToArray());

        // bit operations without an IL instruction (rev/clz/rbit), named after the .NET APIs
        foreach (var bitHelper in new[] { "ReverseEndianness16", "ReverseEndianness32", "ReverseEndianness64", "LeadingZeroCount", "ReverseBits" })
            helpersType.InjectMethodToAllAssemblies(bitHelper, appContext.SystemTypes.SystemInt64Type, MethodAttributes.Public | MethodAttributes.Static, [appContext.SystemTypes.SystemInt64Type]);

        // the high 64 bits of a 128-bit product (smulh/umulh): what a division by a constant compiles to
        helpersType.InjectMethodToAllAssemblies("MulHigh", appContext.SystemTypes.SystemInt64Type, MethodAttributes.Public | MethodAttributes.Static,
            [appContext.SystemTypes.SystemInt64Type, appContext.SystemTypes.SystemInt64Type]);
        helpersType.InjectMethodToAllAssemblies("MulHighUnsigned", appContext.SystemTypes.SystemUInt64Type, MethodAttributes.Public | MethodAttributes.Static,
            [appContext.SystemTypes.SystemUInt64Type, appContext.SystemTypes.SystemUInt64Type]);
        helpersType.InjectMethodToAllAssemblies("NativeMemoryBarrier", appContext.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.Static, [appContext.SystemTypes.SystemInt32Type]);
    }

    public const string HelpersFullName = HelpersNamespace + "." + HelpersTypeName;

    public static void GenerateIl(MethodAnalysisContext context, MethodDefinition definition)
    {
        try { GenerateIlBody(context, definition); }
        finally
        {
            // Thread-pool workers outlive individual methods. A last-instruction reference
            // also roots its evidence archive, including every retired instruction.
            _loweringInstruction = null;
            _loweringContext = null;
        }
    }

    private static void GenerateIlBody(MethodAnalysisContext context, MethodDefinition definition)
    {
        var assembly = context.DeclaringType!.DeclaringAssembly;
        var module = definition.DeclaringModule!;
        var factory = module.CorLibTypeFactory;

        var noteIssueContext = assembly
            .GetTypeByFullName($"{HelpersNamespace}.{HelpersTypeName}")?.Methods.FirstOrDefault(m => m.Name == NoteIssueMethodName);

        var writeLine = noteIssueContext != null
            ? noteIssueContext.ToMethodDescriptor()
            : factory.CorLibScope
                .CreateTypeReference("System", "Console")
                .CreateMemberReference("WriteLine", MethodSignature.CreateStatic(factory.Void, [factory.String]));

        // Close exceptional live-ins before emitting either the synthetic entry or
        // handler. A rejected candidate is projected back to its ordinary CFG.
        var managedCatch = Analysis.ManagedCatchRecovery.ForEmission(context);

        // Change branch targets to instructions
        foreach (var instruction in context.ControlFlowGraph!.Blocks.SelectMany(block => block.Instructions))
        {
            if (instruction.Operands.Count > 0 && instruction.Operands[0] is Block target)
            {
                if (target.Instructions.Count > 0)
                    instruction.SetOperand(0, target.Instructions[0]);
            }
        }

        var body = new CilMethodBody()
        {
            InitializeLocals = true, // Without this ILSpy does: CompilerServices.Unsafe.SkipInit(out object obj);
            ComputeMaxStackOnBuild = false // Calculated below, with an explicit diagnostic for an invalid stack.
        };

        definition.CilMethodBody = body;

        // Make sure context.Locals actually has all locals (idk why it doesn't sometimes)
        foreach (var operand in context.ControlFlowGraph.Instructions.SelectMany(i => i.Operands))
        {
            foreach (var nested in OperandLocals.Read(operand))
                if (!context.Locals.Contains(nested)) context.Locals.Add(nested);
            LocalVariable? local = null;

            if (operand is FieldReference field)
                local = field.Local;

            if (operand is LocalVariable local2)
                local = local2;

            if (operand is MemoryOperand memory && memory.Base is LocalVariable local3)
                local = local3;

            var elementOperand = operand is AddressOf { Target: ArrayAccess elementAddress } ? elementAddress : operand;

            if (elementOperand is ArrayAccess arrayAccess)
            {
                local = arrayAccess.Array;

                if (arrayAccess.Index is LocalVariable index && !context.Locals.Contains(index))
                    context.Locals.Add(index);
            }

            if (operand is ArrayLength arrayLength)
                local = arrayLength.Array;

            if (operand is AddressOf { Target: LocalVariable addressed })
                local = addressed;

            if (operand is AddressOf { Target: FieldReference addressedField })
                local = addressedField.Local;

            if (local != null && !context.Locals.Contains(local))
                context.Locals.Add(local);
        }

        // Map ISIL locals to IL
        var locals = new EmissionLocals(context, definition);
        foreach (var local in context.Locals)
        {
            TypeSignature ilType;

            // Use object if type couldn't be determined, or if it's void, which no locals sig can hold
            if (local.Type != null && local.Type != context.AppContext.SystemTypes.SystemVoidType)
                ilType = local.Type.ToTypeSignature();
            else
                ilType = module.CorLibTypeFactory.Object;

            var ilLocal = new CilLocalVariable(ilType);
            body.LocalVariables.Add(ilLocal);
            locals.Add(local, ilLocal);
        }

        /* foreach (var instruction in context.ControlFlowGraph!.Instructions)
        {
            body.Instructions.Add(CilOpCodes.Ldstr, instruction.ToString());
            body.Instructions.Add(CilOpCodes.Call, _importer!.ImportMethod(_writeLine!));
        }
        body.Instructions.Add(CilOpCodes.Ldstr, "-------------------------------------------------------------------------");
        body.Instructions.Add(CilOpCodes.Call, _importer!.ImportMethod(_writeLine!)); */

        // Generate IL
        Dictionary<Instruction, List<CilInstruction>> instructionMap = [];
        Dictionary<Block, CilInstruction> blockEntryMap = [];
        Dictionary<Block, int> blockStarts = [];
        List<(CilInstruction BranchInstruction, Block TargetBlock)> pendingBlockBranchFixups = [];

        // The structural entry is not emitted. Its successor is the executable entry even when
        // a transformation stores another block first in the list.
        var graph = context.ControlFlowGraph;
        if (graph.EntryBlock.Successors is [var entry] && entry != graph.ExitBlock
            && !ReferenceEquals(entry, graph.Blocks.FirstOrDefault(b => b != graph.EntryBlock && b != graph.ExitBlock && b.Instructions.Count != 0)))
        {
            var entryBranch = new CilInstruction(CilOpCodes.Br, new CilInstructionLabel());
            body.Instructions.Add(entryBranch);
            pendingBlockBranchFixups.Add((entryBranch, entry));
        }

        foreach (var block in context.ControlFlowGraph!.Blocks)
        {
            if (block == context.ControlFlowGraph.EntryBlock || block == context.ControlFlowGraph.ExitBlock)
                continue;

            if (block.Instructions.Count == 0)
                continue;

            if (managedCatch != null) blockStarts[block] = body.Instructions.Count;

            foreach (var instruction in block.Instructions)
            {
                var generated = GenerateInstructions(instruction, context, definition, locals, writeLine, managedCatch?.Plan);
                instructionMap.Add(instruction, generated);

                if (!blockEntryMap.ContainsKey(block) && generated.Count > 0)
                    blockEntryMap[block] = generated[0];
            }

            var lastInstruction = block.Instructions.Last();
            
            if (lastInstruction.OpCode == OpCode.ConditionalJump)
            {
                if (ReferenceEquals(lastInstruction, managedCatch?.Plan.Gate))
                {
                    var normalEntry = new CilInstruction(CilOpCodes.Br, new CilInstructionLabel());
                    body.Instructions.Add(normalEntry);
                    pendingBlockBranchFixups.Add((normalEntry, managedCatch!.TryStart));
                    continue;
                }
                var trueTarget = TryResolveJumpTargetBlock(lastInstruction, context.ControlFlowGraph);
                var falseSuccessor = block.Successors.FirstOrDefault(s => s != trueTarget && s != context.ControlFlowGraph.ExitBlock);
                // Removing empty blocks can merge the true and false edges. The remaining successor
                // is still the false destination; physical emission order is not a fall-through proof.
                if (falseSuccessor == null && trueTarget != null && trueTarget != context.ControlFlowGraph.ExitBlock
                    && block.Successors.Count == 1 && block.Successors[0] == trueTarget)
                    falseSuccessor = trueTarget;
                if (falseSuccessor == null) continue;
                var bridge = new CilInstruction(CilOpCodes.Br, new CilInstructionLabel());
                definition.CilMethodBody!.Instructions.Add(bridge);
                pendingBlockBranchFixups.Add((bridge, falseSuccessor));
            }

            else if (lastInstruction.OpCode != OpCode.Jump && lastInstruction.OpCode != OpCode.Return && lastInstruction.OpCode != OpCode.IndirectJump)
            {
                var successor = block.Successors.FirstOrDefault(s => s != context.ControlFlowGraph.ExitBlock);
                if (successor == null) continue;
                var bridge = new CilInstruction(CilOpCodes.Br, new CilInstructionLabel());
                definition.CilMethodBody!.Instructions.Add(bridge);
                pendingBlockBranchFixups.Add((bridge, successor));
            }
        }
        // Set IL branch targets
        foreach (var kvp in instructionMap)
        {
            var instruction = kvp.Key;
            var il = kvp.Value;

            if (instruction.OpCode == OpCode.Jump || instruction.OpCode == OpCode.ConditionalJump)
            {
                if (ReferenceEquals(instruction, managedCatch?.Plan.Gate)) continue;
                if (instruction.OpCode == OpCode.Jump && instruction.Operands[0] is Block exitTarget && ReferenceEquals(exitTarget, context.ControlFlowGraph.ExitBlock))
                    continue; // emitted as a return above

                var ilBranch = il.First(i => i.OpCode == CilOpCodes.Br || i.OpCode == CilOpCodes.Brtrue);

                if (instruction.Operands[0] is Block targetBlock)
                {
                    context.AddWarning($"Branch target block not in cfg: {instruction} ({targetBlock})");
                    ilBranch.OpCode = CilOpCodes.Nop;
                    ilBranch.Operand = null;
                    continue;
                }

                var target = (Instruction)instruction.Operands[0];

                if (!instructionMap.ContainsKey(target))
                {
                    context.AddWarning($"Branch target not in ISIL to IL map: {instruction} --- {target}");
                    ilBranch.OpCode = CilOpCodes.Nop;
                    ilBranch.Operand = null;
                    continue;
                }

                ilBranch.Operand = new CilInstructionLabel(instructionMap[target][0]);
            }
        }
        
        foreach (var (branchInstruction, targetBlock) in pendingBlockBranchFixups)
        {
            var target = ResolveBlockEntryInstruction(targetBlock, blockEntryMap);
            if (target == null)
            {
                context.AddWarning($"Unable to resolve branch target block: {targetBlock}");
                branchInstruction.OpCode = CilOpCodes.Nop;
                branchInstruction.Operand = null;
                continue;
            }

            branchInstruction.Operand = new CilInstructionLabel(target);
        }

        var typedCatchEmitted = false;
        if (managedCatch != null)
        {
            var starts = blockStarts.ToArray();
            var regions = starts.Select((p, n) => (p.Key, Code: body.Instructions.Skip(p.Value)
                .Take((n + 1 < starts.Length ? starts[n + 1].Value : body.Instructions.Count) - p.Value).ToArray()))
                .ToDictionary(p => p.Key, p => p.Code);
            var protectedCode = managedCatch.TryBlocks.SelectMany(b => regions.GetValueOrDefault(b, [])).ToArray();
            var handlerCode = managedCatch.HandlerBlocks.SelectMany(b => regions.GetValueOrDefault(b, [])).ToArray();
            // A diagnostic call is evidence of incomplete semantic lowering, not a
            // substitute for a handler operation. Do not turn it into a claimed catch.
            var complete = !protectedCode.Concat(handlerCode).Any(i => i.Operand is IMethodDescriptor called
                && ReferenceEquals(called, writeLine))
                && managedCatch.TryBlocks.SelectMany(b => b.Instructions).All(i =>
                    i.Address >= managedCatch.Plan.Proof.ProtectedStart && i.Address < managedCatch.Plan.Proof.ProtectedEnd
                    || instructionMap[i].All(NonThrowingCatchSetup));
            var normalCil = ResolveBlockEntryInstruction(managedCatch.TryStart, blockEntryMap);
            var applied = complete && normalCil != null && CilRegionCatch.TryApply(body, instructionMap[managedCatch.Plan.Gate][0],
                normalCil, instructionMap[managedCatch.Plan.ExceptionValue][0],
                managedCatch.Plan.Proof.CatchType.ToTypeSignature().ToTypeDefOrRef(), protectedCode, handlerCode,
                added => instructionMap[managedCatch.Plan.ExceptionValue].AddRange(added));
            typedCatchEmitted = applied;
            if (!applied)
            {
                // TryApply is transactional. No ordinary edge enters this detached
                // handler; remove its projection so its stloc cannot leave invalid IL.
                var discard = CilRegionCatch.DiscardDetached(body, handlerCode);
                foreach (var key in instructionMap.Where(p => p.Value.Any(discard.Contains)).Select(p => p.Key).ToArray())
                    instructionMap.Remove(key);
                context.AddWarning($"offset: 0x{managedCatch.Plan.Proof.HandlerStart:X} => Typed catch emission proof incomplete");
            }
        }

        var exceptionIssue = NativeExceptionRecovery.Apply(context, definition, instructionMap, typedCatchEmitted);
        NativeSourceMap.Capture(context, instructionMap);

        // Add analysis warnings
        var instructions = body.Instructions;
        // The emitter does not yet cover all native exception regions, even after a partial finally recovery.
        // A clean normal path must not hide a discarded catch/finally. Put this diagnostic at
        // entry so ILSpy cannot drop it as unreachable text appended after the last return.
        if (exceptionIssue != null && !context.AnalysisWarnings.Contains(exceptionIssue))
            context.AddWarning(exceptionIssue);
        foreach (var warning in context.AnalysisWarnings)
        {
            if (warning == exceptionIssue)
            {
                instructions.Insert(0, new CilInstruction(CilOpCodes.Ldstr, warning));
                instructions.Insert(1, new CilInstruction(CilOpCodes.Call, writeLine));
                continue;
            }
            instructions.Add(CilOpCodes.Ldstr, Diagnostic("Warning: " + warning));
            instructions.Add(CilOpCodes.Call, writeLine);
        }
        try
        {
            body.MaxStack = body.ComputeMaxStack();
        }
        catch (StackImbalanceException error)
        {
            // Preserve the body for inspection, but never count a failed stack proof as restored.
            // This bound only accommodates the diagnostic; it does not repair the invalid body.
            var message = $"offset: 0x{context.UnderlyingPointer:X}(method) => Invalid CIL evaluation stack: {error.Message}";
            instructions.Insert(0, new CilInstruction(CilOpCodes.Ldstr, message));
            instructions.Insert(1, new CilInstruction(CilOpCodes.Call, writeLine));
            body.MaxStack = 2;
            context.AddWarning(message);
        }
    }

    // Limit so we don't run into the 16mb limit (see AsmResolver issue #775)
    // the instruction being lowered on this thread, so diagnostics raised deeper down (operand loads/stores) can name its VA
    [System.ThreadStatic] private static Instruction? _loweringInstruction;
    [System.ThreadStatic] private static MethodAnalysisContext? _loweringContext;

    private static string Diagnostic(string message)
    {
        if (_loweringInstruction != null && _loweringContext != null && !message.StartsWith("offset: ", System.StringComparison.Ordinal))
        {
            var at = _loweringInstruction.Address != 0 ? $"0x{_loweringInstruction.Address:X}" : $"0x{_loweringContext.UnderlyingPointer:X}(method)";
            message = $"offset: {at} => {message}";
        }

        return message.Length <= 250 ? message : message[..250] + "…";
    }

    // Every diagnostic names where in libil2cpp it comes from (the lifted instruction's VA, or the method's own VA
    // for an instruction the analysis synthesised), so it can be looked up in a disassembler directly
    private static string Diagnostic(Instruction instruction, MethodAnalysisContext context, string message)
    {
        _loweringInstruction = instruction;
        _loweringContext = context;
        return Diagnostic(message);
    }
    
    private static Block? TryResolveJumpTargetBlock(Instruction jumpInstruction, ISILControlFlowGraph cfg)
    {
        if (jumpInstruction.Operands.Count == 0)
            return null;

        if (jumpInstruction.Operands[0] is Block targetBlock)
            return targetBlock;

        if (jumpInstruction.Operands[0] is Instruction targetInstruction)
            return cfg.FindBlockByInstruction(targetInstruction);

        return null;
    }

    private static CilInstruction? ResolveBlockEntryInstruction(Block block,
        Dictionary<Block, CilInstruction> blockEntryMap, HashSet<Block>? visited = null)
    {
        if (blockEntryMap.TryGetValue(block, out var target))
            return target;

        visited ??= [];
        if (!visited.Add(block))
            return null;

        foreach (var successor in block.Successors)
        {
            var resolved = ResolveBlockEntryInstruction(successor, blockEntryMap, visited);
            if (resolved != null)
                return resolved;
        }
        return null;
    }

    private static List<CilInstruction> GenerateInstructions(Instruction instruction, MethodAnalysisContext context,
        MethodDefinition method, EmissionLocals locals, IMethodDescriptor writeLine, Analysis.ManagedCatchRecovery.Plan? managedCatch = null)
    {
        _loweringInstruction = instruction;
        _loweringContext = context;
        var body = method.CilMethodBody!;
        var instructions = body.Instructions;
        var currentCount = instructions.Count;
        var startIndex = instructions.Count;

        var module = method.DeclaringModule!;

        if (ReferenceEquals(instruction, managedCatch?.Gate))
        {
            var gate = new CilInstruction(CilOpCodes.Nop); instructions.Add(gate); return [gate];
        }
        if (ReferenceEquals(instruction, managedCatch?.ExceptionValue))
        {
            var capture = new CilInstruction(CilOpCodes.Stloc, locals[(LocalVariable)instruction.Destination!]);
            instructions.Add(capture); return [capture];
        }

        switch (instruction.OpCode)
        {
            case OpCode.Invalid:
                instructions.Add(CilOpCodes.Ldstr, Diagnostic(instruction, context, $"Invalid instruction: {instruction}"));
                instructions.Add(CilOpCodes.Call, writeLine);
                break;

            case OpCode.NotImplemented:
                instructions.Add(CilOpCodes.Ldstr, Diagnostic(instruction, context, $"Not implemented instruction: {instruction.Operands[0]}"));
                instructions.Add(CilOpCodes.Call, writeLine);
                break;

            case OpCode.Interrupt:
            case OpCode.Nop:
                instructions.Add(CilOpCodes.Nop);
                break;

            case OpCode.NativeTrap:
                // Preserve termination without pretending a CLR exception reproduces OS/debugger trap delivery.
                // The diagnostic deliberately keeps this boundary visible in the method-success audit.
                var trapMessage = Diagnostic(instruction, context, $"Native trap boundary requires host handling: {instruction.Operands[0]}");
                instructions.Add(CilOpCodes.Ldstr, trapMessage);
                instructions.Add(CilOpCodes.Call, writeLine);
                instructions.Add(CilOpCodes.Ldstr, trapMessage);
                var trapTypes = method.DeclaringModule!.CorLibTypeFactory;
                instructions.Add(CilOpCodes.Newobj, trapTypes.CorLibScope.CreateTypeReference("System", "NotSupportedException")
                    .CreateMemberReference(".ctor", MethodSignature.CreateInstance(trapTypes.Void, [trapTypes.String])));
                instructions.Add(CilOpCodes.Throw);
                break;

            case OpCode.ReadLocal:
            case OpCode.WriteLocal:
                var storage = (LocalVariable)instruction.Operands[instruction.OpCode == OpCode.ReadLocal ? 1 : 0];
                if (instruction.OpCode == OpCode.WriteLocal)
                    Analysis.MemoryStoreAudit.Report(context, instruction, new MemoryOperand(new AddressOf(storage)), storage.Type, "local-storage");
                LoadOperand(instruction.Operands[1], method, locals, writeLine, storage.Type);
                StoreToOperand(instruction.Operands[0], method, locals, writeLine, storage.Type);
                break;

            case OpCode.ReadMemory:
            case OpCode.WriteMemory:
                if (instruction.OpCode == OpCode.WriteMemory && instruction.Operands[1] is MemoryOperand written)
                    Analysis.MemoryStoreAudit.Report(context, instruction, written, instruction.Operands[0] as TypeAnalysisContext, "explicit-memory");
                Analysis.ScalarMemoryEmission.Emit(instruction, instructions,
                    (operand, type) => LoadOperand(operand, method, locals, writeLine, type),
                    (operand, type) => StoreToOperand(operand, method, locals, writeLine, type));
                break;

            case OpCode.Move:
                if (instruction.Operands[0] is FieldReference field) // stfld takes instance before value so LoadOperand StoreToOperand doesn't work
                {
                    // a zeroed struct field is default(T) through its address
                    if (instruction.Operands[1] is Immediate { Value: 0 } && field.Field.FieldType is { IsValueType: true } zeroedField && !IsPrimitiveOrEnum(zeroedField))
                    {
                        if (field.Field.IsStatic)
                            instructions.Add(CilOpCodes.Ldsflda, field.Field.ToFieldDescriptor());
                        else
                        {
                            LoadFieldOwner(field.Local, method, locals);
                            instructions.Add(CilOpCodes.Ldflda, field.Field.ToFieldDescriptor());
                        }

                        instructions.Add(CilOpCodes.Initobj, zeroedField.ToTypeSignature().ToTypeDefOrRef());
                        break;
                    }

                    if (IsPrimitiveValueField(field))
                    {
                        // *ref = value
                        LoadLocal(field.Local, method, locals);
                        LoadOperand(instruction.Operands[1], method, locals, writeLine, field.Field.FieldType);
                        instructions.Add(CilOpCodes.Stobj, field.Field.DeclaringType!.ToTypeSignature().ToTypeDefOrRef());
                        break;
                    }
                    if (!field.Field.IsStatic)
                        LoadFieldOwner(field.Local, method, locals);

                    LoadOperand(instruction.Operands[1], method, locals, writeLine, field.Field.FieldType);
                    instructions.Add(field.Field.IsStatic ? CilOpCodes.Stsfld : CilOpCodes.Stfld, field.Field.ToFieldDescriptor());
                    break;
                }

                // stelem needs array and index before the value, so like stfld it can't go through LoadOperand/StoreToOperand.
                // This also lets ILSpy handle it as a proper array initializer
                if (instruction.Operands[0] is ArrayAccess { Array.Type: SzArrayTypeAnalysisContext { ElementType: { } stored } } target)
                {
                    LoadLocal(target.Array, method, locals);
                    LoadOperand(target.Index, method, locals, writeLine);
                    LoadOperand(instruction.Operands[1], method, locals, writeLine, stored);
                    instructions.Add(CilOpCodes.Stelem, stored.ToTypeSignature().ToTypeDefOrRef());
                    break;
                }

                if (instruction.Operands is [LocalVariable { Type: null } rawZero, Immediate { Value: 0 }]
                    && locals.TryGetValue(rawZero, out var rawZeroLocal))
                {
                    Analysis.ZeroLocalEmission.Emit(instructions, rawZeroLocal);
                    break;
                }

                // a zeroed struct is default(T): initobj on the local's address, not a 0 stored into a struct
                if (instruction.Operands is [LocalVariable { Type: { IsValueType: true } structType } zeroed, Immediate { Value: 0 }]
                    && !IsPrimitiveOrEnum(structType) && locals.TryGetValue(zeroed, out var zeroedLocal))
                {
                    LoadLocalAddress(zeroed, method, locals);
                    instructions.Add(CilOpCodes.Initobj, structType.ToTypeSignature().ToTypeDefOrRef());
                    break;
                }

                if (instruction.IntegerMoveWidth == 32 && Analysis.IntegerOperandConversion.Width(instruction.Operands[1]) != 0
                    && Analysis.IntegerOperandConversion.Width(instruction.Operands[0]) != 0)
                {
                    LoadOperand(instruction.Operands[1], method, locals, writeLine);
                    instructions.Add(CilOpCodes.Conv_U4);
                    if (Analysis.IntegerOperandConversion.Width(instruction.Operands[0]) == 64)
                        instructions.Add(CilOpCodes.Conv_U8);
                    StoreToOperand(instruction.Operands[0], method, locals, writeLine, context.AppContext.SystemTypes.SystemUInt32Type);
                    break;
                }
                LoadOperand(instruction.Operands[1], method, locals, writeLine, DestinationType(instruction.Operands[0]));
                StoreToOperand(instruction.Operands[0], method, locals, writeLine, DestinationType(instruction.Operands[1]) ?? DestinationType(instruction.Operands[0]));
                break;

            case OpCode.NewArr:
                if (instruction.Operands is [_, SzArrayTypeAnalysisContext { ElementType: { } newArrayElement }, { } length])
                {
                    LoadOperand(length, method, locals, writeLine);
                    instructions.Add(CilOpCodes.Newarr, newArrayElement.ToTypeSignature().ToTypeDefOrRef());
                }
                else
                    instructions.Add(CilOpCodes.Ldnull);

                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.Newobj:
                // Constructor pairing belongs to ObjectConstructionRecovery, where control flow,
                // receiver identity and argument definition order can be checked together.
                if (instruction.Operands is [_, TypeAnalysisContext allocatedType] && allocatedType.Methods.FirstOrDefault(m => m is { Name: ".ctor", Parameters.Count: 0 }) is { } parameterlessCtor)
                {
                    // Nothing to fuse with, so the allocation was self-contained. The type is still right, so construct it bare.
                    instructions.Add(CilOpCodes.Newobj, parameterlessCtor.ToMethodDescriptor());
                    StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                }
                else
                {
                    instructions.Add(CilOpCodes.Ldstr, $"offset: 0x{instruction.Address:X} => Unproved constructor for {instruction}");
                    instructions.Add(CilOpCodes.Call, writeLine);
                    instructions.Add(CilOpCodes.Ldnull);
                    StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                }
                break;

            case OpCode.ConstructObject:
                var recoveredConstructor = (MethodAnalysisContext)instruction.Operands[1];
                if (recoveredConstructor.DeclaringType is { IsDelegate: true }
                    && recoveredConstructor.Parameters.Count == 2
                    && instruction.Operands is [_, _, var delegateTarget, RuntimeMethodInfoAnalysisContext
                        { RequiresVirtualDispatch: true, RepresentedMethod: { IsStatic: false } virtualDelegateMethod }])
                {
                    LoadOperand(delegateTarget, method, locals, writeLine, recoveredConstructor.Parameters[0].ParameterType);
                    LoadOperand(delegateTarget, method, locals, writeLine, virtualDelegateMethod.DeclaringType);
                    instructions.Add(CilOpCodes.Ldvirtftn, virtualDelegateMethod.ToMethodDescriptor());
                }
                else
                    for (var i = 0; i < recoveredConstructor.Parameters.Count; i++)
                        LoadOperand(instruction.Operands[i + 2], method, locals, writeLine, recoveredConstructor.Parameters[i].ParameterType);
                instructions.Add(CilOpCodes.Newobj, recoveredConstructor.ToMethodDescriptor());
                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.BitCast:
                Analysis.BitCastEmission.Emit(instruction, method, (operand, type) => LoadOperand(operand, method, locals, writeLine, type));
                StoreToOperand(instruction.Operands[0], method, locals, writeLine, (TypeAnalysisContext)instruction.Operands[1]);
                break;

            case OpCode.FloatToInteger:
                Analysis.Arm64FloatToIntegerEmission.Emit(instruction, method,
                    (operand, type) => LoadOperand(operand, method, locals, writeLine, type));
                StoreToOperand(instruction.Operands[0], method, locals, writeLine, (TypeAnalysisContext)instruction.Operands[1]);
                break;

            case OpCode.IntegerToFloat:
                Analysis.Arm64IntegerToFloatEmission.Emit(instruction, method,
                    (operand, type) => LoadOperand(operand, method, locals, writeLine, type));
                StoreToOperand(instruction.Operands[0], method, locals, writeLine, (TypeAnalysisContext)instruction.Operands[1]);
                break;

            case OpCode.RoundFloat:
                Analysis.Arm64FloatRoundEmission.Emit(instruction, method,
                    (operand, type) => LoadOperand(operand, method, locals, writeLine, type));
                StoreToOperand(instruction.Operands[0], method, locals, writeLine, (TypeAnalysisContext)instruction.Operands[1]);
                break;

            case OpCode.FloatMinMax:
                Analysis.Arm64FloatMinMaxEmission.Emit(instruction, method,
                    (operand, type) => LoadOperand(operand, method, locals, writeLine, type));
                StoreToOperand(instruction.Operands[0], method, locals, writeLine, (TypeAnalysisContext)instruction.Operands[1]);
                break;

            case OpCode.Convert:
                if (instruction.Operands is [_, TypeAnalysisContext convertedTo, var convertedValue, ..])
                {
                    LoadOperand(convertedValue, method, locals, writeLine);
                    var convertedFrom = instruction.Operands.Count > 3 ? instruction.Operands[3] as TypeAnalysisContext
                        : convertedValue is LocalVariable convertedLocal ? convertedLocal.Type : null;
                    var integerWordWidening = convertedTo.FullName is "System.Int64" or "System.UInt64"
                        && convertedFrom?.FullName is "System.Int32" or "System.UInt32";
                    if (integerWordWidening)
                    {
                        // CLI stack I4 values have no signedness. The source domain
                        // determines extension, regardless of the 64-bit destination.
                        // Normalize first when an explicit Int32/UInt32 source hint
                        // accompanies a propagated constant held on the I8 stack.
                        instructions.Add(convertedFrom!.FullName == "System.UInt32" ? CilOpCodes.Conv_U4 : CilOpCodes.Conv_I4);
                    }
                    if (convertedTo.FullName is "System.Single" or "System.Double"
                        && convertedFrom?.FullName is "System.UInt32" or "System.UInt64" or "System.UIntPtr")
                    {
                        // conv.r4/r8 interpret integer stack values as signed. UCVTF and
                        // unsigned managed casts require conv.r.un before narrowing the FP result.
                        instructions.Add(convertedFrom.FullName == "System.UInt32" ? CilOpCodes.Conv_U4
                            : convertedFrom.FullName == "System.UInt64" ? CilOpCodes.Conv_U8 : CilOpCodes.Conv_U);
                        instructions.Add(CilOpCodes.Conv_R_Un);
                    }
                    instructions.Add(convertedTo.FullName switch
                    {
                        "System.SByte" => CilOpCodes.Conv_I1,
                        "System.Byte" => CilOpCodes.Conv_U1,
                        "System.Int16" => CilOpCodes.Conv_I2,
                        "System.UInt16" or "System.Char" => CilOpCodes.Conv_U2,
                        "System.Int32" => CilOpCodes.Conv_I4,
                        "System.UInt32" => CilOpCodes.Conv_U4,
                        "System.Int64" => integerWordWidening && convertedFrom!.FullName == "System.UInt32" ? CilOpCodes.Conv_U8 : CilOpCodes.Conv_I8,
                        "System.UInt64" => integerWordWidening && convertedFrom!.FullName == "System.Int32" ? CilOpCodes.Conv_I8 : CilOpCodes.Conv_U8,
                        "System.Single" => CilOpCodes.Conv_R4,
                        "System.Double" => CilOpCodes.Conv_R8,
                        "System.IntPtr" => CilOpCodes.Conv_I,
                        "System.UIntPtr" => CilOpCodes.Conv_U,
                        _ when convertedTo is PointerTypeAnalysisContext => CilOpCodes.Conv_U,
                        _ => CilOpCodes.Nop,
                    });
                    StoreToOperand(instruction.Operands[0], method, locals, writeLine, convertedTo);
                }
                else
                {
                    instructions.Add(CilOpCodes.Ldc_I4_0);
                    StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                }
                break;

            case OpCode.Box:
                if (instruction.Operands is [_, TypeAnalysisContext boxedType, var boxedValue])
                {
                    // il2cpp_value_box takes the value by address, but IL boxes it by value
                    var boxRepresentation = boxedType.IsEnumType ? boxedType.Fields.FirstOrDefault(f => !f.IsStatic)?.FieldType ?? boxedType : boxedType;
                    LoadOperand(boxedValue is AddressOf { Target: LocalVariable byRef } ? byRef : boxedValue, method, locals, writeLine, boxRepresentation);
                    instructions.Add(CilOpCodes.Box, boxedType.ToTypeSignature().ToTypeDefOrRef());
                }
                else
                    instructions.Add(CilOpCodes.Ldnull);

                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.Unbox:
            case OpCode.UnboxAddress:
                if (instruction.Operands is [_, TypeAnalysisContext unboxedType, var unboxSource])
                {
                    LoadOperand(unboxSource, method, locals, writeLine);
                    instructions.Add(instruction.OpCode == OpCode.UnboxAddress ? CilOpCodes.Unbox : CilOpCodes.Unbox_Any,
                        unboxedType.ToTypeSignature().ToTypeDefOrRef());
                }
                else
                    instructions.Add(CilOpCodes.Ldnull);

                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.ArrayElementIsInst:
                Analysis.ArrayElementIsInstEmission.Emit(instruction, method,
                    (operand,type) => LoadOperand(operand,method,locals,writeLine,type));
                StoreToOperand(instruction.Operands[0],method,locals,writeLine);
                break;

            case OpCode.ReadSelectedStaticField:
            case OpCode.AddressSelectedStaticField:
                Analysis.StaticFieldSelectionEmission.Emit(instruction, method,
                    (operand, type) => LoadOperand(operand, method, locals, writeLine, type));
                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.IsInst:
                if (instruction.Operands is [_, TypeAnalysisContext testedType, var testedValue])
                {
                    LoadOperand(testedValue, method, locals, writeLine);
                    instructions.Add(CilOpCodes.Isinst, testedType.ToTypeSignature().ToTypeDefOrRef());
                }
                else
                    instructions.Add(CilOpCodes.Ldnull);

                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.Throw:
                if (instruction.Operands is [TypeAnalysisContext exceptionType]
                    && exceptionType.Methods.FirstOrDefault(m => m.Name == ".ctor" && m.Parameters.Count == 0) is { } exceptionCtor)
                    instructions.Add(CilOpCodes.Newobj, exceptionCtor.ToMethodDescriptor());
                else if (instruction.Operands is [LocalVariable or FieldReference])
                    LoadOperand(instruction.Operands[0], method, locals, writeLine); // an already-constructed exception
                else
                    instructions.Add(CilOpCodes.Ldnull);

                instructions.Add(CilOpCodes.Throw);
                break;

            case OpCode.Phi:
                instructions.Add(CilOpCodes.Ldstr, Diagnostic(instruction, context, $"Phi opcodes should not exist at this point in decompilation ({instruction})"));
                instructions.Add(CilOpCodes.Call, writeLine);
                break;

            case OpCode.Call:
            case OpCode.CallVoid:
                if (instruction.Operands[0] is not MethodAnalysisContext targetMethod)
                {
                    if (instruction.Operands[0] is Immediate targetAddress)
                        instructions.Add(CilOpCodes.Ldstr, Diagnostic(instruction, context, $"Unrecovered call to {Arm64SymbolTable.GetOrCreate(context.AppContext).Describe(targetAddress.UnsignedValue)}"));
                    else // Probably key function. Just the target, the full operand dump is huge and blows the 16MB #US heap limit
                        instructions.Add(CilOpCodes.Ldstr, Diagnostic(instruction, context, $"Unknown call target operand: {instruction.Operands[0]}"));

                    instructions.Add(CilOpCodes.Call, writeLine);
                    break;
                }

                if (instruction.CallArgumentLayout == CallArgumentLayout.NativeRegisters)
                {
                    instructions.Add(CilOpCodes.Ldstr, Diagnostic(instruction, context, $"Unmapped native argument locations for {targetMethod.FullName}"));
                    instructions.Add(CilOpCodes.Call, writeLine);
                    break;
                }

                if (targetMethod is InjectedMethodAnalysisContext && targetMethod.DeclaringType?.FullName == HelpersFullName
                    && targetMethod.Name == "NativeMemoryBarrier" && instruction.OpCode == OpCode.CallVoid
                    && instruction.Operands is [_, Immediate { Value: >= 0 and <= 15 }])
                {
                    // Managed normal memory: a full fence conservatively implements every DMB domain/direction.
                    // This is deliberately a side-effecting call throughout analysis, never a removable Nop.
                    var core = method.DeclaringModule!.CorLibTypeFactory;
                    instructions.Add(CilOpCodes.Call, core.CorLibScope.CreateTypeReference("System.Threading", "Thread")
                        .CreateMemberReference("MemoryBarrier", MethodSignature.CreateStatic(core.Void)));
                    break;
                }

                if (targetMethod is InjectedMethodAnalysisContext && targetMethod.DeclaringType?.FullName == HelpersFullName
                    && targetMethod.Name is "MulHigh" or "MulHighUnsigned" && instruction.Operands.Count == 4)
                {
                    var integerType = context.AppContext.SystemTypes.SystemUInt64Type;
                    LoadOperand(instruction.Operands[2], method, locals, writeLine, integerType);
                    LoadOperand(instruction.Operands[3], method, locals, writeLine, integerType);
                    Analysis.HighMultiplyEmission.Emit(method, targetMethod.Name == "MulHigh");
                    StoreToOperand(instruction.Operands[1], method, locals, writeLine,
                        targetMethod.Name == "MulHigh" ? context.AppContext.SystemTypes.SystemInt64Type : integerType);
                    break;
                }
                var importedMethod = targetMethod.ToMethodDescriptor();

                var thisParamIndex = instruction.OpCode == OpCode.Call ? 2 : 1;
                var interfaceDispatch = !targetMethod.IsStatic && targetMethod.DeclaringType?.IsInterface == true;
                var virtualDispatch = interfaceDispatch || instruction.RequiresVirtualDispatch;
                TypeAnalysisContext? constrainedReceiver = null;

                if (!targetMethod.IsStatic) // Load 'this' param
                {
                    if ((instruction.Operands.Count - 1) >= thisParamIndex
                        && (IsForeignReceiver(instruction.Operands[thisParamIndex], targetMethod.DeclaringType)
                            || instruction.Operands[thisParamIndex] is AddressOf && targetMethod.DeclaringType is { IsValueType: false })
                        && InstructionSets.Arm64UnusedReceiver.IsUnused(targetMethod))
                    {
                        // the receiver was a dead argument the compiler left something unrelated in: it is our own this
                        // when we have a compatible one, else nothing (the callee provably ignores it)
                        if (!context.IsStatic && context.DeclaringType != null && targetMethod.DeclaringType != null && DerivesFrom(context.DeclaringType, targetMethod.DeclaringType))
                            instructions.Add(CilOpCodes.Ldarg_0);
                        else
                            instructions.Add(CilOpCodes.Ldnull);
                    }
                    else if ((instruction.Operands.Count - 1) >= thisParamIndex)
                    {
                        var receiver = instruction.Operands[thisParamIndex];
                        constrainedReceiver = virtualDispatch ? ReceiverValueType(receiver) : null;
                        if (constrainedReceiver != null && receiver is LocalVariable { Type: not ByRefTypeAnalysisContext } value)
                            LoadLocalAddress(value, method, locals);
                        else if (constrainedReceiver != null && receiver is FieldReference or ArrayAccess)
                            LoadOperand(new AddressOf(receiver), method, locals, writeLine);
                        else
                            LoadOperand(receiver, method, locals, writeLine, targetMethod.DeclaringType);
                    }
                    else
                    {
                        instructions.Add(CilOpCodes.Ldstr, Diagnostic(instruction, context, $"Non static method called without 'this' param ({instruction})"));
                        instructions.Add(CilOpCodes.Call, writeLine);
                        instructions.Add(CilOpCodes.Ldnull);
                    }
                }

                // Load normal params
                var callParamIndex = instruction.OpCode == OpCode.Call ? (targetMethod.IsStatic ? 2 : 3) : (targetMethod.IsStatic ? 1 : 2);
                // A call whose target was only identified after lifting still carries the operands the
                // unknown-callee convention gave it, which may be fewer than the method actually takes.
                // The stack still has to match the signature, so anything missing gets a placeholder.
                var availableArgs = instruction.Operands.Count - callParamIndex;
                List<CilLocalVariable> pinnedArguments = [];
                for (var i = 0; i < targetMethod.Parameters.Count; i++)
                {
                    var parameterType = targetMethod.Parameters[i].ParameterType;

                    if (i >= availableArgs)
                        PushDefaultOf(parameterType, method);
                    else if (Analysis.NativeAddressArgumentEmission.TryEmit(instruction.Operands[callParamIndex + i], parameterType,
                                 method, operand => LoadOperand(operand, method, locals, writeLine)) is { } pinnedArgument)
                        pinnedArguments.Add(pinnedArgument);
                    // a struct too large for registers is passed by the address of a copy on arm64; the C# parameter
                    // takes it by value, so the argument is the struct itself, not its address
                    else if (parameterType is { IsValueType: true } and not WrappedTypeAnalysisContext && !IsPrimitiveOrEnum(parameterType)
                        && instruction.Operands[callParamIndex + i] is AddressOf { Target: LocalVariable byAddress }
                        && Analysis.Inference.ReferenceTypeConstraints.Same(parameterType, byAddress.Type))
                        LoadLocal(byAddress, method, locals);
                    else if (parameterType is { IsValueType: true } and not WrappedTypeAnalysisContext && !IsPrimitiveOrEnum(parameterType)
                        && instruction.Operands[callParamIndex + i] is AddressOf { Target: FieldReference fieldByAddress }
                        && Analysis.Inference.ReferenceTypeConstraints.Same(parameterType, fieldByAddress.Field.FieldType))
                        LoadOperand(fieldByAddress, method, locals, writeLine, parameterType);
                    else
                        LoadOperand(instruction.Operands[callParamIndex + i], method, locals, writeLine, parameterType);
                }

                // An interface declaration has no implementation body to call directly.
                // Keep its receiver and let the runtime dispatch the interface slot.
                if (constrainedReceiver != null)
                    instructions.Add(CilOpCodes.Constrained, constrainedReceiver.ToTypeSignature().ToTypeDefOrRef());
                instructions.Add(virtualDispatch ? CilOpCodes.Callvirt : CilOpCodes.Call, importedMethod);
                foreach (var pinnedArgument in pinnedArguments)
                    Analysis.NativeAddressArgumentEmission.Release(pinnedArgument, instructions);

                // the lifter's guess at whether the callee returns anything can disagree with the
                // signature we later resolved, so go by the signature and balance the stack
                if (!targetMethod.IsVoid)
                {
                    if (instruction.OpCode == OpCode.Call)
                        StoreToOperand(instruction.Operands[1], method, locals, writeLine);
                    else
                        instructions.Add(CilOpCodes.Pop);
                }

                break;

            case OpCode.IndirectCall:
                instructions.Add(CilOpCodes.Ldstr, Diagnostic(instruction, context, $"Indirect call: {instruction.Operands[0]} (should have been resolved before IL gen)"));
                instructions.Add(CilOpCodes.Call, writeLine);
                break;

            case OpCode.Return:
                if (!context.IsVoid)
                {
                    // a struct returned through the hidden buffer: the value is what the callee wrote into that
                    // buffer, which is modelled as the struct-typed local the buffer register became
                    if (context.AppContext.InstructionSet.CallingConventionResolver?.NativeBodyReturnBuffer(context) != null
                        && context.Locals.FirstOrDefault(l => l.Name == "returnBuffer") is { } returnBuffer && locals.ContainsKey(returnBuffer))
                        LoadLocal(returnBuffer, method, locals);
                    else if (instruction.Operands.Count == 1)
                        LoadOperand(instruction.Operands[0], method, locals, writeLine, context.ReturnType);
                    else
                        instructions.Add(CilOpCodes.Ldnull); // ret still pops a value even if we lost track of it
                }
                instructions.Add(CilOpCodes.Ret);
                break;

            case OpCode.Jump when instruction.Operands[0] is Block jumpExit && ReferenceEquals(jumpExit, context.ControlFlowGraph?.ExitBlock):
                // a jump straight to the exit block (a rewritten idiom whose continuation was the method's end) is a return
                if (!context.IsVoid)
                    instructions.Add(CilOpCodes.Ldnull);
                instructions.Add(CilOpCodes.Ret);
                break;

            case OpCode.Jump:
                instructions.Add(CilOpCodes.Br, new CilInstructionLabel());
                break;

            case OpCode.ConditionalJump:
                LoadOperand(instruction.Operands[1], method, locals, writeLine);
                instructions.Add(CilOpCodes.Brtrue, new CilInstructionLabel());
                break;

            case OpCode.IndirectJump:
                instructions.Add(CilOpCodes.Ldstr, Diagnostic(instruction, context, $"Indirect jump: {instruction.Operands[0]} (should have been resolved before IL gen)"));
                instructions.Add(CilOpCodes.Call, writeLine);
                break;

            case OpCode.ShiftStack:
                instructions.Add(CilOpCodes.Ldstr, Diagnostic(instruction, context, $"Stack shift: {instruction} (stack analysis should have removed these)"));
                instructions.Add(CilOpCodes.Call, writeLine);
                break;

            case OpCode.CheckEqual:
            case OpCode.CheckGreater:
            case OpCode.CheckLess:
            case OpCode.CheckNotEqual:
            case OpCode.CheckGreaterOrEqual:
            case OpCode.CheckLessOrEqual:
            case OpCode.CheckGreaterUnsigned:
            case OpCode.CheckLessUnsigned:
            case OpCode.CheckGreaterOrEqualUnsigned:
            case OpCode.CheckLessOrEqualUnsigned:

            case OpCode.Add:
            case OpCode.Subtract:
            case OpCode.Multiply:
            case OpCode.Divide:
            case OpCode.DivideUnsigned:
            case OpCode.Modulo:

            case OpCode.ShiftLeft:
            case OpCode.ShiftRight:
            case OpCode.ShiftRightUnsigned:

            case OpCode.And:
            case OpCode.Or:
            case OpCode.Xor:
                // klass pointer read => GetType
                if (instruction.OpCode is OpCode.CheckEqual or OpCode.CheckNotEqual
                    && TryEmitExactTypeComparison(instruction, method, locals, writeLine))
                    break;

                // A full-width native pointer null check becomes an object/null
                // comparison, not an object/I4 stack comparison. A W comparison
                // does not prove managed nullness and must not use this lowering.
                if (instruction.OpCode is OpCode.CheckEqual or OpCode.CheckNotEqual
                    && instruction.IntegerComparisonWidth is 0 or 64
                    && TryEmitManagedNullComparison(instruction, method, locals, writeLine))
                    break;

                // Float arithmetic on a promoted integer operand needs an explicit conversion, so both
                // operands are coerced to the (float) result type. A no-op when they already match.
                var floatConversion = FloatArithmeticConversion(instruction);
                var integerConversion = Analysis.IntegerOperandConversion.For(instruction);
                var nativeFloatingType = NativeFloatingOperandType(instruction);

                LoadOperand(instruction.Operands[1], method, locals, writeLine, nativeFloatingType);
                if (floatConversion is { } conv1)
                    instructions.Add(conv1);
                else if (integerConversion.Left is { } leftConversion)
                    instructions.Add(leftConversion);
                LoadOperand(instruction.Operands[2], method, locals, writeLine, nativeFloatingType);
                if (floatConversion is { } conv2)
                    instructions.Add(conv2);
                else if (integerConversion.Right is { } rightConversion)
                    instructions.Add(rightConversion);

                switch (instruction.OpCode)
                {
                    case OpCode.CheckEqual: instructions.Add(CilOpCodes.Ceq); break;
                    case OpCode.CheckGreater: instructions.Add(CilOpCodes.Cgt); break;
                    case OpCode.CheckLess: instructions.Add(CilOpCodes.Clt); break;
                    case OpCode.CheckGreaterUnsigned: instructions.Add(CilOpCodes.Cgt_Un); break;
                    case OpCode.CheckLessUnsigned: instructions.Add(CilOpCodes.Clt_Un); break;
                    case OpCode.CheckGreaterOrEqualUnsigned:
                        instructions.Add(CilOpCodes.Clt_Un);
                        instructions.Add(CilOpCodes.Ldc_I4_0);
                        instructions.Add(CilOpCodes.Ceq);
                        break;
                    case OpCode.CheckLessOrEqualUnsigned:
                        instructions.Add(CilOpCodes.Cgt_Un);
                        instructions.Add(CilOpCodes.Ldc_I4_0);
                        instructions.Add(CilOpCodes.Ceq);
                        break;

                    // a != b  ==  (a == b) == 0
                    case OpCode.CheckNotEqual:
                        instructions.Add(CilOpCodes.Ceq);
                        instructions.Add(CilOpCodes.Ldc_I4_0);
                        instructions.Add(CilOpCodes.Ceq);
                        break;
                    // a >= b  ==  !(a < b)
                    case OpCode.CheckGreaterOrEqual:
                        instructions.Add(IsFloatingComparison(instruction) ? CilOpCodes.Clt_Un : CilOpCodes.Clt);
                        instructions.Add(CilOpCodes.Ldc_I4_0);
                        instructions.Add(CilOpCodes.Ceq);
                        break;
                    // a <= b  ==  !(a > b)
                    case OpCode.CheckLessOrEqual:
                        instructions.Add(IsFloatingComparison(instruction) ? CilOpCodes.Cgt_Un : CilOpCodes.Cgt);
                        instructions.Add(CilOpCodes.Ldc_I4_0);
                        instructions.Add(CilOpCodes.Ceq);
                        break;

                    case OpCode.Add: instructions.Add(CilOpCodes.Add); break;
                    case OpCode.Subtract: instructions.Add(CilOpCodes.Sub); break;
                    case OpCode.Multiply: instructions.Add(CilOpCodes.Mul); break;
                    case OpCode.Divide:
                        if (instruction.IntegerArithmeticWidth is 32 or 64)
                            Analysis.SignedDivisionEmission.Emit(method, instruction.IntegerArithmeticWidth == 64);
                        else instructions.Add(CilOpCodes.Div);
                        break;
                    case OpCode.DivideUnsigned:
                        // The zero branch joins div.un after operand conversions. A narrow local
                        // may now be I8 (or a wide local I4), so its original type is insufficient.
                        Analysis.UnsignedDivisionEmission.Emit(instructions,
                            integerConversion.Left is { } divisionInputConversion
                                ? divisionInputConversion.Code is CilCode.Conv_I8 or CilCode.Conv_U8
                                : Analysis.IntegerOperandConversion.Width(instruction.Operands[1]) == 64);
                        break;
                    case OpCode.Modulo: instructions.Add(CilOpCodes.Rem); break;

                    case OpCode.ShiftLeft: instructions.Add(CilOpCodes.Shl); break;
                    case OpCode.ShiftRight: instructions.Add(CilOpCodes.Shr); break;
                    case OpCode.ShiftRightUnsigned: instructions.Add(CilOpCodes.Shr_Un); break;

                    case OpCode.And: instructions.Add(CilOpCodes.And); break;
                    case OpCode.Or: instructions.Add(CilOpCodes.Or); break;
                    case OpCode.Xor: instructions.Add(CilOpCodes.Xor); break;
                }

                if (integerConversion.Result is { } resultConversion)
                    instructions.Add(resultConversion);
                // Managed-pointer arithmetic still produces a managed pointer. A native
                // destination needs an explicit stack-category conversion before stloc.
                var nativeAddressResult = DestinationType(instruction.Operands[0]);
                if (IsNativePointerType(nativeAddressResult)
                    && Analysis.Inference.PointerArithmeticInferrer.TryGetPointerOperand(instruction, nativeAddressResult!.AppContext.Binary.PointerSizeBytes, out var managedAddress)
                    && ProducesManagedAddress(managedAddress))
                    instructions.Add(CilOpCodes.Conv_U);
                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.Not:
            case OpCode.Negate:
                LoadOperand(instruction.Operands[1], method, locals, writeLine, NativeFloatingOperandType(instruction));

                if (instruction.OpCode == OpCode.Negate)
                    instructions.Add(CilOpCodes.Neg);
                else
                {
                    // Not is logical (a flag or comparison result); bitwise complements reach here as Xor with -1
                    instructions.Add(CilOpCodes.Ldc_I4_0);
                    instructions.Add(CilOpCodes.Ceq);
                }

                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            default:
                instructions.Add(CilOpCodes.Ldstr, Diagnostic(instruction, context, $"Unknown instruction: {instruction}"));
                instructions.Add(CilOpCodes.Call, writeLine);
                break;
        }

        return instructions.ToList().GetRange(startIndex, instructions.Count - startIndex); // Return added IL
    }
    
    // LSDA lists call-site extents, not a convex hull of a source try. Setup outside
    // those extents may enter our region only when lowering introduced no new throw.
    private static bool NonThrowingCatchSetup(CilInstruction instruction) => instruction.OpCode.Code is
        CilCode.Nop or CilCode.Ret or CilCode.Br or CilCode.Br_S or CilCode.Brtrue or CilCode.Brtrue_S
        or CilCode.Brfalse or CilCode.Brfalse_S or CilCode.Switch
        or CilCode.Ldloc or CilCode.Ldloc_S or CilCode.Ldloc_0 or CilCode.Ldloc_1 or CilCode.Ldloc_2 or CilCode.Ldloc_3
        or CilCode.Stloc or CilCode.Stloc_S or CilCode.Stloc_0 or CilCode.Stloc_1 or CilCode.Stloc_2 or CilCode.Stloc_3
        or CilCode.Ldarg or CilCode.Ldarg_S or CilCode.Ldarg_0 or CilCode.Ldarg_1 or CilCode.Ldarg_2 or CilCode.Ldarg_3
        or CilCode.Ldnull or CilCode.Ldc_I4 or CilCode.Ldc_I4_S or CilCode.Ldc_I4_M1 or CilCode.Ldc_I4_0
        or CilCode.Ldc_I4_1 or CilCode.Ldc_I4_2 or CilCode.Ldc_I4_3 or CilCode.Ldc_I4_4 or CilCode.Ldc_I4_5
        or CilCode.Ldc_I4_6 or CilCode.Ldc_I4_7 or CilCode.Ldc_I4_8 or CilCode.Ldc_I8 or CilCode.Ldc_R4 or CilCode.Ldc_R8
        or CilCode.Ceq or CilCode.Cgt or CilCode.Cgt_Un or CilCode.Clt or CilCode.Clt_Un
        or CilCode.Pop or CilCode.Dup;

    private static bool IsFloatingComparison(Instruction instruction) => instruction.Operands.Skip(1).Any(operand => operand switch
    {
        FloatLiteral or DoubleLiteral => true,
        LocalVariable { Type.FullName: "System.Single" or "System.Double" } => true,
        FieldReference { Field.FieldType.FullName: "System.Single" or "System.Double" } => true,
        ArrayAccess { Array.Type: SzArrayTypeAnalysisContext { ElementType.FullName: "System.Single" or "System.Double" } } => true,
        _ => false
    });

    private static bool TryEmitManagedNullComparison(Instruction instruction, MethodDefinition method,
        EmissionLocals locals, IMethodDescriptor writeLine)
    {
        var value = instruction.Operands[1]; var zero = instruction.Operands[2];
        if (value is Immediate { Value: 0 }) (value, zero) = (zero, value);
        if (zero is not Immediate { Value: 0 } || DestinationType(value) is not { IsValueType: false } type
            || type is ByRefTypeAnalysisContext or PointerTypeAnalysisContext or GenericParameterTypeAnalysisContext) return false;
        var instructions = method.CilMethodBody!.Instructions;
        LoadOperand(value, method, locals, writeLine, type);
        instructions.Add(CilOpCodes.Ldnull);
        instructions.Add(CilOpCodes.Ceq);
        if (instruction.OpCode == OpCode.CheckNotEqual)
        {
            instructions.Add(CilOpCodes.Ldc_I4_0);
            instructions.Add(CilOpCodes.Ceq);
        }
        StoreToOperand(instruction.Operands[0], method, locals, writeLine);
        return true;
    }

    private static TypeAnalysisContext? NativeFloatingOperandType(Instruction instruction)
    {
        var type = DestinationType(instruction.Operands[0]);
        // Native FP operands may still be represented by integer bits (FMOV from a GP register).
        // Load their representation as FP before the operation, including unary FNEG of zero.
        return instruction.FloatingArithmeticWidth == 32 && type?.FullName == "System.Single"
            || instruction.FloatingArithmeticWidth == 64 && type?.FullName == "System.Double" ? type : null;
    }

    private static CilOpCode? FloatArithmeticConversion(Instruction instruction)
    {
        if (instruction.OpCode is not (OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.Divide or OpCode.Modulo))
            return null;

        return (instruction.Operands[0] as LocalVariable)?.Type?.FullName switch
        {
            "System.Single" => CilOpCodes.Conv_R4,
            "System.Double" => CilOpCodes.Conv_R8,
            _ => null,
        };
    }

    private static void LoadOperand(IOperand operand, MethodDefinition method,
        EmissionLocals locals, IMethodDescriptor writeLine,
        TypeAnalysisContext? expectedType = null)
    {
        var instructions = method.CilMethodBody!.Instructions;

        var module = method.DeclaringModule!;

        if (expectedType is GenericParameterTypeAnalysisContext && IsZeroConstant(operand))
        {
            PushDefaultOf(expectedType, method);
            return;
        }

        // A null reference reaches us as an integer zero, which would otherwise be emitted as a literal 0
        // and read back as a cast from a number.
        // a zero handed to a struct parameter/field is default(T): the register held a zeroed Vector2, not an int
        if (expectedType is { IsValueType: true } zeroedStruct && !IsPrimitiveOrEnum(zeroedStruct) && zeroedStruct is not (GenericParameterTypeAnalysisContext or ByRefTypeAnalysisContext or PointerTypeAnalysisContext) && IsZeroConstant(operand))
        {
            PushDefaultOf(zeroedStruct, method);
            return;
        }

        if (expectedType is { IsValueType: false } && IsZeroConstant(operand))
        {
            instructions.Add(CilOpCodes.Ldnull);
            return;
        }

        if (Analysis.TypeHandleEmission.TryEmit(operand, expectedType, instructions))
            return;

        if (Analysis.PackedStructValueEmission.TryEmit(operand, DestinationType(operand), expectedType, method,
            () => LoadOperand(operand, method, locals, writeLine)))
            return;

        switch (operand)
        {
            case RuntimeTypeSize size:
                instructions.Add(CilOpCodes.Sizeof, size.Type.ToTypeSignature().ToTypeDefOrRef());
                break;
            // an integer immediate where a float is expected is the float's bit pattern (mov w8, #0x44B00000; fmov s0, w8)
            case Immediate bits when expectedType?.FullName == "System.Single":
                instructions.Add(CilOpCodes.Ldc_R4, System.BitConverter.Int32BitsToSingle(unchecked((int)bits.Value)));
                break;
            case Immediate bits when expectedType?.FullName == "System.Double":
                instructions.Add(CilOpCodes.Ldc_R8, System.BitConverter.Int64BitsToDouble(bits.Value));
                break;
            // UInt32 constants retain their nonnegative mathematical value in ISIL, but the CLI
            // represents both Int32 and UInt32 with an I4 stack value, including the high-bit cases.
            case Immediate unsigned when expectedType?.FullName == "System.UInt32":
                instructions.Add(CilOpCodes.Ldc_I4, unchecked((int)unsigned.Value));
                break;
            // a 64-bit or native-int slot takes a 64-bit constant, whatever its magnitude
            case Immediate wide when expectedType?.FullName is "System.Int64" or "System.UInt64":
                instructions.Add(CilOpCodes.Ldc_I8, wide.Value);
                break;
            case Immediate native when expectedType?.FullName is "System.IntPtr" or "System.UIntPtr" || expectedType is PointerTypeAnalysisContext:
                if (native.Value is >= int.MinValue and <= int.MaxValue)
                    instructions.Add(CilOpCodes.Ldc_I4, (int)native.Value);
                else
                    instructions.Add(CilOpCodes.Ldc_I8, native.Value);
                instructions.Add(CilOpCodes.Conv_I);
                break;
            case Immediate { Value: >= int.MinValue and <= int.MaxValue } immediate:
                instructions.Add(CilOpCodes.Ldc_I4, (int)immediate.Value);
                break;
            case Immediate immediate:
                instructions.Add(CilOpCodes.Ldc_I8, immediate.Value);
                break;
            case FloatLiteral f:
                instructions.Add(CilOpCodes.Ldc_R4, f.Value);
                break;
            case DoubleLiteral d:
                instructions.Add(CilOpCodes.Ldc_R8, d.Value);
                break;
            case StringLiteral s:
                instructions.Add(CilOpCodes.Ldstr, s.Value);
                break;
            case LocalVariable local:
                LoadLocal(local, method, locals);
                break;
            case ArrayLength arrayLength:
                LoadLocal(arrayLength.Array, method, locals);
                instructions.Add(CilOpCodes.Ldlen);
                instructions.Add(CilOpCodes.Conv_I4);
                break;
            case AddressOf { Target: FieldReference addressedField }:
                // the address of a field: ldflda on its owner (ldsflda for a static)
                if (addressedField.Field.IsStatic)
                    instructions.Add(CilOpCodes.Ldsflda, addressedField.Field.ToFieldDescriptor());
                else
                {
                    LoadFieldOwner(addressedField.Local, method, locals);
                    instructions.Add(CilOpCodes.Ldflda, addressedField.Field.ToFieldDescriptor());
                }
                break;

            case AddressOf { Target: LocalVariable addressed }:
                LoadLocalAddress(addressed, method, locals);
                break;
            case AddressOf { Target: ArrayAccess elementAddress }:
                LoadLocal(elementAddress.Array, method, locals);
                LoadOperand(elementAddress.Index, method, locals, writeLine);
                instructions.Add(CilOpCodes.Ldelema,
                    ((SzArrayTypeAnalysisContext)elementAddress.Array.Type!).ElementType.ToTypeSignature().ToTypeDefOrRef());
                break;
            case ArrayAccess arrayAccess:
                LoadLocal(arrayAccess.Array, method, locals);
                LoadOperand(arrayAccess.Index, method, locals, writeLine);
                instructions.Add(CilOpCodes.Ldelem,
                    ((SzArrayTypeAnalysisContext)arrayAccess.Array.Type!).ElementType.ToTypeSignature().ToTypeDefOrRef());
                break;
            case FieldReference field:
                if (field.Field.IsStatic)
                {
                    instructions.Add(CilOpCodes.Ldsfld, field.Field.ToFieldDescriptor());
                    break;
                }
                if (IsPrimitiveValueField(field))
                {
                    LoadLocal(field.Local, method, locals);
                    instructions.Add(CilOpCodes.Ldobj, field.Field.DeclaringType!.ToTypeSignature().ToTypeDefOrRef());
                    break;
                }

                LoadFieldOwner(field.Local, method, locals);
                instructions.Add(CilOpCodes.Ldfld, field.Field.ToFieldDescriptor());
                break;
            case MemoryOperand memory:
                if (memory.Index == null && memory.Addend == 0 && memory.Scale == 0
                    && memory.Base is LocalVariable local2)
                {
                    LoadLocal(local2, method, locals);

                    // A load through a managed pointer (byref) dereferences it to yield the referent.
                    if (local2.Type is ByRefTypeAnalysisContext { ElementType: { } referent })
                        instructions.Add(referent.IsValueType
                            ? new CilInstruction(CilOpCodes.Ldobj, referent.ToTypeSignature().ToTypeDefOrRef())
                            : new CilInstruction(CilOpCodes.Ldind_Ref));
                    else if (local2 is { IsThis: true, Type: { IsValueType: true } receiverType }
                             && Analysis.Inference.ReferenceTypeConstraints.Same(receiverType, expectedType))
                        instructions.Add(CilOpCodes.Ldobj, receiverType.ToTypeSignature().ToTypeDefOrRef());
                    break;
                }
                // [p + k] through a managed pointer / unmanaged pointer local is the value of the expected type at that
                // offset (a span reference read by a serializer, a pointer into a struct); the offset is pointer
                // arithmetic on the reference, and the width is the consumer's type
                if (memory.Index == null && memory.Scale == 0 && memory.Base is LocalVariable { Type: ByRefTypeAnalysisContext or PointerTypeAnalysisContext } pointerBase
                    && expectedType is not (null or GenericParameterTypeAnalysisContext))
                {
                    LoadLocal(pointerBase, method, locals);
                    if (memory.Addend != 0)
                    {
                        instructions.Add(CilOpCodes.Ldc_I4, (int)memory.Addend);
                        instructions.Add(CilOpCodes.Add);
                    }
                    instructions.Add(expectedType.IsValueType
                        ? new CilInstruction(CilOpCodes.Ldobj, expectedType.ToTypeSignature().ToTypeDefOrRef())
                        : new CilInstruction(CilOpCodes.Ldind_Ref));
                    break;
                }
                instructions.Add(CilOpCodes.Ldstr, Diagnostic("Unmanaged memory load: " + operand));
                instructions.Add(CilOpCodes.Call, writeLine);
                instructions.Add(CilOpCodes.Ldc_I4_0);
                instructions.Add(CilOpCodes.Conv_I);
                break;
            case RuntimeMethodInfoAnalysisContext runtimeMethod:
                // A delegate constructor takes its target as a native pointer, which is exactly ldftn.
                if (expectedType?.FullName == "System.IntPtr")
                {
                    instructions.Add(CilOpCodes.Ldftn, runtimeMethod.RepresentedMethod.ToMethodDescriptor());
                    break;
                }

                //Not fully implemented, these basically shouldn't actually ever exist in the final IL.
                instructions.Add(CilOpCodes.Ldc_I4_0);
                instructions.Add(CilOpCodes.Conv_I);
                break;
            case RuntimeFieldInfoAnalysisContext runtimeField:
                // fieldof(F), e.g. the handle InitializeArray takes.
                if (expectedType?.FullName == "System.RuntimeFieldHandle")
                {
                    instructions.Add(CilOpCodes.Ldtoken, runtimeField.RepresentedField.ToFieldDescriptor());
                    break;
                }

                instructions.Add(CilOpCodes.Ldc_I4_0);
                instructions.Add(CilOpCodes.Conv_I);
                break;
            case RuntimeClassTypeAnalysisContext or RgctxTableTypeAnalysisContext
                or MethodRgctxTableTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext:
                instructions.Add(CilOpCodes.Ldc_I4_0);
                instructions.Add(CilOpCodes.Conv_I);
                break;
            case TypeAnalysisContext type:
                //typeof(T)
                var corLibScope = module.CorLibTypeFactory.CorLibScope;
                var typeFromHandle = corLibScope
                    .CreateTypeReference("System", "Type")
                    .CreateMemberReference("GetTypeFromHandle", MethodSignature.CreateStatic(
                        corLibScope.CreateTypeReference("System", "Type").ToTypeSignature(false),
                        [corLibScope.CreateTypeReference("System", "RuntimeTypeHandle").ToTypeSignature(true)]));

                instructions.Add(CilOpCodes.Ldtoken, type.ToTypeSignature().ToTypeDefOrRef());
                instructions.Add(CilOpCodes.Call, typeFromHandle);
                break;
            default:
                instructions.Add(CilOpCodes.Ldstr, Diagnostic("Unknown operand: " + operand));
                instructions.Add(CilOpCodes.Call, writeLine);
                instructions.Add(CilOpCodes.Ldnull);
                break;
        }
        // Keep addresses as managed references for ref consumers and for the native
        // call pinning path (which loads without an expected type). Convert only at
        // an explicit native-pointer boundary; this is not a lifetime/pinning proof.
        if (IsNativePointerType(expectedType) && ProducesManagedAddress(operand))
            instructions.Add(CilOpCodes.Conv_U);
        if (Analysis.IntegerOperandConversion.ForNarrowConsumer(operand, expectedType) is { } narrowing)
            instructions.Add(narrowing);
        else if (Analysis.IntegerOperandConversion.ForWideConsumer(operand, expectedType) is { } widening)
            instructions.Add(widening);
        Analysis.ScalarBitcastEmission.TryEmit(method, DestinationType(operand), expectedType);
    }
    
    private static bool TryEmitExactTypeComparison(Instruction instruction, MethodDefinition method,
        EmissionLocals locals, IMethodDescriptor writeLine)
    {
        var left = instruction.Operands[1];
        var right = instruction.Operands[2];

        IOperand typeOperand;
        LocalVariable objLocal;

        if (left is TypeAnalysisContext && IsKlassPointerLoad(right, out var rightLocal))
            (typeOperand, objLocal) = (left, rightLocal);
        else if (right is TypeAnalysisContext && IsKlassPointerLoad(left, out var leftLocal))
            (typeOperand, objLocal) = (right, leftLocal);
        else
            return false;

        var module = method.DeclaringModule!;
        var instructions = method.CilMethodBody!.Instructions;

        var getType = module.CorLibTypeFactory.CorLibScope
            .CreateTypeReference("System", "Object")
            .CreateMemberReference("GetType", MethodSignature.CreateInstance(
                module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "Type").ToTypeSignature(false)));

        LoadLocal(objLocal, method, locals);
        instructions.Add(CilOpCodes.Callvirt, getType);
        LoadOperand(typeOperand, method, locals, writeLine); // emits typeof(T)
        instructions.Add(CilOpCodes.Ceq);

        if (instruction.OpCode == OpCode.CheckNotEqual)
        {
            instructions.Add(CilOpCodes.Ldc_I4_0);
            instructions.Add(CilOpCodes.Ceq);
        }

        StoreToOperand(instruction.Operands[0], method, locals, writeLine);
        return true;
    }
    
    private static bool IsKlassPointerLoad(IOperand operand, out LocalVariable local)
    {
        if (operand is MemoryOperand { Index: null, Addend: 0, Scale: 0, Base: LocalVariable { Type.IsValueType: false } baseLocal })
        {
            local = baseLocal;
            return true;
        }

        local = null!;
        return false;
    }

    private static void PushDefaultOf(TypeAnalysisContext type, MethodDefinition method)
    {
        var instructions = method.CilMethodBody!.Instructions;
        if (type is GenericParameterTypeAnalysisContext)
        {
            var genericDefault = new CilLocalVariable(type.ToTypeSignature());
            method.CilMethodBody.LocalVariables.Add(genericDefault);
            instructions.Add(CilOpCodes.Ldloca, genericDefault);
            instructions.Add(CilOpCodes.Initobj, type.ToTypeSignature().ToTypeDefOrRef());
            instructions.Add(CilOpCodes.Ldloc, genericDefault);
            return;
        }
        if (!type.IsValueType)
        {
            instructions.Add(CilOpCodes.Ldnull);
            return;
        }

        // a struct's default is default(T) through a scratch local; only a primitive is a literal 0
        if (!IsPrimitiveOrEnum(type) && type is not (GenericParameterTypeAnalysisContext or ByRefTypeAnalysisContext or PointerTypeAnalysisContext))
        {
            var scratch = new CilLocalVariable(type.ToTypeSignature());
            method.CilMethodBody.LocalVariables.Add(scratch);
            instructions.Add(CilOpCodes.Ldloca, scratch);
            instructions.Add(CilOpCodes.Initobj, type.ToTypeSignature().ToTypeDefOrRef());
            instructions.Add(CilOpCodes.Ldloc, scratch);
            return;
        }

        switch (type.FullName)
        {
            case "System.Single": instructions.Add(CilOpCodes.Ldc_R4, 0f); break;
            case "System.Double": instructions.Add(CilOpCodes.Ldc_R8, 0d); break;
            case "System.Int64" or "System.UInt64": instructions.Add(CilOpCodes.Ldc_I8, 0L); break;
            default: instructions.Add(CilOpCodes.Ldc_I4_0); break;
        }
    }

    private static bool IsBoolean(IOperand operand, MethodAnalysisContext context) =>
        operand is LocalVariable { Type: { } type } && type == context.AppContext.SystemTypes.SystemBooleanType;

    private static bool IsZeroConstant(IOperand operand) => operand is Immediate { Value: 0 };
    
    private static TypeAnalysisContext? ReceiverValueType(IOperand receiver)
    {
        var type = receiver switch
        {
            LocalVariable { Type: ByRefTypeAnalysisContext byref } => byref.ElementType,
            AddressOf address => DestinationType(address.Target),
            LocalVariable local => local.Type,
            FieldReference field => field.Field.FieldType,
            ArrayAccess { Array.Type: SzArrayTypeAnalysisContext array } => array.ElementType,
            _ => null,
        };
        return type is GenericParameterTypeAnalysisContext || type is { IsValueType: true } and not WrappedTypeAnalysisContext
            ? type : null;
    }

    // A receiver operand that cannot be an instance of the callee's class: a klass/metadata handle, or a value whose
    // static type is unrelated (an array, a string...). With link-time dead-argument elimination the compiler leaves
    // whatever was in x0 when the callee ignores its this.
    private static bool IsForeignReceiver(IOperand operand, TypeAnalysisContext? declaring)
    {
        switch (operand)
        {
            case RuntimeClassTypeAnalysisContext or TypeAnalysisContext:
                return true;
            case LocalVariable { Type: RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext }:
                return true;
            case LocalVariable { Type: { } staticType } when declaring != null:
                // An interface/erased generic type can be implemented by the runtime value;
                // absence of a recorded relationship is not proof of incompatibility.
                if (declaring.IsInterface || staticType is GenericParameterTypeAnalysisContext) return false;
                if (staticType.IsValueType || staticType is SzArrayTypeAnalysisContext or ArrayTypeAnalysisContext || staticType.FullName == "System.String")
                    return !DerivesFrom(declaring, staticType) && !DerivesFrom(staticType, declaring);
                return false;
            default:
                return false;
        }
    }

    private static bool DerivesFrom(TypeAnalysisContext type, TypeAnalysisContext ancestor)
    {
        var visited = new HashSet<TypeAnalysisContext>();
        var pending = new Stack<TypeAnalysisContext>();
        pending.Push(type);
        while (pending.Count != 0)
        {
            var current = pending.Pop();
            if (!visited.Add(current)) continue;
            if (current.FullName == ancestor.FullName) return true;
            if (current.BaseType != null) pending.Push(current.BaseType);
            foreach (var implemented in current.InterfaceContexts) pending.Push(implemented);
        }
        return false;
    }

    private static bool IsPrimitiveOrEnum(TypeAnalysisContext type) =>
        type.IsEnumType || type.FullName is "System.Boolean" or "System.Char" or "System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16"
            or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr" or "System.Single" or "System.Double";

    private static TypeAnalysisContext? DestinationType(IOperand destination) =>
        destination switch
        {
            LocalVariable local => local.Type,
            FieldReference field => field.Field.FieldType,
            ArrayAccess { Array.Type: SzArrayTypeAnalysisContext array } => array.ElementType,
            RuntimeTypeSize size => size.Type.AppContext.SystemTypes.SystemUInt32Type,
            _ => null
        };

    private static bool IsNativePointerType(TypeAnalysisContext? type)
        => type is PointerTypeAnalysisContext || type?.FullName is "System.IntPtr" or "System.UIntPtr";

    private static bool ProducesManagedAddress(IOperand operand)
        => operand is AddressOf { Target: LocalVariable or FieldReference or ArrayAccess }
            or LocalVariable { IsThis: true, Type.IsValueType: true }
            || DestinationType(operand) is ByRefTypeAnalysisContext;

    // The instance a field is accessed on: an object reference, or for a struct local its address (stfld/ldfld on a
    // value type need a managed pointer to write through and to avoid copying the struct)
    // the m_value member of a primitive struct (Int64.m_value) reached through a reference is the value itself: *ref
    private static bool IsPrimitiveValueField(FieldReference field) =>
        !field.Field.IsStatic && field.Field.Name == "m_value" && field.Field.DeclaringType is { } declaring
        && declaring.FullName is "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" or "System.Int16" or "System.UInt16" or "System.Byte" or "System.SByte"
            or "System.Single" or "System.Double" or "System.Boolean" or "System.Char" or "System.IntPtr" or "System.UIntPtr"
        && field.Local is { Type: ByRefTypeAnalysisContext or PointerTypeAnalysisContext };

    private static void LoadLocalAddress(LocalVariable local, MethodDefinition method, EmissionLocals locals)
    {
        var instructions = method.CilMethodBody!.Instructions;
        // Value-type instance methods already receive this as a managed pointer.
        if (local.IsThis && local.Type?.IsValueType == true)
        {
            instructions.Add(CilOpCodes.Ldarg_0);
            return;
        }
        var parameter = local.IsThis ? method.Parameters.ThisParameter : locals.Parameters.GetValueOrDefault(local);
        if (parameter != null) instructions.Add(CilOpCodes.Ldarga, parameter);
        else instructions.Add(CilOpCodes.Ldloca, locals[local]);
    }

    private static void LoadFieldOwner(LocalVariable local, MethodDefinition method, EmissionLocals locals)
    {
        if (local.Type is not { IsValueType: true } || local.IsThis)
        {
            LoadLocal(local, method, locals);
            return;
        }

        var instructions = method.CilMethodBody!.Instructions;
        var parameter = locals.Parameters.GetValueOrDefault(local);

        if (parameter != null)
            instructions.Add(CilOpCodes.Ldarga, parameter);
        else if (locals.TryGetValue(local, out var cilLocal))
            instructions.Add(CilOpCodes.Ldloca, cilLocal);
        else
            LoadLocal(local, method, locals);
    }

    private static void LoadLocal(LocalVariable local, MethodDefinition method, EmissionLocals locals)
    {
        var instructions = method.CilMethodBody!.Instructions;

        if (local.IsThis)
        {
            instructions.Add(CilOpCodes.Ldarg_0);
            return;
        }

        var parameter = locals.Parameters.GetValueOrDefault(local);

        if (parameter != null)
            instructions.Add(CilOpCodes.Ldarg, parameter);
        else
            instructions.Add(CilOpCodes.Ldloc, locals[local]);
    }

    /// <summary>
    /// Mirror of <see cref="LoadLocal"/>: a value written to a parameter (or <c>this</c>) goes to the
    /// argument slot the loads read from, everything else to its IL local.
    /// </summary>
    private static void StoreLocal(LocalVariable local, MethodDefinition method, EmissionLocals locals)
    {
        var instructions = method.CilMethodBody!.Instructions;

        if (local.IsThis)
        {
            instructions.Add(CilOpCodes.Starg, method.Parameters.ThisParameter!);
            return;
        }

        var parameter = locals.Parameters.GetValueOrDefault(local);

        if (parameter != null)
            instructions.Add(CilOpCodes.Starg, parameter);
        else
            instructions.Add(CilOpCodes.Stloc, locals[local]);
    }

    private static void StoreToOperand(IOperand operand, MethodDefinition method,
        EmissionLocals locals, IMethodDescriptor writeLine, TypeAnalysisContext? valueType = null)
    {
        var instructions = method.CilMethodBody!.Instructions;

        switch (operand)
        {
            case LocalVariable local:
                StoreLocal(local, method, locals);
                break;

            case FieldReference field:
                var fieldDescriptor = field.Field.ToFieldDescriptor();

                if (field.Field.IsStatic)
                {
                    instructions.Add(CilOpCodes.Stsfld, fieldDescriptor);
                    break;
                }

                // stfld wants the object underneath the value, but the value is already on the stack, so
                // park it in a temporary while we load the object.
                var scratch = new CilLocalVariable(fieldDescriptor.Signature!.FieldType);
                method.CilMethodBody!.LocalVariables.Add(scratch);

                instructions.Add(CilOpCodes.Stloc, scratch);
                LoadFieldOwner(field.Local, method, locals);
                instructions.Add(CilOpCodes.Ldloc, scratch);
                instructions.Add(CilOpCodes.Stfld, fieldDescriptor);
                break;

            case ArrayAccess arrayAccess:
                // stelem needs array and index before the value, so the same trick as stfld
                var elementType = ((SzArrayTypeAnalysisContext)arrayAccess.Array.Type!).ElementType;
                var elementScratch = new CilLocalVariable(elementType.ToTypeSignature());
                method.CilMethodBody!.LocalVariables.Add(elementScratch);

                instructions.Add(CilOpCodes.Stloc, elementScratch);
                LoadLocal(arrayAccess.Array, method, locals);
                LoadOperand(arrayAccess.Index, method, locals, writeLine);
                instructions.Add(CilOpCodes.Ldloc, elementScratch);
                instructions.Add(CilOpCodes.Stelem, elementType.ToTypeSignature().ToTypeDefOrRef());
                break;

            case MemoryOperand memory:
                // [p + k] = v through a managed pointer / unmanaged pointer local: stobj at that offset, the value's own
                // type giving the width (stobj wants the address first, so the value takes a scratch local like stelem)
                if (memory.Index == null && memory.Scale == 0 && memory.Base is LocalVariable { Type: ByRefTypeAnalysisContext or PointerTypeAnalysisContext } pointerBase
                    && valueType is not (null or GenericParameterTypeAnalysisContext))
                {
                    Analysis.MemoryStoreAudit.Report(_loweringContext, _loweringInstruction, memory, valueType, "typed-indirect");
                    var storedScratch = new CilLocalVariable(valueType.ToTypeSignature());
                    method.CilMethodBody!.LocalVariables.Add(storedScratch);
                    instructions.Add(CilOpCodes.Stloc, storedScratch);
                    LoadLocal(pointerBase, method, locals);
                    if (memory.Addend != 0)
                    {
                        instructions.Add(CilOpCodes.Ldc_I4, (int)memory.Addend);
                        instructions.Add(CilOpCodes.Add);
                    }
                    instructions.Add(CilOpCodes.Ldloc, storedScratch);
                    instructions.Add(valueType.IsValueType
                        ? new CilInstruction(CilOpCodes.Stobj, valueType.ToTypeSignature().ToTypeDefOrRef())
                        : new CilInstruction(CilOpCodes.Stind_Ref));
                    break;
                }
                if (memory.Index == null && memory.Addend == 0 && memory.Scale == 0
                    && memory.Base is LocalVariable local2)
                {
                    Analysis.MemoryStoreAudit.Report(_loweringContext, _loweringInstruction, memory, valueType, "local-substitution");
                    // Can pointer assignments just be ignored because it's C#? (Move [local], 123)
                    StoreLocal(local2, method, locals);
                    break;
                }
                Analysis.MemoryStoreAudit.Report(_loweringContext, _loweringInstruction, memory, valueType, "discarded");
                instructions.Add(CilOpCodes.Pop);
                instructions.Add(CilOpCodes.Ldstr, Diagnostic("Unmanaged memory store: " + memory));
                instructions.Add(CilOpCodes.Call, writeLine);
                break;

            default:
                instructions.Add(CilOpCodes.Ldstr, Diagnostic($"Store into unknown operand: {operand}"));
                instructions.Add(CilOpCodes.Call, writeLine);
                instructions.Add(CilOpCodes.Pop);
                break;
        }
    }
}
