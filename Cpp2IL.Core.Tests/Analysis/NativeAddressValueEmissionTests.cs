using System;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata.Ecma335;
using System.Text.RegularExpressions;
using AsmResolver.DotNet;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Metadata;

namespace Cpp2IL.Core.Tests.Analysis;

[NonParallelizable]
public class NativeAddressValueEmissionTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static LocalVariable L(string name, TypeAnalysisContext? type = null) => new(name, new(null, name), type);
    private InjectedTypeAnalysisContext Owner(bool valueType = false) => new(_app.Assemblies.First(), "Independent", "AddressValue" + Guid.NewGuid().ToString("N"),
        valueType ? _app.SystemTypes.SystemValueTypeType : _app.SystemTypes.SystemObjectType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
    private static void Body(MethodAnalysisContext method, params Instruction[] code)
    {
        for (var i = 0; i < code.Length; i++) code[i].Index = i;
        method.ControlFlowGraph = new(code.ToList()); method.AnalysisWarnings = [];
        method.Locals = code.SelectMany(i => i.Operands.SelectMany(OperandLocals.Read)).Concat(method.ParameterLocals).Distinct().ToList();
    }
    private static void Parameters(MethodAnalysisContext method) => method.ParameterLocals = method.Parameters.Select((p, i) =>
        new LocalVariable(p.ParameterName, new(null, "ARG" + i), p.ParameterType) { ParameterIndex = i }).ToList();

    // The general aggregate harness maps unmanaged-pointer contexts as ordinary named
    // types. Preserve their wrapper here so these tests exercise a real T* local signature.
    private (Type Type, MethodDefinition Method) Emit(MethodAnalysisContext method, AggregateExecutionHarness? harness = null)
    {
        harness ??= new(_app);
        var definition = harness.Method(method);
        TypeAnalysisContext Map(TypeAnalysisContext type) => type is PointerTypeAnalysisContext pointer
            ? new PointerTypeAnalysisContext(harness.Map(pointer.ElementType)) : harness.Map(type);
        foreach (var local in method.Locals.Concat(method.ParameterLocals).Distinct())
            if (local.Type != null) local.Type = Map(local.Type);
        IOperand MapOperand(IOperand operand) => operand switch
        {
            TypeAnalysisContext type => Map(type),
            AddressOf address => new AddressOf(MapOperand(address.Target)),
            ArrayAccess array => new ArrayAccess(array.Array, MapOperand(array.Index)),
            FieldReference field => new FieldReference(harness.Map(field.Field.DeclaringType).Fields.Single(f => f.Name == field.Field.Name), field.Local, field.Offset),
            MemoryOperand memory => new MemoryOperand(memory.Base == null ? null : MapOperand(memory.Base), memory.Index == null ? null : MapOperand(memory.Index), memory.Addend, memory.Scale),
            _ => operand
        };
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
            for (var i = 0; i < instruction.Operands.Count; i++) instruction.SetOperand(i, MapOperand(instruction.Operands[i]));
        if (!method.IsVoid) method.ReturnType = Map(method.ReturnType);
        IlGenerator.GenerateIl(method, definition);
        var module = definition.DeclaringModule!;
        foreach (var local in definition.CilMethodBody!.LocalVariables) local.VariableType = module.DefaultImporter.ImportTypeSignature(local.VariableType);
        Assert.That(method.AnalysisWarnings, Is.Empty);
        var assembly = new AssemblyDefinition("AddressValues" + Guid.NewGuid().ToString("N"), new Version(1, 0)); assembly.Modules.Add(module);
        using var bytes = new MemoryStream(); module.Write(bytes);
        return (Assembly.Load(bytes.ToArray()).GetType(definition.DeclaringType!.FullName)!, definition);
    }

    private static string[] DecompilerWarnings(MethodDefinition method)
    {
        var path = Path.Combine(Path.GetTempPath(), "native-address-" + Guid.NewGuid().ToString("N") + ".dll");
        try
        {
            method.DeclaringModule!.Write(path);
            // Writing a fresh module assigns rows in the image, without updating
            // the original in-memory MethodDefinition's nil token.
            var reloaded = ModuleDefinition.FromFile(path);
            var persisted = reloaded.GetAllTypes().Single(t => t.FullName == method.DeclaringType!.FullName)
                .Methods.Single(m => m.FullName == method.FullName);
            var resolver = new UniversalAssemblyResolver(path, false, null);
            resolver.AddSearchDirectory(Path.GetDirectoryName(typeof(object).Assembly.Location)!);
            var decompiler = new CSharpDecompiler(path, resolver, new DecompilerSettings());
            var tree = decompiler.Decompile(MetadataTokens.MethodDefinitionHandle(persisted.MetadataToken.ToInt32() & 0xFFFFFF));
            return tree.Descendants.OfType<Comment>().Select(c => c.Content).Where(c => Regex.IsMatch(c, @"\bIL_[0-9a-fA-F]+:")).ToArray();
        }
        finally { File.Delete(path); }
    }

    [TestCase("local", "intptr", false)] [TestCase("field", "intptr", false)] [TestCase("array", "intptr", false)]
    [TestCase("byref", "intptr", false)] [TestCase("local", "uintptr", false)] [TestCase("local", "pointer", false)]
    [TestCase("local", "intptr", true)] [TestCase("byref", "intptr", true)]
    [TestCase("local", "byref", false)] [TestCase("local", "byref", true)]
    public void ManagedAddressesHaveAnExplicitNativeBoundaryAndStillReadWriteTheirStorage(string storage, string target, bool directArithmetic)
    {
        var t = _app.SystemTypes; var owner = Owner(); var record = Owner(true);
        var field = record.InjectFieldContext("Value", t.SystemInt64Type, FieldAttributes.Public);
        TypeAnalysisContext inputType = storage switch
        {
            "field" => record, "array" => new SzArrayTypeAnalysisContext(t.SystemInt64Type),
            "byref" => new ByRefTypeAnalysisContext(t.SystemInt64Type), _ => t.SystemInt64Type
        };
        var method = owner.InjectMethodContext("Run", t.SystemInt64Type, MethodAttributes.Public | MethodAttributes.Static, inputType, t.SystemUInt32Type);
        Parameters(method); var input = method.ParameterLocals[0]; var replacement = method.ParameterLocals[1];
        var local = L("cell", t.SystemInt64Type); var returned = L("returned", t.SystemInt64Type);
        IOperand root = storage switch
        {
            "field" => new AddressOf(new FieldReference(field, input, -1)),
            "array" => new AddressOf(new ArrayAccess(input, new Immediate(1))),
            "byref" => input, _ => new AddressOf(local)
        };
        TypeAnalysisContext nativeType = target switch
        {
            "uintptr" => t.SystemUIntPtrType, "pointer" => new PointerTypeAnalysisContext(t.SystemInt64Type),
            "byref" => new ByRefTypeAnalysisContext(t.SystemInt64Type), _ => t.SystemIntPtrType
        };
        var address = L("address", nativeType); var alias = L("alias", nativeType); var advanced = L("advanced", nativeType);
        var code = new System.Collections.Generic.List<Instruction>();
        if (storage == "local") code.Add(new(-1, OpCode.Move, local, input));
        if (!directArithmetic)
        {
            code.Add(new(-1, OpCode.Move, address, root) { IntegerMoveWidth = 64 });
            code.Add(new(-1, OpCode.Move, alias, address) { IntegerMoveWidth = 64 });
        }
        code.Add(new(-1, OpCode.Add, advanced, directArithmetic ? root : alias, new Immediate(4)) { IntegerArithmeticWidth = 64 });
        code.Add(new(-1, OpCode.WriteMemory, t.SystemUInt32Type, new MemoryOperand(advanced), replacement)
            { NativeMemoryAccess = new(4, 32, false, false, false), MemoryAccessSize = 4 });
        code.Add(new(-1, OpCode.ReadMemory, returned, t.SystemInt64Type, new MemoryOperand(root))
            { NativeMemoryAccess = new(8, 64, false, false, false), MemoryAccessSize = 8 });
        code.Add(new(-1, OpCode.Return, returned)); Body(method, code.ToArray());
        var emitted = Emit(method); var body = emitted.Method.CilMethodBody!;
        // The displacement is an immediate, so its conversion is conv.i. Exactly one
        // conv.u marks Ref -> native; copies/arithmetic of an existing native local add none.
        var conversions = body.Instructions.Where(i => i.OpCode == CilOpCodes.Conv_U).ToArray();
        Assert.That(conversions.Length, Is.EqualTo(target == "byref" ? 0 : 1));
        if (directArithmetic && target != "byref")
            Assert.That(body.Instructions[body.Instructions.IndexOf(conversions[0]) - 1].OpCode, Is.EqualTo(CilOpCodes.Add));
        Assert.That(DecompilerWarnings(emitted.Method), Is.Empty);
        var run = emitted.Type.GetMethod("Run")!;
        foreach (var initial in new[] { 0L, -1L, unchecked((long)0x123456789ABCDEF0UL) })
            foreach (var word in new[] { 0u, 0x80000000u, uint.MaxValue })
            {
                var expected = BitConverter.IsLittleEndian
                    ? unchecked((long)(((ulong)word << 32) | ((ulong)initial & uint.MaxValue)))
                    : unchecked((long)(((ulong)initial & 0xFFFFFFFF00000000UL) | word));
                object value = initial;
                if (storage == "array") value = new long[] { 7, initial, 9 };
                else if (storage == "field")
                {
                    value = Activator.CreateInstance(run.GetParameters()[0].ParameterType)!;
                    value.GetType().GetField("Value")!.SetValue(value, initial);
                }
                object[] arguments = [value, word];
                Assert.That(run.Invoke(null, arguments), Is.EqualTo(expected));
                if (storage == "byref") Assert.That(arguments[0], Is.EqualTo(expected));
                if (storage == "array") Assert.That((long[])value, Is.EqualTo(new[] { 7L, expected, 9L }));
            }
    }

    [TestCase(OpCode.Add, true, 64)] [TestCase(OpCode.Subtract, true, 64)] [TestCase(OpCode.Add, false, 32)]
    public void InvalidOrTruncatedArithmeticIsNotReinterpretedAsANativeAddress(OpCode operation, bool twoPointers, int width)
    {
        var t = _app.SystemTypes; var owner = Owner(); var byref = new ByRefTypeAnalysisContext(t.SystemInt64Type);
        var method = owner.InjectMethodContext("Run", t.SystemIntPtrType, MethodAttributes.Public | MethodAttributes.Static, byref, byref);
        Parameters(method); var result = L("result", t.SystemIntPtrType);
        Body(method, new(-1, operation, result, method.ParameterLocals[0], twoPointers ? method.ParameterLocals[1] : new Immediate(4))
            { IntegerArithmeticWidth = width }, new(-1, OpCode.Return, result));
        var emitted = Emit(method);
        Assert.That(emitted.Method.CilMethodBody!.Instructions.Any(i => i.OpCode == CilOpCodes.Conv_U), Is.False);
        // Deliberately malformed bodies are inspected only. They must not be patched
        // into apparently valid pointer arithmetic or executed by this test.
    }

    [TestCase(false)] [TestCase(true)]
    public void RefArgumentsAndByRefCopiesRemainManagedReferences(bool copy)
    {
        var t = _app.SystemTypes; var owner = Owner(); var byref = new ByRefTypeAnalysisContext(t.SystemInt64Type);
        var method = owner.InjectMethodContext("Run", t.SystemInt64Type, MethodAttributes.Public | MethodAttributes.Static, byref, t.SystemInt64Type);
        var callee = owner.InjectMethodContext("Set", t.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static, byref, t.SystemInt64Type);
        Parameters(method); var input = method.ParameterLocals[0]; var value = method.ParameterLocals[1]; var reference = L("reference", byref); var result = L("result", t.SystemInt64Type);
        var code = new System.Collections.Generic.List<Instruction>();
        if (copy) code.Add(new(-1, OpCode.Move, reference, input) { IntegerMoveWidth = 64 });
        code.Add(new(-1, OpCode.CallVoid, callee, copy ? reference : input, value) { CallArgumentLayout = CallArgumentLayout.Signature });
        code.Add(new(-1, OpCode.ReadMemory, result, t.SystemInt64Type, new MemoryOperand(input))
            { NativeMemoryAccess = new(8, 64, false, false, false), MemoryAccessSize = 8 });
        code.Add(new(-1, OpCode.Return, result)); Body(method, code.ToArray());
        var harness = new AggregateExecutionHarness(_app); var setter = harness.Method(callee); setter.CilMethodBody = new();
        setter.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0); setter.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_1);
        setter.CilMethodBody.Instructions.Add(CilOpCodes.Stind_I8); setter.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var emitted = Emit(method, harness);
        Assert.That(emitted.Method.CilMethodBody!.Instructions.Any(i => i.OpCode == CilOpCodes.Conv_U || i.OpCode == CilOpCodes.Conv_I), Is.False);
        Assert.That(DecompilerWarnings(emitted.Method), Is.Empty);
        object[] arguments = [17L, long.MinValue];
        Assert.That(emitted.Type.GetMethod("Run")!.Invoke(null, arguments), Is.EqualTo(long.MinValue));
        Assert.That(arguments[0], Is.EqualTo(long.MinValue));
    }
}
