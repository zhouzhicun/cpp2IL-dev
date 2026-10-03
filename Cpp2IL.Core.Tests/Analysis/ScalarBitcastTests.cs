using System;
using System.IO;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Cpp2IL.Core.Analysis;

namespace Cpp2IL.Core.Tests.Analysis;

public class ScalarBitcastTests
{
    [TestCase(false, false)] [TestCase(false, true)]
    [TestCase(true, false)] [TestCase(true, true)]
    public void EqualWidthIntegerFloatCopyPreservesAllBitsOnClr(bool wide, bool toInteger)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var types = app.SystemTypes;
        var integerType = wide ? types.SystemUInt64Type : types.SystemUInt32Type;
        var floatType = wide ? types.SystemDoubleType : types.SystemSingleType;
        var source = toInteger ? floatType : integerType;
        var target = toInteger ? integerType : floatType;
        var assembly = new AssemblyDefinition("CopyBits" + Guid.NewGuid().ToString("N"), new Version(1, 0));
        var module = new ModuleDefinition("bits.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Bits", TypeAttributes.Public | TypeAttributes.Class) { BaseType = module.CorLibTypeFactory.Object.Type };
        module.TopLevelTypes.Add(owner);
        var integer = wide ? module.CorLibTypeFactory.UInt64 : module.CorLibTypeFactory.UInt32;
        var floating = wide ? module.CorLibTypeFactory.Double : module.CorLibTypeFactory.Single;
        var method = new MethodDefinition("Copy", MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(toInteger ? integer : floating, [toInteger ? floating : integer])) { CilMethodBody = new CilMethodBody() };
        owner.Methods.Add(method);
        var il = method.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldarg_0);
        Assert.That(ScalarBitcastEmission.TryEmit(method, source, target), Is.True);
        il.Add(CilOpCodes.Ret);
        using var stream = new MemoryStream();
        module.Write(stream);
        var loaded = System.Reflection.Assembly.Load(stream.ToArray()).GetType("Tests.Bits")!.GetMethod("Copy")!;
        var rng = new Random(8846);
        byte[] random = new byte[8];
        ulong[] edges = [0, ulong.MaxValue, 0x80000000, 0x8000000000000000, 0x7FC01234, 0x7FF8000000001234];
        for (var n = 0; n < 3000; n++)
        {
            rng.NextBytes(random);
            var bits = n < edges.Length ? edges[n] : BitConverter.ToUInt64(random);
            if (wide)
            {
                var got = toInteger ? loaded.CreateDelegate<Func<double, ulong>>()(BitConverter.Int64BitsToDouble(unchecked((long)bits)))
                    : unchecked((ulong)BitConverter.DoubleToInt64Bits(loaded.CreateDelegate<Func<ulong, double>>()(bits)));
                Assert.That(got, Is.EqualTo(bits));
            }
            else
            {
                var got = toInteger ? loaded.CreateDelegate<Func<float, uint>>()(BitConverter.Int32BitsToSingle(unchecked((int)bits)))
                    : unchecked((uint)BitConverter.SingleToInt32Bits(loaded.CreateDelegate<Func<uint, float>>()(unchecked((uint)bits))));
                Assert.That(got, Is.EqualTo(unchecked((uint)bits)));
            }
        }
        Assert.That(ScalarBitcastEmission.TryEmit(method, types.SystemObjectType, target), Is.False);
        Assert.That(ScalarBitcastEmission.TryEmit(method, source, source), Is.False);
        Assert.That(ScalarBitcastEmission.TryEmit(method, source, wide ? types.SystemSingleType : types.SystemDoubleType), Is.False);
    }
}
