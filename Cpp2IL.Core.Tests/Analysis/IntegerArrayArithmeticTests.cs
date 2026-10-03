using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class IntegerArrayArithmeticTests
{
    [TestCase(false)]
    [TestCase(true)]
    public void InfersInlinedByteElementButRejectsReferenceArithmetic(bool referenceElement)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "ArrayArithmetic", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Test", app.SystemTypes.SystemInt32Type, MethodAttributes.Static);
        var array = new LocalVariable("array", new Register(null, "array"),
            new SzArrayTypeAnalysisContext(referenceElement ? app.SystemTypes.SystemObjectType : app.SystemTypes.SystemByteType));
        var result = new LocalVariable("result", new Register(null, "result"));
        var instruction = new Instruction(0, OpCode.Add, result, new ArrayAccess(array, new Immediate(0)), new Immediate(33));
        Assert.That(LocalVariables.PropagateIntegerArithmetic(instruction, method, new HashSet<LocalVariable>()), Is.EqualTo(!referenceElement));
        Assert.That(result.Type, Is.SameAs(referenceElement ? null : app.SystemTypes.SystemInt32Type));
    }
}
