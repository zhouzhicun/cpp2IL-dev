using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Model.Contexts;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.Utils;

/// <summary>
/// Names the runtime helpers that managed code calls but that no symbol table describes. Three sources, all
/// derived from the binary itself:
/// <list type="number">
/// <item>Every exported <c>il2cpp_*</c> API function is a thunk (one or a few forwarding instructions) onto the
/// internal implementation, so following the chain names that implementation - and every other thunk onto it.</item>
/// <item>The codegen thunk table: single-branch (or mov/ldr + branch) forwarders that managed bodies call, resolved
/// lazily to whatever they forward to.</item>
/// <item>Helpers with a fixed shape that carry no export: the inline class initializer
/// (<c>Class::Init(klass); if (klass->initializationExceptionGCHandle) raise</c>), by far the most called
/// function in any IL2CPP binary, and the thread-static storage getter (<c>klass->thread_static_fields_offset</c>).</item>
/// </list>
/// </summary>
public sealed class Arm64RuntimeHelperCatalog
{
    private const string CacheKey = "Arm64RuntimeHelperCatalog";
    private const long InitializationExceptionHandleOffset = 0xD8; // Il2CppClass::initializationExceptionGCHandle (64-bit, v27+)
    private const long ThreadStaticFieldsOffset = 0x110; // Il2CppClass::thread_static_fields_offset

    private static readonly Disassembler.Options Options = new(true, true, false);

    private readonly ApplicationAnalysisContext _appContext;
    // written lazily from Resolve on any analysis thread, so these must be safe for concurrent writers
    private readonly ConcurrentDictionary<ulong, string> _names = new();
    private readonly ConcurrentDictionary<ulong, ulong> _canonical = new();
    private readonly ConcurrentDictionary<ulong, string?> _resolved = new();

    /// <summary>The inline class-initialization helper, 0 when not identified.</summary>
    public ulong ClassInitInline { get; private set; }

    /// <summary><c>Class::Init</c> proper, the function the inline helper wraps, 0 when not identified.</summary>
    public ulong ClassInit { get; private set; }

    /// <summary>The thread-static storage getter, 0 when not identified.</summary>
    public ulong ThreadStaticData { get; private set; }

    /// <summary>The interface dispatch slow path <c>GetInterfaceInvokeDataFromVTable(obj, interface, slot)</c>, 0 when not identified.</summary>
    public ulong InterfaceLookup { get; private set; }

    public static Arm64RuntimeHelperCatalog GetOrCreate(ApplicationAnalysisContext appContext)
    {
        if (appContext.GetExtraData<Arm64RuntimeHelperCatalog>(CacheKey) is { } existing)
            return existing;

        lock (appContext)
        {
            if (appContext.GetExtraData<Arm64RuntimeHelperCatalog>(CacheKey) is { } raced)
                return raced;

            var catalog = new Arm64RuntimeHelperCatalog(appContext);
            appContext.PutExtraData(CacheKey, catalog);
            return catalog;
        }
    }

    private Arm64RuntimeHelperCatalog(ApplicationAnalysisContext appContext)
    {
        _appContext = appContext;
        NameExportImplementations();
        NameWriteBarrier();
        FindShapedHelpers();
    }

    public IReadOnlyDictionary<ulong, string> Names => _names;

    /// <summary>The implementation a forwarder stands for, or the address itself.</summary>
    public ulong Canonical(ulong address)
    {
        var seen = 0;
        while (_canonical.TryGetValue(address, out var target) && seen++ < 8)
            address = target;
        return address;
    }

    public string? TryGetName(ulong address) => _resolved.GetOrAdd(address, Resolve);

    private string? Resolve(ulong address)
    {
        if (_names.TryGetValue(address, out var direct))
            return direct;

        // il2cpp_codegen_memory_barrier is just `dmb ish; ret`
        if (!_appContext.MethodsByAddress.ContainsKey(address) && Disassemble(address, 2) is [{ Mnemonic: Arm64Mnemonic.DMB }, { Mnemonic: Arm64Mnemonic.RET }])
        {
            _names[address] = "il2cpp_codegen_memory_barrier";
            return _names[address];
        }

        // a thunk the sampled callers never reached: recognise it by shape on demand
        if (!_appContext.MethodsByAddress.ContainsKey(address) && IsThreadStaticGetter(Disassemble(address, 2)))
        {
            _names[address] = "il2cpp_codegen_get_thread_static_data";
            return _names[address];
        }

        // a forwarder onto something named: name it after its target
        var forwarded = FollowForwarders(address, out var wrapped);
        if (forwarded != address && !_names.ContainsKey(forwarded) && !_appContext.MethodsByAddress.ContainsKey(forwarded)
            && Disassemble(forwarded, 2) is [{ Mnemonic: Arm64Mnemonic.DMB }, { Mnemonic: Arm64Mnemonic.RET }])
            _names[forwarded] = "il2cpp_codegen_memory_barrier";
        if (forwarded != address && _names.TryGetValue(forwarded, out var targetName))
        {
            _canonical.TryAdd(address, forwarded);
            return wrapped ? $"wrapper({targetName})" : $"thunk({targetName})";
        }

        return null;
    }

    // Follows single-branch thunks and up to two setup instructions ahead of a branch (mov/ldr/add), the shapes
    // codegen uses for its thunk table. wrapped = the chain had setup instructions (arguments are adjusted).
    private ulong FollowForwarders(ulong address, out bool wrapped)
    {
        wrapped = false;
        for (var depth = 0; depth < 6; depth++)
        {
            var insns = Disassemble(address, 3);
            if (insns.Count == 0)
                return address;

            var branchAt = insns.FindIndex(i => i.Mnemonic == Arm64Mnemonic.B && i.MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL);
            if (branchAt < 0)
                return address;

            // everything before the branch must be a plain register setup, never a call/store/compare
            if (insns.Take(branchAt).Any(i => i.Mnemonic is not (Arm64Mnemonic.MOV or Arm64Mnemonic.LDR or Arm64Mnemonic.ADD or Arm64Mnemonic.ADRP or Arm64Mnemonic.ADR or Arm64Mnemonic.SXTW or Arm64Mnemonic.NOP)))
                return address;

            wrapped |= branchAt > 0;
            var target = insns[branchAt].BranchTarget;
            if (target == 0 || target == address)
                return address;

            address = target;
            if (_names.ContainsKey(address))
                return address;
        }

        return address;
    }

    private void NameExportImplementations()
    {
        foreach (var (name, export) in _appContext.Binary.GetExportedFunctions())
        {
            if (!name.StartsWith("il2cpp_", StringComparison.Ordinal) || export == 0)
                continue;

            _names.TryAdd(export, name);
            var implementation = FollowForwarders(export, out _);
            if (implementation != export)
            {
                _canonical[export] = implementation;
                _names.TryAdd(implementation, name); // the implementation carries the API name
            }
        }
    }

    private void NameWriteBarrier()
    {
        // The public API takes (object, slot, value). Its canonical implementation has already
        // shuffled those arguments to (slot, value): *slot = value; tailcall GC write barrier.
        foreach (var pair in _names.Where(p => p.Value == "il2cpp_gc_wbarrier_set_field").ToArray())
        {
            var body = Disassemble(pair.Key, 2);
            if (body.Count != 2 || body[0].Mnemonic != Arm64Mnemonic.STR || body[0].Op0Reg != Arm64Register.X1
                || body[0].MemBase != Arm64Register.X0 || body[0].MemOffset != 0
                || body[0].MemIndexMode != Arm64MemoryIndexMode.Offset || body[0].MemAddendReg != Arm64Register.INVALID
                || body[1].Mnemonic != Arm64Mnemonic.B || body[1].MnemonicConditionCode is not (Arm64ConditionCode.NONE or Arm64ConditionCode.AL)) continue;
            _names.TryAdd(body[1].BranchTarget, "il2cpp_codegen_write_barrier");
        }
    }

    // Shapes: scan the calls managed bodies make (a sample suffices, the helpers are everywhere) and match bodies
    private void FindShapedHelpers()
    {
        var candidates = new Dictionary<ulong, int>();
        var sampled = 0;
        foreach (var start in _appContext.AllKnownFunctionStarts)
        {
            if (!_appContext.MethodsByAddress.ContainsKey(start))
                continue;

            if (sampled++ >= 4000)
                break;

            var end = _appContext.GetAddressOfNextFunctionStart(start);
            if (end == 0 || end <= start || end - start > 0x4000)
                continue;

            foreach (var insn in Disassemble(start, (int)((end - start) / 4)))
            {
                if (insn.Mnemonic == Arm64Mnemonic.BL && insn.BranchTarget != 0)
                    candidates[insn.BranchTarget] = candidates.GetValueOrDefault(insn.BranchTarget) + 1;
            }
        }

        var ranked = candidates.OrderByDescending(kv => kv.Value).Select(kv => kv.Key).ToList();
        foreach (var target in ranked)
        {
            if (_names.ContainsKey(target) || _appContext.MethodsByAddress.ContainsKey(target))
                continue;

            var body = Disassemble(target, 6);
            if (ClassInitInline == 0 && IsClassInitInline(body, out var inner))
            {
                ClassInitInline = target;
                ClassInit = inner;
                _names[target] = "il2cpp_codegen_class_init_inline";
                _names.TryAdd(inner, "il2cpp::vm::Class::Init");
                continue;
            }

            if (IsThreadStaticGetter(body))
            {
                // codegen emits the thunk more than once; every copy is the getter
                if (ThreadStaticData == 0)
                    ThreadStaticData = target;
                _names[target] = "il2cpp_codegen_get_thread_static_data";
            }
        }

        // the interface lookup: takes (obj, interface, slot), loads obj->klass first thing, keeps w2 (the slot) and
        // initializes the class before scanning - Class::Init is known by now
        if (ClassInit != 0)
        {
            foreach (var target in ranked)
            {
                if (_names.ContainsKey(target) || _appContext.MethodsByAddress.ContainsKey(target))
                    continue;

                if (IsInterfaceLookup(Disassemble(target, 12)))
                {
                    InterfaceLookup = target;
                    _names[target] = "il2cpp_codegen_get_interface_invoke_data";
                    break;
                }
            }
        }
    }

    private bool IsInterfaceLookup(List<Arm64Instruction> body)
    {
        if (body.Count < 10)
            return false;

        var loadsKlass = body.Take(8).Any(i => i.Mnemonic == Arm64Mnemonic.LDR && i.MemBase == Arm64Register.X0 && i.MemOffset == 0);
        var keepsSlot = body.Take(8).Any(i => i.Mnemonic == Arm64Mnemonic.MOV && i.Op1Kind == Arm64OperandKind.Register && i.Op1Reg == Arm64Register.W2);
        var keepsInterface = body.Take(8).Any(i => i.Mnemonic == Arm64Mnemonic.MOV && i.Op1Kind == Arm64OperandKind.Register && i.Op1Reg == Arm64Register.X1);
        // and scans klass->interfaceOffsets (0xB0) / interface_offsets_count (0x12A), itself or in the helper it calls first
        var scans = ScansInterfaceOffsets(body) || body.Any(i => i.Mnemonic == Arm64Mnemonic.BL && ScansInterfaceOffsets(Disassemble(Canonical(i.BranchTarget), 20)));
        return loadsKlass && keepsSlot && keepsInterface && scans;
    }

    private bool ScansInterfaceOffsets(List<Arm64Instruction> body) =>
        body.Any(i => i.Mnemonic == Arm64Mnemonic.LDRH && i.MemOffset == RuntimeLayoutContract.Offset(_appContext, "Il2CppClass.interface_offsets_count", 0x12A)) && body.Any(i => i.Mnemonic == Arm64Mnemonic.LDR && i.MemOffset == RuntimeLayoutContract.Offset(_appContext, "Il2CppClass.interfaceOffsets", 0xB0));

    // the callee is Class::Init (or its inline wrapper), or a small helper that calls one of them first thing
    private bool CallsClassInit(ulong target, int depth)
    {
        var canonical = Canonical(target);
        if (canonical == ClassInit || canonical == ClassInitInline)
            return true;
        if (depth == 0)
            return false;

        return Disassemble(canonical, 12).Any(i => i.Mnemonic == Arm64Mnemonic.BL && CallsClassInit(i.BranchTarget, depth - 1));
    }

    // stp x19,x30,[sp,#-0x10]! ; mov x19,x0 ; bl Class::Init ; ldr w0,[x19,#0xD8] ; cbnz w0, raise
    private static bool IsClassInitInline(List<Arm64Instruction> body, out ulong inner)
    {
        inner = 0;
        if (body.Count < 5)
            return false;

        if (body[0].Mnemonic != Arm64Mnemonic.STP || body[1].Mnemonic != Arm64Mnemonic.MOV || body[1].Op0Reg != Arm64Register.X19
            || body[2].Mnemonic != Arm64Mnemonic.BL
            || body[3].Mnemonic != Arm64Mnemonic.LDR || body[3].MemBase != Arm64Register.X19 || body[3].MemOffset != InitializationExceptionHandleOffset
            || body[4].Mnemonic != Arm64Mnemonic.CBNZ)
            return false;

        inner = body[2].BranchTarget;
        return true;
    }

    // ldr w0,[x0,#0x110] ; b Thread::GetThreadStaticData
    private bool IsThreadStaticGetter(List<Arm64Instruction> body) =>
        body.Count >= 2 && body[0].Mnemonic == Arm64Mnemonic.LDR && body[0].MemBase == Arm64Register.X0 && body[0].MemOffset == RuntimeLayoutContract.Offset(_appContext, "Il2CppClass.thread_static_fields_offset", ThreadStaticFieldsOffset)
        && body[1].Mnemonic == Arm64Mnemonic.B;

    private List<Arm64Instruction> Disassemble(ulong address, int count)
    {
        var binary = _appContext.Binary;
        if (count <= 0 || !binary.TryMapVirtualAddressToRaw(address, out var raw) || raw < 0 || raw + count * 4 > binary.RawLength)
            return [];

        try
        {
            return Disassembler.Disassemble(binary.GetRawBinaryContent().Slice((int)raw, count * 4), address, Options).ToList();
        }
        catch
        {
            return [];
        }
    }
}
