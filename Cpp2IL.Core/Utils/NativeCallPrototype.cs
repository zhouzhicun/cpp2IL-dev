using System.Collections.Generic;

namespace Cpp2IL.Core.Utils;

// Native ABI types, deliberately separate from managed pointee types. void* does not mean System.Object.
public sealed record NativeCallPrototype(string Name, NativeAbiType Result, params NativeAbiType[] Parameters)
{
    private static readonly Dictionary<string, NativeCallPrototype> Known = new()
    {
        ["memcpy"] = new("memcpy", NativeAbiType.Pointer, NativeAbiType.Pointer, NativeAbiType.Pointer, NativeAbiType.Size),
        ["memmove"] = new("memmove", NativeAbiType.Pointer, NativeAbiType.Pointer, NativeAbiType.Pointer, NativeAbiType.Size),
        ["memset"] = new("memset", NativeAbiType.Pointer, NativeAbiType.Pointer, NativeAbiType.Int32, NativeAbiType.Size),
        ["__memcpy_chk"] = new("__memcpy_chk", NativeAbiType.Pointer, NativeAbiType.Pointer, NativeAbiType.Pointer, NativeAbiType.Size, NativeAbiType.Size),
        ["memcmp"] = new("memcmp", NativeAbiType.Int32, NativeAbiType.Pointer, NativeAbiType.Pointer, NativeAbiType.Size),
        ["malloc"] = new("malloc", NativeAbiType.Pointer, NativeAbiType.Size),
        ["calloc"] = new("calloc", NativeAbiType.Pointer, NativeAbiType.Size, NativeAbiType.Size),
        ["realloc"] = new("realloc", NativeAbiType.Pointer, NativeAbiType.Pointer, NativeAbiType.Size),
        ["free"] = new("free", NativeAbiType.Void, NativeAbiType.Pointer),
        ["strlen"] = new("strlen", NativeAbiType.Size, NativeAbiType.Pointer),
        ["strcmp"] = new("strcmp", NativeAbiType.Int32, NativeAbiType.Pointer, NativeAbiType.Pointer),
        // Bionic pthread_t is long (64 bits on AArch64), and these are fixed-arity C entry points.
        // https://android.googlesource.com/platform/bionic/+/efee1ce/libc/include/pthread.h
        ["pthread_self"] = new("pthread_self", NativeAbiType.Int64),
        ["pthread_mutex_lock"] = new("pthread_mutex_lock", NativeAbiType.Int32, NativeAbiType.Pointer),
        ["pthread_mutex_unlock"] = new("pthread_mutex_unlock", NativeAbiType.Int32, NativeAbiType.Pointer),
        ["pthread_mutex_trylock"] = new("pthread_mutex_trylock", NativeAbiType.Int32, NativeAbiType.Pointer),
    };

    public static NativeCallPrototype? Find(string? name) => name != null && Known.TryGetValue(name, out var prototype) ? prototype : null;
}

public enum NativeAbiType { Void, Pointer, Int32, Size, Int64 }
