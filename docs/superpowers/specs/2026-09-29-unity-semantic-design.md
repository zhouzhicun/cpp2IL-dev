# Unity member semantics and high-level expressions

The user approved adding Unity field/accessor semantics and a typed high-level expression layer to the current project, then copying that complete version into `0929/Cpp2IL-development` and adding a Roslyn C# generation/validation pilot only in the copy.

## Original project

Reuse TypeMemoryLayoutIndex rather than creating a competing layout algorithm. Build an application-scoped UnityMemberMap for UnityEngine assemblies/types. Each entry retains actual managed field/property/method identities, offsets, storage sizes, static/instance status and native evidence. Include private fields without accessors. Managed wrapper fields such as m_CachedPtr are distinct from unknown engine-owned native storage. Unknown native members never acquire invented managed fields.

Associate accessors through actual metadata PropertyAnalysisContext identities, not get_/set_ naming alone. A field-to-accessor equivalence needs a bounded ARM64 proof: a complete, nonvirtual, nonstatic, scalar instance accessor consisting of one correctly sized load/store through X0 followed by RET, using the correct argument/return register. Reject computed properties, side effects, writeback, branches, indexed memory, partial fields and conflicting types. Read and write evidence are separate. A property is never a replacement for a field address or ref alias. Accessor declarations lacking proof remain mapped to properties but are not asserted to be equivalent to a backing field.

Expose a HighLevelMethod snapshot of final ISIL: blocks, stable local identities, typed values, fields, array elements, explicit managed addresses, calls/accessors, assignments, returns and branch edges. Every statement carries source EA and native arithmetic/memory width. Do not inline or reorder expressions. Preserve reads, writes, calls and possible exceptions as effects. Unsupported operands/opcodes remain explicit unsupported nodes with diagnostics, never default values. Getter/setter call nodes preserve the original method identity and dispatch; proven equivalent public accessors may provide a C# spelling for otherwise inaccessible Unity fields.

The existing AsmResolver path remains operational. A standalone semantic-audit tool exports the Unity map and high-level methods for real game and Unity samples. It captures all unsupported reasons and input/build hashes. Accessor proof is checked against real native bytes and metadata.

## Copied project

Only after original tests and real-data capture, copy the full project to `0929/Cpp2IL-development` and record all file hashes. Add a Roslyn pilot there. It consumes HighLevelMethod directly, builds C# SyntaxNodes and uses CSharpCompilation diagnostics/Emit. It does not decompile existing CIL as its input, suppress unknown constructs, or alter original DLLs.

The pilot emits static wrapper methods for individually supported recovered bodies against existing reference DLLs. It reports unsupported methods separately from compiler failures and successful compilation. Initial supported forms are typed scalar/local/field/property/array expressions, simple calls, arithmetic with known compatible widths, assignment, return and explicit CFG branches. Preserve ref parameters; unsupported ref-local control flow, raw native memory, native-only fields, inaccessible members without proven accessors, unresolved types/calls, exceptional CFG and special machine operations are blocked with EA diagnostics. Public properties require public accessors; virtual calls retain virtual semantics. Reference assemblies and compiler version are recorded. Produce readable C#, Roslyn diagnostics and a pilot DLL for supported methods, clearly not a replacement full-game DLL.

## Acceptance

Tests cover getter/setter proof direction, wrong width/register/field/type, private fields with no accessor, missing/ambiguous layouts, reference addresses, mutation/order and unsupported propagation. Roslyn tests compile and execute scalar and ref-receiver examples, verify public accessor spelling for proven private fields, and reject unsupported native operations rather than emit stubs. Real-game pilot reports coverage, original EAs and compilation errors. Complete the core suite, explicitly retaining the six known pre-existing failures. No claim that compilation alone proves native equivalence or improves all 420 remaining methods.
