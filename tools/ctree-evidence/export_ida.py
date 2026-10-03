"""Run with idat -A -S'export_ida.py OUTPUT BINARY' COPY.i64. Never edits function boundaries."""
import hashlib
import json
import time
import traceback
from pathlib import Path
import ida_auto
import ida_bytes
import ida_funcs
import ida_gdl
import ida_hexrays as hx
import ida_idaapi
import ida_kernwin
import ida_lines
import ida_loader
import ida_nalt
import ida_range
import idautils
import idc


def clean(text):
    return ida_lines.tag_remove(str(text))


class Tree(hx.ctree_visitor_t):
    def __init__(self, function):
        super().__init__(hx.CV_PARENTS)
        self.function = function
        self.nodes = []

    def add(self, item, expression):
        parent = self.parent_item()
        row = dict(id=item.index, parent=parent.index if parent else None,
                   ea=None if item.ea == ida_idaapi.BADADDR else item.ea,
                   op=hx.get_ctype_name(item.op), expression=expression)
        if expression:
            row['text'] = clean(item.print1(self.function))
            row['type'] = str(item.type)
            size = item.type.get_size()
            row['size'] = int(size) if 0 <= size < 1000000 else None
            for role in ('x', 'y', 'z'):
                if getattr(hx, 'op_uses_' + role)(item.op):
                    row[role] = getattr(item, role).index
            if item.op == hx.cot_var:
                row['local_id'] = int(item.v.idx)
            if item.op == hx.cot_obj:
                row['object_ea'] = int(item.obj_ea)
            if item.op in (hx.cot_memptr, hx.cot_memref):
                row['member_offset'] = int(item.m)
                row['base'] = clean(item.x.print1(self.function))
            if item.op in (hx.cot_ptr, hx.cot_memptr):
                row['access_width'] = item.ptrsize
            if item.op == hx.cot_num:
                row['value'] = int(item.numval())
            if item.op == hx.cot_call:
                target = item.x
                while target.op == hx.cot_cast:
                    target = target.x
                row['target'] = int(target.obj_ea) if target.op == hx.cot_obj else None
                row['arguments'] = [dict(node_id=a.index, text=clean(a.print1(self.function)), type=str(a.type)) for a in item.a]
        self.nodes.append(row)
        return 0

    def visit_expr(self, expr):
        return self.add(expr, True)

    def visit_insn(self, insn):
        return self.add(insn, False)


def main():
    root = Path(idc.ARGV[1])
    binary = Path(idc.ARGV[2])
    out = root/'ida'
    out.mkdir(exist_ok=True)
    (out/'manifest.json').write_text(json.dumps(dict(status='running')))
    probe = json.loads((root/'probe/manifest.json').read_text())
    assert probe['status'] == 'complete', 'Probe incomplete'
    run_id = probe['run_id']
    started = time.monotonic()
    ida_auto.auto_wait()
    data = binary.read_bytes()
    digest = hashlib.sha256(data).hexdigest()
    assert digest == probe['binary_sha256'], 'Probe and IDA inputs differ'
    assert ida_nalt.retrieve_input_file_sha256().hex() == digest, 'Wrong database input'
    assert ida_nalt.get_imagebase() == 0, 'Expected ELF virtual addresses, imagebase 0'
    assert hx.init_hexrays_plugin(), 'Hex-Rays unavailable'
    methods = json.loads((root/'probe/methods.json').read_text())
    unique = {m['native_va']: m for m in methods if m['native_va'] and not m.get('error')}
    rows = []
    for address, method in unique.items():
        path = out/f'{address:X}.json'
        start = time.monotonic()
        try:
            func = ida_funcs.get_func(address)
            assert func is not None, 'No IDA function'
            chunks = [list(c) for c in idautils.Chunks(func.start_ea)]
            inside = lambda ea: any(a <= ea < b for a, b in chunks)
            instructions = []
            external = set()
            matched = True
            for ea in idautils.FuncItems(func.start_ea):
                if not ida_bytes.is_code(ida_bytes.get_flags(ea)):
                    continue
                size = ida_bytes.get_item_size(ea)
                raw = ida_bytes.get_bytes(ea, size)
                offset = ida_loader.get_fileregion_offset(ea)
                matched &= offset >= 0 and raw == data[offset:offset+size]
                mnemonic = idc.print_insn_mnem(ea)
                refs = list(idautils.CodeRefsFrom(ea, False))
                is_call = mnemonic in ('BL', 'BLR')
                # An unconditional external branch may be a tail call. Keep it visible; don't absorb its target.
                if not is_call:
                    external.update(t for t in refs if not inside(t))
                instructions.append(dict(ea=ea, bytes=raw.hex(), text=clean(idc.generate_disasm_line(ea, 0)),
                                         call_targets=refs if is_call else [], mnemonic=mnemonic))
            hx.mark_cfunc_dirty(func.start_ea)
            cfunc = hx.decompile(func.start_ea)
            assert cfunc is not None, 'No ctree'
            # Assign stable ctree indices before visiting.
            pseudo = '\n'.join(clean(line.line) for line in cfunc.get_pseudocode())
            tree = Tree(cfunc)
            tree.apply_to(cfunc.body, None)
            microcode = []
            for index in range(cfunc.mba.qty):
                block = cfunc.mba.get_mblock(index)
                current = block.head
                block_instructions = []
                while current:
                    block_instructions.append(dict(ea=None if current.ea == ida_idaapi.BADADDR else current.ea,
                                                   text=clean(current.dstr())))
                    current = current.next
                microcode.append(dict(id=index,start=block.start,end=block.end,instructions=block_instructions))
            result = dict(schema_version=2, entry=func.start_ea, expected_entry=address, expected_end=method['native_end'],
                          chunks=chunks, bytes_match=bool(matched), external_branches=sorted(external),
                          input_sha256=digest, ida_version=ida_kernwin.get_kernel_version(),
                          prototype=idc.get_type(func.start_ea), nodes=tree.nodes, instructions=instructions,
                          microcode=microcode,
                          blocks=[dict(id=b.id,start=b.start_ea,end=b.end_ea,successors=[s.id for s in b.succs()]) for b in ida_gdl.FlowChart(func)],
                          locals=[dict(name=v.name,type=str(v.type()),location=str(v.location),definition=v.defea) for v in cfunc.get_lvars()],
                          seconds=time.monotonic()-start)
            (out/f'{address:X}.pseudo.c').write_text(pseudo)
            (out/f'{address:X}.asm.txt').write_text('\n'.join(f"0x{i['ea']:X} {i['bytes']} {i['text']}" for i in instructions))
        except Exception:
            result = dict(error=traceback.format_exc(), expected_entry=address)
        result.update(run_id=run_id, input_sha256=digest)
        path.write_text(json.dumps(result, ensure_ascii=False, indent=2))
        rows.append(dict(address=hex(address),error=result.get('error'),seconds=time.monotonic()-start))
        print(f"CTREE {len(rows)}/{len(unique)} 0x{address:X} {'ERROR' if result.get('error') else 'OK'}", flush=True)
    # A separate range-mode probe: no pfn means ranges are explicit snippet boundaries.
    candidates = [m for m in methods if not m.get('error') and 0 < m['native_end']-m['native_va'] <= 80 and m['native_va'] in unique]
    if candidates:
        method = candidates[0]
        try:
            ranges = hx.mba_ranges_t()
            ranges.ranges.push_back(ida_range.range_t(method['native_va'], method['native_end']))
            # IDA 9.3's convenience wrapper shadows the range overload with decompile_func.
            # Call its generated SWIG range entry point explicitly on that version.
            import _ida_hexrays_ctree
            snippet = _ida_hexrays_ctree.decompile(ranges, None, 0)
            assert snippet is not None
            result = dict(start=method['native_va'],end=method['native_end'],is_snippet=ranges.is_snippet(),
                          pseudocode='\n'.join(clean(line.line) for line in snippet.get_pseudocode()))
            tree = Tree(snippet)
            tree.apply_to(snippet.body, None)
            result['nodes'] = tree.nodes
            result['node_addresses_within_requested_range'] = all(n['ea'] is None or method['native_va'] <= n['ea'] < method['native_end'] for n in tree.nodes)
        except Exception:
            result = dict(start=method['native_va'],end=method['native_end'],error=traceback.format_exc())
        (out/'explicit-range-probe.json').write_text(json.dumps(result,indent=2))
    (out/'manifest.json').write_text(json.dumps(dict(status='complete',run_id=run_id,input_sha256=digest,methods=rows,
        seconds=time.monotonic()-started,boundaries_modified=False),indent=2))
    idc.qexit(0)


try:
    main()
except Exception:
    Path(idc.ARGV[1], 'ida', 'fatal.txt').write_text(traceback.format_exc())
    Path(idc.ARGV[1], 'ida', 'manifest.json').write_text(json.dumps(dict(status='failed')))
    idc.qexit(1)
