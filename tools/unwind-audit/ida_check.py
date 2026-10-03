"""Read existing IDA boundaries and native bytes without forcing function ranges."""
import json
import os
import ida_bytes
import ida_funcs
import ida_nalt
import ida_pro
import idautils
import idc

root = os.path.abspath(idc.ARGV[1])
rows = json.load(open(os.path.join(root, 'boundary-changes.json')))
rows.append(dict(start=0xBB3A74, old_end=0xBB3B28, new_end=0xBB3B28))
result = []
for row in rows:
    start = row['start']
    fn = ida_funcs.get_func(start)
    lo = min(row['old_end'], row['new_end'])
    hi = max(row['old_end'], row['new_end'])
    if lo == hi:
        lo = start
    result.append(dict(elf_start=start, bn_start=start + 0x400000,
        name=idc.get_func_name(start), ida_start=fn.start_ea if fn else None,
        ida_end=fn.end_ea if fn else None,
        chunks=list(idautils.Chunks(fn.start_ea)) if fn else [],
        instructions=[dict(address=a, bytes=(ida_bytes.get_bytes(a, 4) or b'').hex(),
                           disasm=idc.generate_disasm_line(a, 0))
                      for a in range(max(start, lo-16), hi+8, 4)]))
with open(os.path.join(root, 'ida-check.json'), 'w') as f:
    json.dump(dict(image_base=ida_nalt.get_imagebase(), functions=result), f, indent=2)
ida_pro.qexit(0)
