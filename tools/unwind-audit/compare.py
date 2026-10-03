"""Verify a completed game A/B audit, with LLVM and IDA evidence captured separately."""
import collections
import hashlib
import io
import json
from pathlib import Path
import sys
from elftools.elf.elffile import ELFFile
from elftools.dwarf.callframe import CallFrameInfo

root = Path(sys.argv[1])
read = lambda name: json.loads((root / name).read_text())
before_manifest = read('all-baseline/manifest.json')
after_manifest = read('all-current/manifest.json')
assert before_manifest['status'] == after_manifest['status'] == 'complete'
assert before_manifest['core_sha256'] == after_manifest['core_sha256']
assert not before_manifest['unwind_enabled'] and after_manifest['unwind_enabled']
binary_path = Path(after_manifest['binary'])
data = binary_path.read_bytes()
sha = hashlib.sha256(data).hexdigest()
assert sha == read('all-baseline/example.json')['binary_sha256'] == read('all-current/example.json')['binary_sha256']
before = {r['Start']: r for r in read('all-baseline/boundaries.json')}
after = {r['Start']: r for r in read('all-current/boundaries.json')}
assert before.keys() == after.keys()
llvm = sorted(read('llvm-fde-ranges.json'))
ours = sorted([r['Start'], r['End']] for r in read('all-current/fde-ranges.json'))
assert llvm == ours
counts = collections.Counter()
changes = []
ida = read('ida-check.json')
names = {f['elf_start']: f['name'] for f in ida['functions']}
for start, row in after.items():
    old = before[start]
    delta = row['End'] - old['End']
    counts['extended' if delta > 0 else 'shortened' if delta < 0 else 'same'] += 1
    if delta == 0:
        continue
    frame = row['Unwind']
    pads = sorted({s['LandingPad'] for s in frame['CallSites'] if s['LandingPad']}) if frame else []
    changes.append(dict(start=start, start_hex=hex(start), bn_start=hex(start+after_manifest['displayDelta']),
        name=names.get(start), old_end=old['End'], new_end=row['End'], delta=delta,
        old_reason=old['Reason'], new_reason=row['Reason'], lsda=frame['Lsda'] if frame else 0,
        landing_pads=pads, new_landing_pads=[p for p in pads if p >= old['End']]))

with binary_path.open('rb') as file:
    elf = ELFFile(file)
    def raw(address):
        for seg in elf.iter_segments():
            if seg['p_type'] == 'PT_LOAD' and seg['p_vaddr'] <= address < seg['p_vaddr'] + seg['p_filesz']:
                return seg['p_offset'] + address - seg['p_vaddr']
        raise AssertionError(f'unmapped {address:x}')
    checked = 0
    for fn in ida['functions']:
        for i in fn['instructions']:
            offset = raw(i['address'])
            assert data[offset:offset+4].hex() == i['bytes']
            checked += 1
    # Independently decode the FDE headers and LSDA of both extended methods and the BN example.
    section = elf.get_section_by_name('.eh_frame')
    cfi = CallFrameInfo(io.BytesIO(section.data()),section['sh_size'],section['sh_addr'],elf.get_dwarf_info().structs,for_eh_frame=True)
    selected = [after[c['start']]['Unwind'] for c in changes if c['delta'] > 0]
    selected.append(read('all-current/example.json')['elf'])
    for f in selected:
        decoded = cfi._parse_entry_at(f['RecordAddress'] - section['sh_addr'])
        assert decoded['initial_location'] == f['Start']
        assert decoded['address_range'] == f['End'] - f['Start']
        assert decoded.lsda_pointer == f['Lsda']
        cursor = raw(decoded.lsda_pointer)
        def uleb():
            global cursor
            value = shift = 0
            while True:
                byte = data[cursor]; cursor += 1
                value |= (byte & 127) << shift
                if not byte & 128:
                    return value
                shift += 7
                assert shift < 70
        assert data[cursor] == 255 # omitted LPStart -> FDE start
        cursor += 1
        types = data[cursor]; cursor += 1
        if types != 255:
            uleb()
        assert data[cursor] == 1 # ULEB call-site encoding in these real samples
        cursor += 1
        length = uleb(); end = cursor + length
        sites = []
        while cursor < end:
            a, size, pad, action = uleb(), uleb(), uleb(), uleb()
            sites.append((f['Start']+a, f['Start']+a+size, f['Start']+pad if pad else 0, action))
        assert cursor == end
        assert sites == [(s['Start'],s['End'],s['LandingPad'],s['Action']) for s in f['CallSites']]

frames = [r['Unwind'] for r in after.values() if r['Unwind'] and r['Unwind']['Lsda']]
summary = dict(binary_sha256=sha,core_sha256=after_manifest['core_sha256'],count=len(after),changes=dict(counts),
    changed_with_lsda=sum(bool(c['lsda']) for c in changes),new_landing_pads=sum(len(c['new_landing_pads']) for c in changes),
    llvm_fde_count=len(llvm),fde_ranges_equal_llvm=True,independent_lsda_samples=len(selected),
    ida_functions=len(ida['functions']),ida_instruction_bytes_verified=checked,
    audited_entries_with_lsda=len(frames),
    protected_intervals=sum(sum(bool(s['LandingPad']) for s in f['CallSites']) for f in frames),
    unique_landing_pads=sum(len({s['LandingPad'] for s in f['CallSites'] if s['LandingPad']}) for f in frames))
for name, value in [('comparison-summary',summary),('boundary-changes',changes)]:
    (root/(name+'.json')).write_text(json.dumps(value,indent=2))
print(json.dumps(summary,indent=2))
