"""Rarely taken calls inside loops: values must stay in registers on the hot path.

One fixture runs in Mesen and as an MSVC host program. Every loop value has to
survive a call that only a few passes reach, and each function must give back
Y, D, DBR and the stack as it found them. The strict IR backend must also keep
those values out of the stack on the hot path and use incoming stack arguments
where they arrive."""
import os
import importlib.util
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'cold-call-check'
SPEC = importlib.util.spec_from_file_location('support', ROOT / 'tests/check-compiler.py')
support = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(support)
support.OUT = OUT

SOURCE = (ROOT / 'tests/cold_call_cases.c').read_text()

# Functions that must give back Y, D, DBR and the stack pointer unchanged
CHECKED = ('walk', 'walk_reference', 'count_hits', 'late_arguments', 'mark_flagged', 'cold_take')
STACK_ACCESS = re.compile(r'^    (?:lda|sta|cmp|adc|sbc|and|ora|eor) \d+,s$', re.M)


def body(assembly, name):
    return assembly.split('_' + name + ':\n', 1)[1].split('__size_' + name, 1)[0]


def abi_checks(labels):
    ranges = []

    for name in CHECKED:
        start = labels[name]
        ends = [address for address in sorted(set(labels.values())) if address > start]
        ranges.append((name, start, ends[0] - 1))

    script = 'local entries = {}\n'

    for name, start, end in ranges:
        script += f'''
emu.addMemoryCallback(function(address)
    if done then return end
    local state = emu.getState()
    if address == {start} then
        entries['{name}'] = {{sp=state['cpu.sp'], y=state['cpu.y'], d=state['cpu.d'], bank=state['cpu.dbr']}}
    end
    if emu.read(address, emu.memType.snesMemory, false) == 0x60 and entries['{name}'] then
        local e = entries['{name}']
        require_value(state['cpu.sp'] == e.sp and state['cpu.y'] == e.y and
                      state['cpu.d'] == e.d and state['cpu.dbr'] == e.bank, 'ABI {name}')
    end
end, emu.callbackType.exec, {start}, {end})
'''

    return script


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    extra = [ROOT / 'build' / (n + '.o') for n in ('arithmetic', 'integers', 'ieee_engine')]
    cfile, rom, labels = support.compile_case('cold_calls', SOURCE, extra_objects=extra)
    support.emulate(rom, labels, 0, extra_checks=abi_checks(labels))
    exe = OUT / 'host.exe'
    support.run([ROOT / 'tools/msvc.cmd', '/nologo', '/std:c17', '/O2',
                 '/Fo' + str(OUT / 'host.obj'), '/Fe' + str(exe), cfile])
    assert subprocess.run([str(exe)], timeout=60).returncode == 0

    if os.environ.get('ZICC_IR') == '1':
        assembly = (OUT / 'cold_calls.s').read_text()
        walk = body(assembly, 'walk')
        # Six loop values cross the call: at most a save and a reload each, nothing else on the stack
        accesses = len(STACK_ACCESS.findall(walk))
        assert accesses <= 14, (accesses, walk)
        late = body(assembly, 'late_arguments')
        # Only the register argument needs a new home. The stack arguments are read where they arrive
        assert len(re.findall(r'^    sta \d+,s$', late, re.M)) <= 1, late
        marked = body(assembly, 'mark_flagged')
        # The index lives in Y across the call, so nothing is saved to the stack around it
        assert not STACK_ACCESS.findall(marked), marked
        reuse_slot = body(assembly, 'tail_reuse_slot')
        assert '    jmp .loword(_tail_receive)' in reuse_slot and '    sta 7,s' in reuse_slot, reuse_slot
        keep_slot = body(assembly, 'tail_keep_slot')
        assert '    jsr .loword(_tail_receive)' in keep_slot, keep_slot

    print('PASS: rare loop calls keep hot values in registers, callee ABI preserved, Mesen and MSVC agree')


if __name__ == '__main__':
    main()
