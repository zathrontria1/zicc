"""Measure six opaque 128-word shift calls, checking every input and store."""
import argparse
import os
from pathlib import Path
import hashlib
import importlib.util
import json
import re

ROOT = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--baseline-assembly', type=Path)
parser.add_argument('--baseline-compiler', type=Path)
args = parser.parse_args()
OUT = Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'shift-selection-check'
OUT.mkdir(parents=True, exist_ok=True)
spec = importlib.util.spec_from_file_location('support', ROOT / 'tests/check-compiler.py')
support = importlib.util.module_from_spec(spec)
spec.loader.exec_module(support)
support.OUT = OUT

markers = OUT / 'markers.s'
markers.write_text('.setcpu "65816"\n.segment "CODE"\n'
                   '.export measure_start,measure_end\nmeasure_start: rts\nmeasure_end: rts\n')
support.run([support.CC65 / 'ca65.exe', '--cpu', '65816', '-g',
             '-o', markers.with_suffix('.o'), markers])
driver = """extern void f(unsigned *p, unsigned n, unsigned c);
extern void measure_start(void);
extern void measure_end(void);
unsigned values[128];
volatile unsigned length = 128, count = 6;

int main(void)
{
    unsigned trial, i;

    for (trial = 0; trial < 6; ++trial) {
        count = 6 + (trial & 1);

        for (i = 0; i < 128; ++i) {
            values[i] = 3;
        }

        measure_start();
        f(values, length, count);
        measure_end();

        for (i = 0; i < 128; ++i) {
            if (values[i] != (count == 6 ? 192 : 384)) {
                return 1;
            }
        }
    }

    return 0;
}"""
source = OUT / 'shift_two_values.c'
source.write_text('''void f(unsigned *p, unsigned n, unsigned c)
{
    unsigned i;

    c = (c & 1u) | 6u;

    for (i = 0; i < n; ++i) {
        p[i] = p[i] << c;
    }
}
''')
current = OUT / 'shift_two_values_current.s'
support.run([ROOT / 'build/zicc.exe', source, '-o', current,
             '-O3', '--no-inline', '--ir-verify'])
variants = [('current', current, ROOT / 'build/zicc.exe')]

if args.baseline_assembly:
    baseline = OUT / 'shift_two_values_baseline.s'
    baseline.write_bytes(args.baseline_assembly.read_bytes())
    variants.insert(0, ('baseline', baseline, args.baseline_compiler))
elif args.baseline_compiler:
    baseline = OUT / 'shift_two_values_baseline.s'
    support.run([args.baseline_compiler, source, '-o', baseline,
                 '-O3', '--no-inline', '--ir-verify'])
    variants.insert(0, ('baseline', baseline, args.baseline_compiler))

manifest = {}

for variant, kernel, compiler in variants:
    support.run([support.CC65 / 'ca65.exe', '--cpu', '65816', '-g',
                 '-o', kernel.with_suffix('.o'), '-l', kernel.with_suffix('.lst'), kernel])
    _, rom, labels = support.compile_case('timing_' + variant, driver,
        extra_objects=[kernel.with_suffix('.o'), markers.with_suffix('.o'), ROOT / 'build/arithmetic.o'],
        flags=['-O3', '--no-inline', '--ir-verify'])
    listing = kernel.with_suffix('.lst').read_text()
    store_offset = int(re.search(r'^([0-9A-F]{6})r.*sta a:\$0000,y', listing, re.M)[1], 16)
    checks = f'''
print('VARIANT {variant}')
local started=0
local main_started=0
local main_ended=false
local calls=0
local markers=0
local stores=0
emu.addMemoryCallback(function()
    main_started=emu.getState().masterClock
end,emu.callbackType.exec,{labels['main']},{labels['main']})
emu.addMemoryCallback(function()
    started=emu.getState().masterClock
end,emu.callbackType.exec,{labels['measure_start']},{labels['measure_start']})
emu.addMemoryCallback(function()
    calls=calls+1
    local state=emu.getState()
    require_value(state['cpu.a']==128,'kernel length')
    require_value(state['cpu.x']=={labels['values'] & 0xffff},'kernel pointer')
    require_value(emu.read16(state['cpu.sp']+3,emu.memType.snesMemory,false)==(calls%2==1 and 6 or 7),'kernel shift count')
    for i=0,127 do
        require_value(emu.read16({labels['values']}+2*i,emu.memType.snesMemory,false)==3,'kernel input word')
    end
end,emu.callbackType.exec,{labels['f']},{labels['f']})
emu.addMemoryCallback(function()
    markers=markers+1
    require_value(calls==markers,'kernel call count')
    require_value(stores==128*markers,'128 stores per call')
    print('TIMING '..markers..' '..(emu.getState().masterClock-started))
end,emu.callbackType.exec,{labels['measure_end']},{labels['measure_end']})
emu.addMemoryCallback(function()
    local state=emu.getState()
    require_value(state['cpu.y']=={labels['values'] & 0xffff}+2*(stores%128),'store pointer')
    require_value(state['cpu.a']==(calls%2==1 and 192 or 384),'shift result')
    stores=stores+1
end,emu.callbackType.exec,{labels['f']+store_offset},{labels['f']+store_offset})
emu.addMemoryCallback(function()
    if main_ended then return end
    main_ended=true
    require_value(calls==6 and markers==6,'six timed calls')
    print('MAIN_TIMING '..(emu.getState().masterClock-main_started))
end,emu.callbackType.exec,{labels['__main_exit']},{labels['__main_exit']})
'''
    runs = []
    for repeat in range(2):
        log = support.emulate(rom, labels, 0, extra_checks=checks + '\n-- repeat ' + str(repeat))
        (OUT / f'timing_{variant}_run{repeat}.log').write_text(log)
        print(variant, repeat, '\n'.join(line for line in log.splitlines() if 'TIMING' in line or 'PASS' in line))
        runs.append(log)
    files = [source, kernel, rom, OUT / ('timing_' + variant + '.c'),
             OUT / ('timing_' + variant + '.s'), markers,
             ROOT / 'build/arithmetic.o', ROOT / 'build/libc.a', ROOT / 'build/startup.o']

    if compiler:
        files.append(compiler)

    code_size = int(re.search(r'^([0-9A-F]{6})r.*__size_(?:__id_)?f =', listing, re.M)[1], 16)

    manifest[variant] = {'hashes': {str(p): hashlib.sha256(p.read_bytes()).hexdigest() for p in files},
                         'kernel_bytes': code_size, 'runs': runs, 'flags': ['-O3', '--no-inline'],
                         'ir_verify': variant == 'current' or not args.baseline_assembly,
                         'memory': 'FastROM', 'near_pointer_bits': 16,
                         'layout': 'lorom32.cfg', 'abi': 'near7e-far24pad32',
                         'measurement': 'measure_start entry through measure_end entry, six 128-word calls'}

(OUT / 'timing_manifest.json').write_text(json.dumps(manifest, indent=2))
