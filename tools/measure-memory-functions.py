"""Compare the old and new copy paths with matching runtime inputs."""
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('compiler', ROOT / 'tests/check-compiler.py')
c = importlib.util.module_from_spec(spec)
spec.loader.exec_module(c)
c.OUT = ROOT / 'logs/memory-functions-comparison'
c.OUT.mkdir(parents=True, exist_ok=True)

counts = (0, 1, 17, 4096)
cases = []
lines = ['.setcpu "65816"', '.a16', '.i16', '.segment "CODE"',
         '.export memory_benchmark', '.import memcpy, memory_before_copy, __zicc_memcpy_near',
         'memory_benchmark:', '    phy']

for path, source in (('in_bank', 0x7f1000), ('crossing', 0x7efff0), ('near', 0x7e6000)):
    for count in counts:
        for version in ('before', 'after'):
            name = f'{path}_{count}_{version}'
            cases.append(name)

            if path == 'near' and version == 'after':
                lines += [f'    pea {count}', '    lda #$6000', '    ldx #$3000']
                target = '__zicc_memcpy_near'
                slots = 1
            else:
                lines += [f'    pea {count}', f'    pea ${source >> 16:04X}',
                          f'    pea ${source & 0xffff:04X}', '    ldx #$3000']
                target = 'memcpy' if version == 'after' else 'memory_before_copy'
                slots = 3

            lines += [f'.export {name}_begin, {name}_end', f'{name}_begin:',
                      f'    jsr .loword({target})', f'{name}_end:']
            lines += ['    plx'] * slots
            lines += ['    cmp #$3000', '    beq :+', '    jmp failed', ':']

            if count:
                lines += ['    ldx #0', '    sep #$20', '.a8', f'{name}_verify:',
                          '    lda a:$3000,x', '    cmp #$A5', '    beq :+',
                          '    jmp failed', ':', '    inx', f'    cpx #{count}',
                          f'    bne {name}_verify', '    rep #$20', '.a16']

lines += ['    lda #0', '    ply', '    rts', 'failed:', '    rep #$20',
          '.a16', '    lda #99', '    ply', '    rts']
driver = c.OUT / 'driver.s'
driver.write_text('\n'.join(lines) + '\n')
objects = []

for source in (driver, ROOT / 'tests/fixtures/memory-copy-before.s'):
    obj = c.OUT / (source.stem + '.o')
    c.run([c.CC65 / 'ca65.exe', '--cpu', '65816', '-g', '-o', obj, source])
    objects.append(obj)

source = r"""
int memory_benchmark(void);
int main(void)
{
    volatile unsigned char * __far crossing = (volatile unsigned char * __far)0x7efff0UL;
    volatile unsigned char * __far in_bank = (volatile unsigned char * __far)0x7f1000UL;
    volatile unsigned char *near = (volatile unsigned char *)0x6000;
    unsigned i;

    for (i = 0; i < 4096; ++i) {
        crossing[i] = 0xa5;
        in_bank[i] = 0xa5;
        near[i] = 0xa5;
    }

    return memory_benchmark();
}
"""
_, rom, labels = c.compile_case('memory-benchmark', source,
                                extra_objects=[*objects, ROOT / 'build/libc.a'])
print(c.emulate(rom, labels, 0))
base = rom.with_suffix('.lua').read_text()
hooks = ['local clocks={}']

for name in cases:
    begin, end = labels[name + '_begin'], labels[name + '_end']
    hooks.append(f"""
emu.addMemoryCallback(function()
 clocks['{name}']=emu.getState().masterClock
end,emu.callbackType.exec,{begin},{begin})
emu.addMemoryCallback(function()
 print('MEASURE {name} '..(emu.getState().masterClock-clocks['{name}']))
end,emu.callbackType.exec,{end},{end})
""")

lua = c.OUT / 'measurement.lua'
lua.write_text(base + '\n' + '\n'.join(hooks))
runs = []

for repeat in range(2):
    result = c.run([c.mesen_executable(), '--testRunner', '--doNotSaveSettings',
                    '--timeout=60', rom, lua], cwd=c.OUT, timeout=70)
    assert 'PASS' in result.stdout and 'FAIL' not in result.stdout, result.stdout
    (c.OUT / f'run-{repeat + 1}.txt').write_text(result.stdout)
    measures = dict(re.findall(r'MEASURE (\w+) (\d+)', result.stdout))
    assert set(measures) == set(cases), measures
    runs.append({key: int(value) for key, value in measures.items()})

assert runs[0] == runs[1], runs
files = [ROOT / 'build/zicc.exe', ROOT / 'build/libc.a',
         ROOT / 'runtime/far-memory.s', ROOT / 'runtime/memcpy.s',
         ROOT / 'runtime/memcpy-near.s', ROOT / 'tests/fixtures/memory-copy-before.s',
         driver, rom.with_suffix('.c'), rom.with_suffix('.s'), rom]
hashes = {str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest() for path in files}
report = {'units': 'SNES master clocks', 'configuration': 'FastROM, WRAM source/destination, near7e-far24pad32 ABI, no LTO',
          'measurement': 'JSR through return; argument pushes excluded equally; every result and copied byte checked',
          'hashes': hashes, 'runs': runs}
(c.OUT / 'results.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps(runs[0], indent=2))
