"""Compare FastROM samples built with current IR and an archived legacy compiler."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = next(p for p in Path(__file__).resolve().parents if (p / 'tools/build-rom.py').is_file())
sys.path.insert(0, str(ROOT / 'tools'))
from mesen_core import Core

SPLIT = {
    'integer_operations_runtime': 'integer_kernels',
    'structures_and_tables_runtime': 'inventory_kernels',
}
SAMPLES = (*SPLIT, 'insertion_sort', 'string_processing', 'integer_operations', 'function_calls',
           'structures_and_tables', 'loop_access', 'minimal', 'prompt', 'empty-template')
ENDPOINTS = {'minimal': '1,000 idle loop iterations', 'prompt': 'first completed prompt flush',
             'empty-template': 'first screen-on write'}
# Argument locations follow the two fixed word register positions in the public ABI
INTEGER_CALLS = {
    'word_add': ('xa', 65535, 1, 0), 'word_sub': ('xa', 0, 1, 65535),
    'signed_add': ('xa', 32768, 32767, 65535),
    'unsigned_div': ('ll', 0xfedcba98, 0x1234, 0xe0042),
    'unsigned_mod': ('ll', 0xfedcba98, 0x1234, 0x930),
    'signed_div': ('ll', -1234567, 97, -12727), 'signed_mod': ('ll', -1234567, 97, -48),
    'long_add': ('ll', 0xffffffff, 1, 0), 'long_and': ('ll', 0xfedcba98, 0xffff, 0xba98),
    'long_shr': ('la', 0xfedcba98, 17, 0x7f6e), 'mix_words': ('la', 0x12345678, 4, 0x226622e7),
    'long_mul': ('ll', 0xfedcba98, 0x1234, 0x49f496e0),
}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def dump(path, data):
    path.write_text(json.dumps(data, indent=2) + '\n', encoding='utf-8')


def labels(folder):
    return {name: int(addr, 16) for addr, name in re.findall(
        r'^al (\w+) \.(\S+)$', (folder / 'sample.labels').read_text(), re.M)}


def application_entries(folder, symbols):
    manifest = json.loads((folder / 'sample.allocation.json').read_text())
    units = [item for item in manifest['units']
             if item['kind'] == 'code' and item['owner'] == 'application']
    publics = {addr: name for name, addr in symbols.items()
               if name.startswith('_') and not name.startswith('__')}
    owners = {}
    entries = {}

    for unit in units:
        addr = unit['address']
        owner = publics.get(addr)
        if not owner:
            continue

        entries[addr] = (owner, owner)
        match = re.fullmatch(r'C_\d+_(.+)_(\d+)', unit['name'])
        if match:
            owners[match.groups()] = owner

    # Known-bank entry points can be emitted in the tail code section of the same C file
    for name, addr in symbols.items():
        match = re.fullmatch(r'__bank_(.+)_(\d+)_(\d+)', name)
        if match and match.groups()[:2] in owners:
            entries[addr] = (owners[match.groups()[:2]], name)

    ranges = []

    for unit in units:
        start = unit['address']
        end = start + unit['size']
        boundaries = sorted(addr for addr in entries if start <= addr < end)

        for addr, following in zip(boundaries, [*boundaries[1:], end]):
            ranges.append((addr, following, entries[addr][0]))

    return entries, ranges


def make_script(folder, name):
    sy = labels(folder)
    functions, ranges = application_entries(folder, sy)
    entry_table = ','.join(f'[{addr}]={{"{owner}","{entry}"}}'
                           for addr, (owner, entry) in sorted(functions.items()))
    range_table = ','.join(f'{{{start},{end},"{fn}"}}' for start, end, fn in ranges)
    calls = []
    helpers = []

    def add(fn, layout, a, b, result):
        calls.append(f'{{{sy["_" + fn]},"{fn}","{layout}",{a & 0xffffffff},'
                     f'{b & 0xffffffff},{result & 0xffffffff}}}')

    if name == 'integer_operations_runtime':
        for fn, args in INTEGER_CALLS.items():
            add(fn, *args)
    elif name == 'structures_and_tables_runtime':
        add('inventory_value', 'inventory', sy['_catalog'], 0, 0)
        add('inventory_value', 'inventory', sy['_catalog'], 3, 1849)
        add('adjust_quantity', 'adjust', 0, 0xfffe, 1)
        add('adjust_quantity', 'adjust', 0, 0xfffe, 0)
        add('inventory_value', 'inventory', 0, 1, 200)

        for fn in ('__mul16x32', '__mul32'):
            if fn in sy:
                helpers.append(f'[{sy[fn]}]=true')

    return f'''local main = {sy['_main']}
local exit = {sy['main_exit']}
local top = {sy['__STACK_TOP__']}
local name = "{name}"
local expected = {{{','.join(calls)}}}
local helpers = {{{','.join(helpers)}}}
local functions = {{{entry_table}}}
local ranges = {{{range_table}}}
local lhs = {sy.get('__arith_lhs', 0)}
local rhs = {sy.get('__arith_rhs', 0)}
local flush_dma = {sy.get('console_flush_dma', -1)}
local flush_done = {sy.get('console_flush_done', -1)}
''' + LUA


LUA = """
local first, active, complete
local instructions, visits, dma, products, call_index = 0, 0, 0, 0, 0
local product_operands = {{2,125}, {3,200}, {1,999}, {1,200}}
local frames, totals, entries_called = {}, {}, {}
local pending
local entries = {}
for _, row in ipairs(expected) do entries[row[1]] = true end
local function byte(p)
    return emu.read(p & 0xffffff, emu.memType.snesMemory, false)
end
local function word(p)
    return byte(p) | (byte(p+1) << 8)
end
local function long(p)
    return word(p) | (word(p+2) << 16)
end
local function elapsed(s, start, count)
    return s.masterClock-start.masterClock, s['cpu.cycleCount']-start['cpu.cycleCount'], instructions-count
end
-- Only charge an actual JSR/JSL to an application callee, including recursive calls
local function track_calls(pc)
    local frame = frames[#frames]
    if frame and pc == frame.target then
        local s = emu.getState()
        if s['cpu.sp'] == frame.caller_sp then
            local m,c,i = elapsed(s, frame.start, frame.count)
            local total = totals[frame.name]
            total.calls = total.calls + 1
            total.master = total.master + m
            total.cpu = total.cpu + c
            total.instructions = total.instructions + i
            total.self_cpu = total.self_cpu + c - frame.child_cpu
            total.self_instructions = total.self_instructions + i - frame.child_instructions
            frames[#frames] = nil
            local caller = frames[#frames]
            if caller then
                caller.child_cpu = caller.child_cpu + c
                caller.child_instructions = caller.child_instructions + i
            end
        end
    end
    if pending then
        local entry = functions[pc]
        if not entry then
            for _, region in ipairs(ranges) do
                if region[1] <= pc and pc < region[2] then
                    entry = {region[3], string.format('%s_offset_%x', region[3], pc-region[1])}
                    break
                end
            end
        end
        if entry then
            pending.name = entry[1]
            entries_called[entry[2]] = (entries_called[entry[2]] or 0) + 1
            pending.start = emu.getState()
            pending.count = instructions
            pending.child_cpu = 0
            pending.child_instructions = 0
            table.insert(frames, pending)
            totals[pending.name] = totals[pending.name] or {calls=0, master=0, cpu=0, instructions=0,
                                                            self_cpu=0, self_instructions=0}
        end
        pending = nil
    end
    local op = byte(pc)
    if op == 0x20 or op == 0x22 or op == 0xfc then
        local size = op == 0x22 and 4 or 3
        pending = {target=(pc & 0xff0000) | ((pc+size) & 0xffff), caller_sp=emu.getState()['cpu.sp']}
    end
end
local function finish(s)
    assert(not complete and not active and call_index == #expected, 'Incomplete kernel calls')
    if name == 'structures_and_tables_runtime' then assert(products == 4, 'Product count') end
    for label, count in pairs(entries_called) do
        emu.log(string.format('CALL_ENTRY %s %d', label, count))
    end
    for symbol, row in pairs(totals) do
        emu.log(string.format('FUNCTION %s %d %d %d %d %d %d', symbol, row.calls, row.master,
                              row.cpu, row.instructions, row.self_cpu, row.self_instructions))
    end
    complete = true
    emu.log(string.format('SAMPLE_DONE %d %d %d', elapsed(s, first, 0)))
    emu.breakExecution()
end
emu.addMemoryCallback(function(pc)
    if complete then return end
    if not first then
        if pc ~= main then return end
        first = emu.getState()
        assert(first['cpu.d'] == 0 and (first['cpu.ps'] & 0x38) == 0, 'Entry ABI')
        emu.log('SAMPLE_START')
        emu.breakExecution()
    end
    track_calls(pc)
    if active and pc == active.target then
        local s = emu.getState()
        local e = expected[call_index]
        local result = s['cpu.a']
        if e[3] ~= 'xa' and e[3] ~= 'adjust' then result = result | (s['cpu.x'] << 16) end
        assert(result == e[6], e[2]..' result '..result)
        assert(s['cpu.sp'] == active.s['cpu.sp']+2 and s['cpu.y'] == active.s['cpu.y'] and
               s['cpu.d'] == active.s['cpu.d'] and s['cpu.dbr'] == active.s['cpu.dbr'] and
               (s['cpu.ps'] & 0x38) == 0, e[2]..' return ABI')
        local m,c,i = elapsed(s, active.s, active.count)
        emu.log(string.format('KERNEL %s %d %d %d %d %d %d', e[2],active.a,active.b,result,m,c,i))
        active = nil
    end
    if entries[pc] then
        call_index = call_index+1
        local e = expected[call_index]
        assert(e and e[1] == pc and not active, 'Kernel call order')
        local s = emu.getState()
        local sp = s['cpu.sp']
        local ret = word(sp+1)
        local bank = s['cpu.k'] << 16
        assert(byte(bank | ((ret-2) & 0xffff)) == 0x20, 'Expected same-bank JSR')
        local a,b = s['cpu.x'],s['cpu.a']
        if e[3] == 'll' or e[3] == 'la' or e[3] == 'inventory' then a = long(sp+3) end
        if e[3] == 'll' then b = long(sp+7) end
        if e[3] == 'adjust' or (e[3] == 'inventory' and e[4] == 0) then
            local ptr = e[3] == 'adjust' and ((s['cpu.dbr'] << 16) | a) or a
            assert(word(ptr) == 20 and long(ptr+4) == 200, 'Stack item identity and price')
            local quantity = call_index == 3 and 3 or 1
            assert(word(ptr+2) == quantity, 'Stack item quantity')
        else
            assert(a == e[4], e[2]..' first operand '..a)
        end
        assert(b == e[5], e[2]..' second operand '..b)
        active = {target=bank | ((ret+1) & 0xffff), s=s, count=instructions, a=a, b=b}
    end
    if helpers[pc] then
        products = products+1
        local pair = product_operands[products]
        local a,b = long(lhs), long(rhs)
        assert(pair and ((a == pair[1] and b == pair[2]) or
               (a == pair[2] and b == pair[1])), 'Unexpected product operands')
        emu.log(string.format('PRODUCT %d %d', a,b))
    end
    if name == 'minimal' and byte(pc) == 0x80 and byte(pc+1) == 0xfe then
        visits = visits+1
        if visits == 1001 then finish(emu.getState()); return end
    elseif name == 'prompt' then
        if pc == flush_dma then dma = dma+1 end
        if pc == flush_done then
            assert(dma > 0, 'Missing display DMA')
            finish(emu.getState())
            return
        end
    elseif pc == exit then
        local s = emu.getState()
        assert(s['cpu.a'] == 0, 'Sample returned '..s['cpu.a'])
        assert(s['cpu.sp'] == top and s['cpu.y'] == first['cpu.y'] and
               s['cpu.d'] == first['cpu.d'] and s['cpu.dbr'] == first['cpu.dbr'] and
               (s['cpu.ps'] & 0x38) == 0, 'Main return ABI')
        finish(s)
        return
    end
    instructions = instructions+1
end, emu.callbackType.exec, 0, 0xffffff)
if name == 'empty-template' then
    for _, addr in ipairs({0x2100,0x802100}) do
        emu.addMemoryCallback(function(_,value)
            if first and value == 0x0f and not complete then finish(emu.getState()) end
        end, emu.callbackType.write, addr, addr)
    end
end
"""


def measure(folder, name, repetition):
    lua = make_script(folder, name)
    script = folder / 'measure.lua'
    script.write_text(lua, encoding='ascii')
    core = Core(folder / f'core-{repetition}', cache=False)
    try:
        core.load(folder / 'sample.sfc', script, lua)
        core.start()
        core.wait_for('SAMPLE_START', 30)
        core.reset_profiler()
        core.resume()
        log = core.wait_for('SAMPLE_DONE', 45)
        counts = re.search(r'SAMPLE_DONE (\d+) (\d+) (\d+)', log)
        sy = labels(folder)
        names = {a & 0x3fffff: n for n,a in sy.items() if a >= 0xc00000 and not n.startswith('cg_')}
        profile = []
        for e in core.profiler_data():
            if e.Address.Address >= 0 and e.CallCount:
                profile.append(dict(name=names.get(e.Address.Address, f'offset_{e.Address.Address:x}'),
                                    calls=e.CallCount, inclusive=e.InclusiveCycles, exclusive=e.ExclusiveCycles))
        functions = {name: dict(calls=0, master=0, cpu=0, instructions=0,
                                self_cpu=0, self_instructions=0)
                     for name, entry in application_entries(folder, sy)[0].values() if name != '_main'}

        for fn, calls, master, cpu, instructions, self_cpu, self_ins in re.findall(
                r'FUNCTION (\w+) (\d+) (\d+) (\d+) (\d+) (\d+) (\d+)', log):
            functions[fn] = dict(calls=int(calls), master=int(master), cpu=int(cpu),
                                 instructions=int(instructions), self_cpu=int(self_cpu),
                                 self_instructions=int(self_ins))

        kernels = []
        for row in re.findall(r'KERNEL (\w+) (\d+) (\d+) (\d+) (\d+) (\d+) (\d+)', log):
            kernels.append(dict(zip(('name','lhs','rhs','result','master','cpu','instructions'),
                                    (row[0], *map(int, row[1:])))))
        return dict(zip(('master','cpu','instructions'), map(int, counts.groups())),
                    kernels=kernels, functions=functions,
                    called_entries={entry: int(n) for entry, n in re.findall(r'CALL_ENTRY (\w+) (\d+)', log)},
                    profile=profile, emulator_sha256=core.dll_sha256)
    finally:
        (folder / f'run-{repetition}.log').write_text(core.log(), encoding='utf-8')
        core.close()


def checked(args, folder, filename, env):
    with (folder / filename).open('w', encoding='utf-8') as out:
        out.write(subprocess.list2cmdline(list(map(str, args))) + '\n')
        out.flush()
        subprocess.run(args, cwd=ROOT, env=env, stdout=out, stderr=subprocess.STDOUT,
                       check=True, timeout=240)


def benchmark(folder, name, compiler, backend):
    folder.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, ZICC_COMPILER=str(compiler), ZICC_IR='1' if backend == 'ir' else '0',
               ZICC_IR_VERIFY='1' if backend == 'ir' else '0')
    env.pop('ZICC_IR_FALLBACK', None)
    source = 'empty-template/main' if name == 'empty-template' else name
    src = [ROOT / 'samples' / f'{source}.c']
    if name in SPLIT:
        src.append(ROOT / 'samples' / f'{SPLIT[name]}.c')
    flags = ['--console'] if name == 'prompt' else []
    raw = folder / 'sample.raw'
    checked([sys.executable, '-B', ROOT/'tools/build-rom.py', '--keep-intermediates', *flags,
             *src, '-o', raw], folder, 'build.log', env)
    checked([ROOT/'build/romtool.exe', raw, raw.with_suffix('.sfc'), ROOT/'tests/title.txt'],
            folder, 'romtool.log', env)
    manifest = json.loads(raw.with_suffix('.allocation.json').read_text())
    if (manifest['compiler_sha256'] != digest(compiler) or manifest['source_lto'] or
            manifest['mapping'] != 'hirom' or manifest['stage'] != 1 or raw.read_bytes()[0xffd5] != 0x31):
        raise ValueError('Expected matched stage-one HiROM FastROM build')
    runs = []
    for rep in (1, 2):
        cmd = [sys.executable, '-B', __file__, '--measure', folder, name, str(rep)]
        result = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, timeout=100)
        if result.returncode:
            raise RuntimeError(result.stdout + result.stderr)
        runs.append(json.loads(result.stdout.strip().splitlines()[-1]))
    if runs[0] != runs[1]:
        raise ValueError(f'Independent runs disagree in {folder}')
    assemblies = list((Path(manifest['evidence']) / 'stage1').glob('*.s'))
    inline_labels = sorted({label for assembly in assemblies for label in re.findall(
        r'^(__inlined_\w+):', assembly.read_text(), re.M)})
    code = [unit for unit in manifest['units'] if unit['kind'] == 'code']
    row = dict(runs=runs, endpoint=ENDPOINTS.get(name,'main_exit'),
               separate_translation_units=name in SPLIT, fastrom=True, source_lto=False,
               compiler_sha256=manifest['compiler_sha256'], rom_sha256=digest(raw.with_suffix('.sfc')),
               sources=manifest['sources'], tools=manifest['tools'], linked_objects=manifest['linked_objects'],
               inline_labels=inline_labels, manifest_sha256=digest(raw.with_suffix('.allocation.json')),
               abi='Stage 1, near pointers 16 bits, far pointers 24 bits in four bytes, fixed X/A word arguments',
               assembly={p.name:digest(p) for p in assemblies}, application_bytes=sum(
                   u['size'] for u in code if u['owner']=='application'),
               linked_code_bytes=sum(u['size'] for u in code))
    dump(folder / 'result.json', row)
    return row


def compare_sample(name, backends):
    legacy, ir = backends['legacy'], backends['ir']
    baseline, actual = legacy['runs'][0], ir['runs'][0]
    changes = {metric: actual[metric] - baseline[metric]
               for metric in ('cpu', 'master', 'instructions')}

    for metric in ('application_bytes', 'linked_code_bytes'):
        changes[metric] = ir[metric] - legacy[metric]

    functions = {}

    for fn in sorted(set(baseline['functions']) | set(actual['functions'])):
        functions[fn] = {key: run['functions'].get(fn)
                         for key, run in [('legacy', baseline), ('ir', actual)]}

    if name in SPLIT:
        scope = 'Separate driver and kernel translation units, measured calls'
    elif name == 'integer_operations':
        scope = 'Whole program, integer checks fold to a constant return'
    elif name in ENDPOINTS:
        scope = 'Whole program, bounded nonreturning workload'
    else:
        scope = 'Whole program, including inlining and constant propagation'

    return dict(scope=scope, endpoint=ir['endpoint'], ir_minus_legacy=changes,
                application_calls_inclusive=functions)


def main():
    if sys.argv[1:2] == ['--measure']:
        print(json.dumps(measure(Path(sys.argv[2]), sys.argv[3], int(sys.argv[4]))))
        return
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--compiler', type=Path, default=ROOT / 'build/zicc.exe')
    parser.add_argument('--legacy-compiler', type=Path, required=True,
                        help='compiler executable from before legacy code generation was removed')
    parser.add_argument('--sample', action='append', choices=SAMPLES)
    parser.add_argument('--jobs', type=int, default=2)
    args = parser.parse_args()
    compilers = {'legacy': args.legacy_compiler.resolve(), 'ir': args.compiler.resolve()}
    for mode, compiler in compilers.items():
        if not compiler.is_file():
            parser.error(f'{mode} compiler does not exist: {compiler}')
    if digest(compilers['legacy']) == digest(compilers['ir']):
        parser.error('provide separate compiler builds for IR and legacy')
    out = args.out.resolve()
    names = args.sample or SAMPLES
    results, failures = {}, {}
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        jobs = {(name,b):pool.submit(benchmark, out/name/b, name, compilers[b], b)
                for name in names for b in ('legacy','ir')}
        for (name,b), future in jobs.items():
            try:
                row = future.result()
                results.setdefault(name,{})[b] = row
                print(f"{name} {b}: {row['runs'][0]['cpu']} CPU cycles", flush=True)
            except Exception as error:
                failures[f'{name}/{b}'] = str(error)
                print(f'FAIL {name}/{b}: {error}', flush=True)
    comparisons = {name: compare_sample(name, rows) for name, rows in results.items()
                   if 'ir' in rows and 'legacy' in rows}
    dump(out / 'comparison.json', dict(comparisons=comparisons, samples=results, failures=failures))
    if failures:
        raise SystemExit(1)


if __name__ == '__main__':
    main()
