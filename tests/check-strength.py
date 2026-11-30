"""Differential checks and a controlled on/off timing for loop cursors."""
import os
import argparse,importlib.util,json,re,subprocess,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1];OUT=Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'strength-check'
spec=importlib.util.spec_from_file_location('support',Path(__file__).with_name('check-compiler.py'));support=importlib.util.module_from_spec(spec);spec.loader.exec_module(support)
CASES={
 'copies_continue':'''int run(int *p){int i,j,total=0;for(i=0;i<4;i++){total+=p[i];j=i;total+=p[j];if(i==1)continue;total+=i;}return total*10+i;}int main(void){int a[4];a[0]=2;a[1]=4;a[2]=6;a[3]=8;return run(a)!=454;}''',
 'descending_result':'''int run(int *p){int i=3,old,total=0;while(i>=0){total+=p[i];old=i--;if(old!=i+1)return -1;}return total*10+i+1;}int main(void){int a[4];a[0]=3;a[1]=5;a[2]=7;a[3]=11;return run(a)!=260;}''',
 'steps_break':'''int run(int *p){int i,total=0;for(i=0;i<6;i+=2)total+=p[i];for(i=4;i>=0;i-=2)total+=p[i];if(i!=-2)return -1;for(i=0;i<6;i++){total+=p[i];if(i==2)break;}return total*10+i;}int main(void){int a[6];a[0]=1;a[1]=2;a[2]=3;a[3]=4;a[4]=5;a[5]=6;return run(a)!=242;}''',
 'multiple_widths':'''int main(void){int a[4],i;long b[4],total=0;for(i=0;i<4;i++){a[i]=i+1;b[i]=(long)(i+1)*10L;total+=a[i]+b[i];}if(i!=4||total!=110L)return 1;return 0;}''',
 'nonlinear_update':'''int run(int *p){int i,total=0;for(i=1;i<5;i*=2)total+=p[i];return total*10+i;}int main(void){int a[5];a[0]=1;a[1]=2;a[2]=3;a[3]=4;a[4]=5;return run(a)!=108;}''',
 'value_contexts':'''int observe(int x){return x;}int run(int *p){int i=0,j=0,n=0;while(i<3){n+=p[i];j=i++;if(observe(j)!=i-1)return 1;}if(i!=3||j!=2)return 2;i=1;n+=p[i];if((i=2)!=2)return 3;n+=p[i];if(++i!=3||i--!=3||i!=2)return 4;if(p[i]!=6)return 5;j=1;i=j+1;n+=p[i];n+=p[j];return n!=32;}int main(void){int a[4];a[0]=2;a[1]=4;a[2]=6;a[3]=8;return run(a);}''',
 'recursive':'''int run(int *p,int depth){int i,total=0;for(i=0;i<3;i++){total+=p[i];if(depth>0)total+=run(p,depth-1);}return total;}int main(void){int a[3];a[0]=1;a[1]=2;a[2]=3;return run(a,2)!=78;}''',
 'parameter_index':'''int run(int *p,int start,int count){int total=0;while(start<count){total+=p[start];start++;}return total*10+start;}int main(void){int a[4];a[0]=3;a[1]=5;a[2]=7;a[3]=11;if(run(a,1,4)!=234)return 1;if(run(a,2,2)!=2)return 2;return 0;}''',
 'unsigned_wrap':'''int main(void){int a[2],k=0,total=0;unsigned short i=65535U;a[0]=9;a[1]=13;while(k<3){++i;if(i<2)total+=a[i];k++;}if(i!=2||total!=22)return 1;return 0;}''',
 'escaped_index':'''int *escaped;void bump(int *p){escaped=p;++*p;}int run(int *p){int i=0,total=0;while(i<3){total+=p[i];bump(&i);}escaped=0;return total;}int main(void){int a[3];a[0]=1;a[1]=2;a[2]=3;return run(a)!=6;}''',
 'mutated_base':'''int run(int *p,int *q){int i,total=0;for(i=0;i<2;i++){total+=p[i];p=q;}return total;}int main(void){int a[2],b[2];a[0]=1;a[1]=2;b[0]=10;b[1]=20;return run(a,b)!=21;}''',
 'escaped_base':'''int **escaped;void swap(int **where,int *next){escaped=where;*where=next;}int run(int *p,int *q){int i,total=0;for(i=0;i<2;i++){total+=p[i];swap(&p,q);}escaped=0;return total;}int main(void){int a[2],b[2];a[0]=1;a[1]=2;b[0]=10;b[1]=20;return run(a,b)!=21;}''',
}

_FLOAT_EXPORTS = None
_INTEGER_EXPORTS = None


def _runtime_exports():
 global _FLOAT_EXPORTS, _INTEGER_EXPORTS
 if _FLOAT_EXPORTS is None:
  def exports(path):
   return {name.strip() for row in re.findall(r'^\.export (.*)$',path.read_text(),re.M) for name in row.split(',')}
  _FLOAT_EXPORTS={name for p in (ROOT/'runtime/ieee32').glob('f*32.s') for name in exports(p)}
  _INTEGER_EXPORTS={name for p in (ROOT/'runtime/integers').glob('*.s') for name in exports(p)}
 return _FLOAT_EXPORTS, _INTEGER_EXPORTS


def build(name,source,enabled,indexed_dpage=False,extra_objects=(),branch_relaxation=True,debug_symbols=False,divmod_reuse=True,register_loops=True,required_imports=(),compiler=None,dp_counters=True,unroll=True,dp_homes=True,extra_flags=()):
 suffix='on' if enabled else 'off';stem=OUT/(name+'_'+suffix);cfile=stem.with_suffix('.c');cfile.write_text(source,encoding='ascii')
 command=[compiler or ROOT/'build/zicc.exe',cfile,'-o',stem.with_suffix('.s')]
 if not dp_counters:command.append('--no-dp-counters')
 if not dp_homes:command.append('--no-dp-homes')
 command+=list(extra_flags)
 if not unroll:command.append('--no-loop-unroll')
 if not enabled:command.append('--no-strength-reduction')
 if not indexed_dpage:command.append('--no-indexed-dpage')
 if not branch_relaxation:command.append('--no-branch-relaxation')
 if not divmod_reuse:command.append('--no-divmod-reuse')
 if not register_loops:command.append('--no-register-loops')
 support.run(command)
 assembly=stem.with_suffix('.s').read_text()
 imports=set(re.findall(r'^\.import (\S+)$',assembly,re.M))|set(required_imports)
 float_exports, integer_exports = _runtime_exports()
 floating=bool(imports&float_exports)
 runtime=[]
 if floating:runtime+=[ROOT/'build/arithmetic.o',ROOT/'build/ieee_engine.o']
 else:runtime.append(ROOT/'build/dp-scratch.o')
 if imports&integer_exports:runtime.append(ROOT/'build/integers.o')
 support.run([support.CC65/'ca65.exe','--cpu','65816','-g','-o',stem.with_suffix('.o'),stem.with_suffix('.s')])
 support.run([support.CC65/'ld65.exe','-C',ROOT/'linker/lorom32.cfg','-m',stem.with_suffix('.map'),'--dbgfile',stem.with_suffix('.dbg'),'-Ln',stem.with_suffix('.labels'),'-o',stem.with_suffix('.raw'),ROOT/'build/startup.o',stem.with_suffix('.o'),*runtime,*extra_objects,ROOT/'build/nmi.o',ROOT/'build/vectors.o',ROOT/'build/rom_header.o'])
 support.run([ROOT/'build/romtool.exe',stem.with_suffix('.raw'),stem.with_suffix('.sfc'),ROOT/'tests/title.txt'])
 if debug_symbols:support.run(['powershell','-NoProfile','-ExecutionPolicy','Bypass','-File',ROOT/'tools/labels-to-sym.ps1','-InputPath',stem.with_suffix('.labels'),'-OutputPath',stem.with_suffix('.sym')])
 labels={n.removeprefix('_'):int(a,16) for a,n in re.findall(r'^al (\w+) \.(\S+)$',stem.with_suffix('.labels').read_text(),re.M)}
 lua=stem.with_suffix('.lua');lua.write_text(f'''local start=0
emu.addMemoryCallback(function()
 local entry=emu.getState()
 start=entry.masterClock
 local pc=emu.read16(((entry['cpu.sp']+1)&0x1ffff),emu.memType.snesWorkRam,false)
 local bank=emu.read(((entry['cpu.sp']+3)&0x1ffff),emu.memType.snesWorkRam,false)
 local target=(bank<<16)|((pc+1)&0xffff)
 emu.addMemoryCallback(function()
 local state=emu.getState()
 if state['cpu.a']~=0 or state['cpu.sp']~=0x04ff then error('return/stack failure: '..state['cpu.a']) end
 emu.log('CLOCKS '..(state.masterClock-start))
 print('PASS CLOCKS '..(state.masterClock-start));emu.stop(0)
 end,emu.callbackType.exec,target,target)
end,emu.callbackType.exec,{labels['main']},{labels['main']})
''',encoding='ascii')
 result=support.run([support.mesen_executable(OUT),'--testRunner','--doNotSaveSettings','--timeout=60',stem.with_suffix('.sfc'),lua], timeout=70)
 assert 'PASS CLOCKS' in result.stdout,result.stdout
 code_bytes=int(re.search(r'^CODE\s+\w+\s+\w+\s+(\w+)',stem.with_suffix('.map').read_text(),re.M)[1],16)
 return dict(master_clocks=int(re.search(r'PASS CLOCKS (\d+)',result.stdout)[1]),code_bytes=code_bytes,assembly=stem.with_suffix('.s').read_text())

def _is_batch_safe(assembly, extra_objects, debug_symbols):
    if extra_objects or debug_symbols:
        return False

    for line in assembly.splitlines():
        stripped = line.strip()

        if stripped.startswith('.export __vector_') or stripped.startswith('.export __nmi_entry'):
            return False

        if 'main_exit' in stripped and not stripped.startswith('.import '):
            return False

    return True


def _strip_for_scope(assembly):
    imports = []
    importzps = []
    body = []

    for line in assembly.splitlines():
        stripped = line.strip()

        if stripped.startswith('.setcpu '):
            continue

        if stripped.startswith('.importzp '):
            importzps.append(stripped)
            continue

        if stripped.startswith('.import '):
            imports.append(stripped)
            continue

        if stripped.startswith('.export ') or stripped.startswith('.exportzp '):
            continue

        body.append(line)

    return imports, importzps, '\n'.join(body)


def _run_harness_chunk(chunk_name, items):
    stem = OUT / chunk_name
    all_imports = set()
    all_importzps = set()
    required_imports = set()
    scoped_blocks = []

    for idx, item in enumerate(items):
        imports, importzps, body = _strip_for_scope(item['assembly'])
        all_imports.update(imports)
        all_importzps.update(importzps)
        required_imports.update(item['required_imports'])
        scoped_blocks.append(
            f'.segment "CODE"\n.export __case_{idx}_code_begin, __case_{idx}_code_end\n'
            f'__case_{idx}_code_begin:\n'
            f'.scope __case_{idx}\n.a16\n.i16\n{body}\n.endscope\n'
            f'.segment "CODE"\n__case_{idx}_code_end:\n'
        )

    import_names = set(required_imports)

    for line in all_imports:
        for sym in line.removeprefix('.import ').split(','):
            import_names.add(sym.strip().split(':')[0].strip())

    float_exports, integer_exports = _runtime_exports()
    floating = bool(import_names & float_exports)
    runtime = [ROOT / 'build/arithmetic.o', ROOT / 'build/ieee_engine.o'] if floating else [ROOT / 'build/dp-scratch.o']

    if import_names & integer_exports:
        runtime.append(ROOT / 'build/integers.o')

    lines = ['.setcpu "65816"', '.a16', '.i16']
    lines.extend(sorted(all_imports))
    lines.extend(sorted(all_importzps))
    lines.extend(scoped_blocks)
    lines.append('.segment "CODE"')
    lines.append('.a16')
    lines.append('.i16')
    lines.append('.export _main, __harness_done')

    for idx in range(len(items)):
        lines.append(f'.export __case_{idx}_entry, __case_{idx}_ret')
        lines.append(f'__case_{idx}_entry = __case_{idx}::_main')

    lines.append('_main:')

    for idx in range(len(items)):
        lines.append('    lda #$0000')
        lines.append('    tax')
        lines.append('    tay')
        lines.append(f'    jsl __case_{idx}::_main')
        lines.append(f'__case_{idx}_ret:')
        lines.append('    cmp #$0000')
        lines.append(f'    beq __case_{idx}_ok')
        lines.append(f'    jmp __case_{idx}_fail')
        lines.append(f'__case_{idx}_ok:')

    lines.append('__harness_done:')
    lines.append('    lda #$0000')
    lines.append('    rtl')

    for idx in range(len(items)):
        lines.append(f'__case_{idx}_fail:')
        lines.append(f'    lda #${idx + 1:04X}')
        lines.append('    rtl')

    harness_asm = stem.with_suffix('.s')
    harness_asm.write_text('\n'.join(lines) + '\n', encoding='ascii')
    support.run([support.CC65 / 'ca65.exe', '--cpu', '65816', '-g', '-o', stem.with_suffix('.o'), harness_asm])
    support.run([
        support.CC65 / 'ld65.exe', '-C', ROOT / 'linker/lorom32.cfg', '-m', stem.with_suffix('.map'),
        '--dbgfile', stem.with_suffix('.dbg'), '-Ln', stem.with_suffix('.labels'), '-o', stem.with_suffix('.raw'),
        ROOT / 'build/startup.o', stem.with_suffix('.o'), *runtime,
        ROOT / 'build/nmi.o', ROOT / 'build/vectors.o', ROOT / 'build/rom_header.o',
    ])
    support.run([ROOT / 'build/romtool.exe', stem.with_suffix('.raw'), stem.with_suffix('.sfc'), ROOT / 'tests/title.txt'])
    labels = {
        n.removeprefix('_'): int(a, 16)
        for a, n in re.findall(r'^al (\w+) \.(\S+)$', stem.with_suffix('.labels').read_text(), re.M)
    }

    lua_lines = ['local starts, sps, clocks = {}, {}, {}']

    for idx, item in enumerate(items):
        entry_addr = labels[f'_case_{idx}_entry']
        ret_addr = labels[f'_case_{idx}_ret']
        safe_name = item['name'].replace("'", '')
        lua_lines.append(
            f'emu.addMemoryCallback(function() local s=emu.getState(); starts[{idx}]=s.masterClock; '
            f'sps[{idx}]=s["cpu.sp"]+3 end, emu.callbackType.exec, {entry_addr}, {entry_addr})'
        )
        lua_lines.append(
            f'emu.addMemoryCallback(function() local s=emu.getState(); '
            f'if s["cpu.a"]~=0 or s["cpu.sp"]~=sps[{idx}] then '
            f'error("case {safe_name} failed: a="..s["cpu.a"].." sp="..s["cpu.sp"].." expected="..sps[{idx}]) end; '
            f'clocks[{idx}]=s.masterClock-starts[{idx}] end, emu.callbackType.exec, {ret_addr}, {ret_addr})'
        )

    done_addr = labels['_harness_done']
    lua_lines.append(
        f'emu.addMemoryCallback(function() local parts={{}}; '
        f'for i=0,{len(items) - 1} do parts[#parts+1]=i.."="..tostring(clocks[i]) end; '
        f'print("PASS CLOCKS "..table.concat(parts," ")); emu.stop(0) '
        f'end, emu.callbackType.exec, {done_addr}, {done_addr})'
    )
    lua = stem.with_suffix('.lua')
    lua.write_text('\n'.join(lua_lines) + '\n', encoding='ascii')
    result = support.run([
        support.mesen_executable(OUT), '--testRunner', '--doNotSaveSettings', '--timeout=60',
        stem.with_suffix('.sfc'), lua,
    ], timeout=70)
    match = re.search(r'PASS CLOCKS ([^\r\n]+)', result.stdout)
    assert match, result.stdout
    clock_map = {}

    for token in match.group(1).split():
        k, v = token.split('=', 1)
        clock_map[int(k)] = int(v)

    results = {}

    for idx, item in enumerate(items):
        code_bytes = labels[f'_case_{idx}_code_end'] - labels[f'_case_{idx}_code_begin']

        for key in item['keys']:
            results[key] = dict(
                master_clocks=clock_map[idx],
                code_bytes=code_bytes,
                assembly=item['assemblies'][key],
            )

    return results


def build_batch(batch_name, cases, *, max_cases=16, max_asm_chars=100000):
    """Compile cases independently with zicc, then link and run them in multi-test ROM harnesses."""
    results = {}
    safe_items = []
    dedup_map = {}

    for idx, spec in enumerate(cases):
        key = spec.get('key', spec['name'])
        name = spec['name']
        source = spec['source']
        enabled = spec.get('enabled', True)
        extra_objects = spec.get('extra_objects', ())
        debug_symbols = spec.get('debug_symbols', False)
        suffix = 'on' if enabled else 'off'
        stem = OUT / (name + '_' + suffix)
        cfile = stem.with_suffix('.c')
        cfile.write_text(source, encoding='ascii')
        command = [spec.get('compiler') or ROOT / 'build/zicc.exe', cfile, '-o', stem.with_suffix('.s')]

        if not spec.get('dp_counters', True):
            command.append('--no-dp-counters')

        if not spec.get('dp_homes', True):
            command.append('--no-dp-homes')

        command += list(spec.get('extra_flags', ()))

        if not spec.get('unroll', True):
            command.append('--no-loop-unroll')

        if not enabled:
            command.append('--no-strength-reduction')

        if not spec.get('indexed_dpage', False):
            command.append('--no-indexed-dpage')

        if not spec.get('branch_relaxation', True):
            command.append('--no-branch-relaxation')

        if not spec.get('divmod_reuse', True):
            command.append('--no-divmod-reuse')

        if not spec.get('register_loops', True):
            command.append('--no-register-loops')

        support.run(command)
        assembly = stem.with_suffix('.s').read_text()

        if not _is_batch_safe(assembly, extra_objects, debug_symbols):
            results[key] = build(
                name, source, enabled,
                indexed_dpage=spec.get('indexed_dpage', False),
                extra_objects=extra_objects,
                branch_relaxation=spec.get('branch_relaxation', True),
                debug_symbols=debug_symbols,
                divmod_reuse=spec.get('divmod_reuse', True),
                register_loops=spec.get('register_loops', True),
                required_imports=spec.get('required_imports', ()),
                compiler=spec.get('compiler'),
                dp_counters=spec.get('dp_counters', True),
                unroll=spec.get('unroll', True),
                dp_homes=spec.get('dp_homes', True),
                extra_flags=spec.get('extra_flags', ()),
            )
            continue

        unit_tag = re.sub(r'[^A-Za-z0-9_]', '_', stem.stem)
        norm_asm = '\n'.join(
            line for line in assembly.splitlines() if not line.startswith('; Source:')
        ).replace(unit_tag, '__UNIT__')
        dedup_key = (norm_asm, tuple(sorted(spec.get('required_imports', ()))))
        existing = dedup_map.get(dedup_key)

        if existing is not None:
            existing['keys'].append(key)
            existing['assemblies'][key] = assembly
            continue

        item = dict(
            keys=[key],
            assemblies={key: assembly},
            name=name,
            assembly=assembly,
            required_imports=spec.get('required_imports', ()),
        )
        dedup_map[dedup_key] = item
        safe_items.append(item)

    chunks = []
    current = []
    current_chars = 0

    for item in safe_items:
        size = len(item['assembly'])

        if current and (len(current) >= max_cases or current_chars + size > max_asm_chars):
            chunks.append(current)
            current = []
            current_chars = 0

        current.append(item)
        current_chars += size

    if current:
        chunks.append(current)

    for chunk_idx, chunk in enumerate(chunks):
        chunk_results = _run_harness_chunk(f'{batch_name}_harness_{chunk_idx}', chunk)
        results.update(chunk_results)

    return results


def main():
 parser=argparse.ArgumentParser();parser.add_argument('--list-parts',action='store_true');parser.add_argument('--part',choices=('core','affine-loops','dp-counters','loop-unroll'));args=parser.parse_args()
 if args.list_parts:print(json.dumps(['core','affine-loops','dp-counters','loop-unroll']));return
 if args.part and args.part!='core':
  support.run([sys.executable,ROOT/('tests/check-'+args.part+'.py')],timeout=600);return
 OUT.mkdir(parents=True, exist_ok=True);report={}
 legacy=os.environ.get('ZICC_IR')!='1'
 batch_specs = []
 for name,source in CASES.items():
  host=OUT/(name+'-host.c');host.write_text(source,encoding='ascii');exe=OUT/(name+'-host.exe')
  support.run([ROOT/'tools/msvc.cmd','/nologo','/std:c17','/O2','/Fo'+str(OUT/(name+'-host.obj')),'/Fe'+str(exe),host])
  assert subprocess.run([str(exe)],timeout=60).returncode==0,name
  for k in ('off','on'):
   batch_specs.append(dict(key=(name, k), name=name, source=source, enabled=(k=='on')))
 batch_results = build_batch('strength_cases', batch_specs)
 for name in CASES:
  pair={k:batch_results[(name, k)] for k in ('off','on')}
  if legacy:
   expected_cursor=name not in ('escaped_index','mutated_base','escaped_base')
   assert ('; strength cursor' in pair['on']['assembly'])==expected_cursor,name
  report[name]={k:dict(master_clocks=v['master_clocks']) for k,v in pair.items()}
  print('PASS '+name,flush=True)
 source=(ROOT/'samples/insertion_sort.c').read_text()
 pair={k:build('insertion_sort',source,k=='on') for k in ('off','on')}
 if legacy:
  before=pair['off']['assembly'].split('_insertion_sort:',1)[1].split('__size_insertion_sort',1)[0]
  after=pair['on']['assembly'].split('_insertion_sort:',1)[1].split('__size_insertion_sort',1)[0]
  assert re.search(r'^\s+asl a$',before,re.M) and not re.search(r'^\s+asl a$',after,re.M)
  assert 'strength cursor values[i]' in after and 'strength cursor values[j]' in after
 report['insertion_sort']={k:dict(master_clocks=v['master_clocks']) for k,v in pair.items()}
 (OUT/'results.json').write_text(json.dumps(report,indent=2),encoding='utf-8')
 print('PASS insertion_sort: '+str(report['insertion_sort']),flush=True)
 if args.part:return
 support.run([sys.executable,ROOT/'tests/check-affine-loops.py'],timeout=240)
 support.run([sys.executable,ROOT/'tests/check-dp-counters.py'],timeout=240)
 support.run([sys.executable,ROOT/'tests/check-loop-unroll.py'],timeout=240)

if __name__=='__main__':main()
