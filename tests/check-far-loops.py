"""Compare loops over bytes and structures in far memory, compiling the loops separately from their callers."""
import os
import argparse, hashlib, importlib.util, json, re, sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location('compiler',ROOT/'tests/check-compiler.py')
c=importlib.util.module_from_spec(spec);spec.loader.exec_module(c)
c.OUT=Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'far-loop-check';c.OUT.mkdir(parents=True,exist_ok=True)
parser=argparse.ArgumentParser();parser.add_argument('--baseline',type=Path);args=parser.parse_args()
report={}
assemblies={}
for mode in (('optimized','unoptimized','baseline') if args.baseline else ('optimized','unoptimized')):
    stem=c.OUT/(mode+'_kernel')
    command=[args.baseline if mode=='baseline' else ROOT/'build/zicc.exe',ROOT/'tests/far_loop_kernels.c','-o',stem.with_suffix('.s')]
    if mode=='unoptimized':command+=['--no-register-loops','--no-strength-reduction']
    c.run(command)
    asm=stem.with_suffix('.s').read_text()
    assemblies[mode] = asm
    c.run([c.CC65/'ca65.exe','--cpu','65816','-g','-o',stem.with_suffix('.o'),stem.with_suffix('.s')])
    _,rom,labels=c.compile_case(mode,(ROOT/'tests/far_loop_driver.c').read_text(),extra_objects=[stem.with_suffix('.o'),ROOT/'build/arithmetic.o',ROOT/'build/integers.o',ROOT/'build/ieee_engine.o'])
    report[mode]=c.emulate(rom,labels,0)
    report[mode]+=c.run([sys.executable,ROOT/'tests/check-libc.py','--pal-rom',rom],timeout=90).stdout
    print('PASS far loops '+mode+' NTSC/PAL')


def check_ir_loops(asm, optimized):
    def body(name):
        return asm.split('_' + name + ':\n', 1)[1].split('__size_' + name, 1)[0]

    def indexed(text, opcode):
        return re.findall(r'^    ' + opcode + r' \[([^\]]+)\],y$', text, re.M)

    if not optimized:
        for name in ('copy_far', 'bounded_copy', 'reverse_far', 'affine_far', 'scan_far'):
            assert not indexed(body(name), 'lda'), name

        return

    for name in ('copy_far', 'reordered_copy', 'end_copy', 'copy_next'):
        text = body(name)
        assert indexed(text, 'lda') and '    iny\n' in text, name
        assert re.search(r'^    sta a:\S+,x$', text, re.M), name
        assert not re.search(r'^    (?:pei|pha|phx)\b', text, re.M), name

    assert len(set(indexed(body('copy_next'), 'lda'))) == 2, 'current and next source bytes'

    for name in ('affine_far', 'scan_far', 'equal_far'):
        text = body(name)
        assert len(indexed(text, 'lda')) == 1 and '    iny\n' in text, name
        assert re.search(r'^    iny\n    bne ', text, re.M), name

    assert indexed(body('equal_far'), 'cmp'), 'compare the second stream using the same index'

    for name in ('bounded_copy', 'reverse_far', 'fill_far', 'swap_far'):
        text = body(name)
        assert indexed(text, 'sta'), name

        if name != 'fill_far':
            assert indexed(text, 'lda'), name

    assert '    dey\n    bne ' in body('reverse_far'), 'descending count and byte offset'
    assert len(set(indexed(body('swap_far'), 'sta'))) == 2, 'write both streams in order'
    stride_two = body('double_step')
    assert '    lda [' in stride_two and 'adc #$0002' in stride_two, 'two-byte source stride'

    for name in ('reduce_far', 'shared_far'):
        fields = re.findall(r'^    lda \[([^\]]+)\](?:,y)?$', body(name), re.M)
        assert len(fields) == 3 and len(set(fields)) == 1, name
        assert 'ldy #$0002' in body(name) and 'ldy #$0004' in body(name), name

    assert '__mul32' not in body('shared_far') and '__mul32' not in body('scaled_far_address'), 'inline far strides'
    reduction = body('reduce_far')
    exit_before_step = re.search(r'^    dey\n    beq (\w+)\n    lda [^\n]+\n    clc\n    adc #\$0006\n'
                                 r'[\s\S]*?^\1 = \*$', reduction, re.M)
    assert exit_before_step, 'counted far reduction skips the unused final cursor step'
    assert len(indexed(body('expand_far_words'), 'lda')) == 1, 'read each sentinel byte once'
    wrapper = body('draw_wrapper_words')
    assert len(indexed(wrapper, 'lda')) == 1 and 'inlined call: draw_wrapper_words' in wrapper, 'wrapper'
    assert not re.search(r'js[lr].*write_wrapper_words', wrapper), 'wrapper call'

    rows = body('merge_far_rows')
    near_updates = re.findall(r'^    ora (a:\S+,[xy]|\(\S+\))\n    sta \1$', rows, re.M)
    assert rows.count('    lda [') == 2 and len(near_updates) == 2, 'two far/near rows'

    # Each row reads the fixed font directly and combines it with the near buffer
    for name, font_reads in (('merge_fixed_rows', 4), ('merge_fixed_switch', 10), ('merge_bounded_switch', 4)):
        text = body(name)
        assert len(re.findall(r'^    (?:lda|ora) f:[^\n]*fixed_font[^\n]*,x$', text, re.M)) == font_reads, name
        assert re.search(r'^    sta a:\S+,[xy]$', text, re.M), name

    assert 'and #$0003' in body('merge_bounded_switch'), 'bounded tile index'
    for name in ('pointer_value', 'return_far_pointer'):
        nullable = body(name)
        assert 'ldx #$007E' in nullable and 'ldx #$0000' in nullable, name
        assert re.search(r'^    b(?:eq|ne) ', nullable, re.M), name
        assert not re.search(r'^    (?:sta|stx) ', nullable, re.M), name

    assert 'ora #$FF00' in body('signed_mixed'), 'preserve signed byte promotion'


for mode, asm in assemblies.items():
    if os.environ.get('ZICC_IR') == '1' and mode != 'baseline':
        check_ir_loops(asm, mode == 'optimized')
        continue

    if mode=='optimized':
        assert asm.count('; far byte loop:')==12,asm
        assert asm.count('; far byte loop: indexed Y')==9,asm
        for name in ('reverse_far','copy_next','double_step'):
            body=asm.split('_'+name+':',1)[1].split('__size_'+name,1)[0]
            assert '; far byte loop: private DP cursors' in body,name
        assert '; far counted reduction:' in asm and '; shared far element address' in asm
        expanded=asm.split('; bounded far sentinel word loop:',1)[1].split('__size_expand_far_words',1)[0]
        assert expanded.count('    lda [__arith_lhs]')==1
        rows=asm.split('_merge_far_rows:',1)[1].split('__size_merge_far_rows',1)[0]
        assert '; retained far/near word rows: 2 rows' in rows
        assert '; compact wrapping word rows' in rows
        assert '    ora a:$0080,x' in rows and '    cmp #$FF7A' in rows
        wrapper=asm.split('_draw_wrapper_words:',1)[1].split('__size_draw_wrapper_words',1)[0]
        assert 'inlined call: draw_wrapper_words' in wrapper
        assert '; bounded far sentinel word loop:' in wrapper
        assert not any('write_wrapper_words' in line for line in wrapper.splitlines() if 'jsr' in line)
        fixed=asm.split('_merge_fixed_rows:',1)[1].split('__size_merge_fixed_rows',1)[0]
        assert '; fixed font and buffer offsets' in fixed and '; compact wrapping word rows' in fixed
        assert 'lda f:' in fixed and 'ora a:.loword(_fixed_tiles+$0002),y' in fixed
        switch=asm.split('_merge_fixed_switch:',1)[1].split('__size_merge_fixed_switch',1)[0]
        assert '; fixed word-row switch: 5 cases' in switch
        assert switch.count('    cpx #$0009')==1
        assert switch.count('; shared wrapping word rows')==2
        assert '; compact wrapping word rows' not in switch
        bounded=asm.split('_merge_bounded_switch:',1)[1].split('__size_merge_bounded_switch',1)[0]
        assert '; fixed word-row switch: 2 cases' in bounded
        assert '    cpx' not in bounded and 'wrapping word rows' not in bounded
        copied=asm.split('_copy_far:',1)[1].split('__size_copy_far',1)[0]
        assert '    pei' not in copied and '    phx' not in copied and '    pha' not in copied
        equal=asm.split('_equal_far:',1)[1].split('__size_equal_far',1)[0]
        assert equal.count('    lda [$02],y')==1
        nullable=asm.split('_pointer_value:',1)[1].split('__size_pointer_value',1)[0]
        assert '    cmp #0' in nullable and '    ldx #$0000' in nullable
        mixed=asm.split('_signed_mixed:' ,1)[1].split('__size_signed_mixed',1)[0]
        assert '; far byte loop:' not in mixed
    elif mode=='unoptimized':
        assert '; far byte loop:' not in asm and '; far counted reduction:' not in asm
        assert '; fixed word-row switch:' not in asm

report['sha256']={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in [ROOT/'build/zicc.exe',ROOT/'build/integers.o',ROOT/'tests/far_loop_kernels.c',ROOT/'tests/far_loop_driver.c']}
(c.OUT/'results.json').write_text(json.dumps(report,indent=2)+'\n')
