; Independent ABI/scratch checks, plus nested calls during a real NMI
.setcpu "65816"
.importzp __dp_scratch
.a16
.i16
.export memory_preserve, __vector_nmi
.import memcpy, memset, memmove, far_memcpy, far_memmove, far_memset
.segment "BSS"
saved_sp: .res 2
nmi_count: .res 2
nmi_in_block: .res 2
buffer: .res 32
nested: .res 32
.segment "RODATA"
text: .byte 1,2,3,4,5,6,7,8
.segment "CODE"
.macro require_equal
    beq :+
    jmp failed
:
.endmacro
.macro check
    .local scratch
    cmp #.loword(buffer)
    require_equal
    cpy #$1357
    require_equal
    tsc
    cmp a:.loword(saved_sp)
    require_equal
    tdc
    require_equal
    php
    sep #$20
.a8
    pla
    and #$38
    rep #$20
.a16
    require_equal
    sep #$20
.a8
    phb
    pla
    cmp #$7E
    rep #$20
.a16
    require_equal
    ldx #$001E
scratch:
    lda z:__dp_scratch,x
    cmp #$2468
    require_equal
    dex
    dex
    bpl scratch
.endmacro
memory_preserve:
    phy
    tsc
    sta a:.loword(saved_sp)
    ldy #$1357
    ldx #$001E
    lda #$2468
@poison:
    sta z:__dp_scratch,x
    dex
    dex
    bpl @poison
    .repeat 3, count
        pea count
        lda #$12A5
        ldx #.loword(buffer)
        jsr .loword(memset)
        plx
        check
        pea count
        pea .bankbyte(text)
        pea .loword(text)
        ldx #.loword(buffer)
        jsr .loword(memcpy)
        plx
        plx
        plx
        check
    .endrepeat
    ; Far calls preserve the same machine state and return a padded far pointer
    .repeat 3, count
        pea 0
        pea count
        pea $007E
        pea .loword(buffer)
        lda #$12A5
        jsr .loword(far_memset)
        cpx #$007E
        require_equal
        .repeat 4
            plx
        .endrepeat
        check
        .repeat 2, moving
            pea 0
            pea count
            pea .bankbyte(text)
            pea .loword(text)
            pea $007E
            pea .loword(buffer)
            .if moving
                jsr .loword(far_memmove)
            .else
                jsr .loword(far_memcpy)
            .endif
            cpx #$007E
            require_equal
            .repeat 6
                plx
            .endrepeat
            check
        .endrepeat
    .endrepeat
    .repeat 2, extra
        pea 2+extra
        pea $007E
        pea $FFFE
        ldx #.loword(buffer)
        jsr .loword(memcpy)
        plx
        plx
        plx
        check
    .endrepeat
    .repeat 2, direction
        pea 8
        pea $007E
        pea .loword(buffer+direction)
        ldx #.loword(buffer+1-direction)
        jsr .loword(memmove)
        plx
        plx
        plx
        .if direction = 0
            dec a
        .endif
        check
    .endrepeat
    lda #$0201
    sta a:$0100
    lda #$0403
    sta a:$0102
    lda #$0605
    sta a:$0104
    lda #$0807
    sta a:$0106
    pea 8
    pea $0080
    pea $0100
    ldx #$0101
    jsr .loword(memmove)
    plx
    plx
    plx
    cmp #$0101
    require_equal
    lda a:$0101
    cmp #$0201
    require_equal
    lda a:$0107
    cmp #$0807
    require_equal
    lda #.loword(buffer)
    check
    ; The raw far source is outside the linked WRAM spans
    ldx #0
    lda #$5AA5
@fill_source:
    sta f:$7F0000,x
    inx
    inx
    cpx #50000
    bne @fill_source
    sep #$20
.a8
    lda f:$004210
    lda #$80
    sta f:$004200
    rep #$20
.a16
    pea 50000
    pea $007F
    pea $0000
    ldx #$3000
    jsr .loword(memcpy)
    plx
    plx
    plx
    cmp #$3000
    require_equal
    .repeat 2, moving
        stz a:.loword(nmi_in_block)
        pea 0
        .if moving
            pea 49998
        .else
            pea 49999
        .endif
        .if moving
            pea $007E
            pea $3000
            pea $007E
            pea $3002
            jsr .loword(far_memmove)
        .else
            pea $007F
            pea $0000
            pea $007E
            pea $3000
            jsr .loword(far_memcpy)
        .endif
        cpx #$007E
        require_equal
        .repeat 6
            plx
        .endrepeat
        .if moving
            dec a
            dec a
        .endif
        cmp #$3000
        require_equal
        lda a:.loword(nmi_in_block)
        bne :+
        jmp failed
:
    .endrepeat
    sep #$20
.a8
    lda #0
    sta f:$004200
    rep #$20
.a16
    lda #.loword(buffer)
    check
    lda a:.loword(nmi_in_block)
    bne :+
    jmp failed
:
    lda a:.loword(nested)
    cmp #$0101
    require_equal
    lda a:.loword(nested+1)
    cmp #$0201
    require_equal
    lda a:.loword(nested+7)
    cmp #$0807
    require_equal
    ldx #$3000
@copied:
    lda a:$0000,x
    cmp #$5AA5
    require_equal
    inx
    inx
    cpx #$F350
    bne @copied
    ; Interrupt a full-bank fill and verify every byte after nested calls
    stz a:.loword(nmi_in_block)
    sep #$20
.a8
    lda #$80
    sta f:$004200
    rep #$20
.a16
    pea 1
    pea 0
    pea $007F
    pea 0
    lda #$1A5
    jsr .loword(far_memset)
    cpx #$007F
    require_equal
    .repeat 4
        plx
    .endrepeat
    cmp #0
    require_equal
    sep #$20
.a8
    lda #0
    sta f:$004200
    rep #$20
.a16
    lda a:.loword(nmi_in_block)
    bne :+
    jmp failed
:
    lda #.loword(buffer)
    check
    ldx #0
@filled:
    lda f:$7F0000,x
    cmp #$A5A5
    require_equal
    inx
    inx
    bne @filled
    lda #0
    ply
    rts
failed:
    lda #99
    ply
    rts
__vector_nmi:
    jml nmi_body
nmi_body:
    rep #$30
    pha
    phx
    phy
    phb
    sep #$20
.a8
    lda #$7E
    pha
    plb
    lda f:$004210
    rep #$20
.a16
    lda 11,s                    ; Hardware-saved PBR: bank $00 is the MVN thunk
    and #$00FF
    bne :+
    inc a:.loword(nmi_in_block)
:
    inc a:.loword(nmi_count)
    pea 32
    lda #$AA
    ldx #.loword(nested)
    jsr .loword(memset)
    plx
    pea 8
    pea .bankbyte(text)
    pea .loword(text)
    ldx #.loword(nested)
    jsr .loword(memcpy)
    plx
    plx
    plx
    pea 8
    pea $007E
    pea .loword(nested)
    ldx #.loword(nested+1)
    jsr .loword(memmove)
    plx
    plx
    plx
    pea 0
    pea 32
    pea $007E
    pea .loword(nested)
    lda #$AA
    jsr .loword(far_memset)
    .repeat 4
        plx
    .endrepeat
    pea 0
    pea 8
    pea .bankbyte(text)
    pea .loword(text)
    pea $007E
    pea .loword(nested)
    jsr .loword(far_memcpy)
    .repeat 6
        plx
    .endrepeat
    pea 0
    pea 8
    pea $007E
    pea .loword(nested)
    pea $007E
    pea .loword(nested+1)
    jsr .loword(far_memmove)
    .repeat 6
        plx
    .endrepeat
    plb
    ply
    plx
    pla
    rti
