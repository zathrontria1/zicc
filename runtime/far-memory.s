; Far pointers occupy padded four-byte stack slots, return in A/X
.setcpu "65816"
.a16
.i16
.macpack longbranch
.export far_memcpy, far_memmove, far_memset
.ifndef LIBC_RETURN_EXTRA
LIBC_RETURN_EXTRA = 0
.endif
.segment "CODE"
; Private frame: executable thunk, cursors, remaining count, chunk, direction, seed
DST = 5
DBANK = 7
SRC = 9
SBANK = 11
COUNT = 13
HIGH = 15
CHUNK = 17
BACK = 19
SEED = 21
ARG = 28 + LIBC_RETURN_EXTRA

.macro frame
    tax
    phy
    phb
    tsc
    sec
    sbc #22
    tcs
    txa
.endmacro

.macro invoke
    .local resume
    ; Execute the private MVN/MVP in bank zero, then return to this code bank
    phk
    pea .loword(resume-1)
    sep #$20
.a8
    lda #0
    pha
    rep #$20
.a16
    tsc
    clc
    adc #4
    pha
    lda SRC+6,s
    tax
    lda DST+6,s
    tay
    lda CHUNK+6,s
    rtl
resume:
.endmacro

far_memcpy:
    frame
    lda #0
    sta BACK,s
    brl setup
far_memmove:
    frame
    lda #1
    sta BACK,s
setup:
    lda ARG,s
    sta DST,s
    lda ARG+2,s
    and #$00FF
    sta DBANK,s
    lda ARG+4,s
    sta SRC,s
    lda ARG+6,s
    and #$00FF
    sta SBANK,s
    lda ARG+8,s
    sta COUNT,s
    lda ARG+10,s
    sta HIGH,s
    ora COUNT,s
    jeq done
    lda BACK,s
    beq forward
    ; Compare the physical addresses, then test destination-source < count
    lda DST,s
    sec
    sbc SRC,s
    sta CHUNK,s
    lda DBANK,s
    sbc SBANK,s
    bcc forward
    tax
    ora CHUNK,s
    jeq done
    txa
    cmp HIGH,s
    bcc backward
    bne forward
    lda CHUNK,s
    cmp COUNT,s
    bcs forward
backward:
    ; Start at the last byte of each range, with carry into the bank
    .repeat 2, cursor
        clc
        lda DST+cursor*4,s
        adc COUNT,s
        sta DST+cursor*4,s
        lda DBANK+cursor*4,s
        adc HIGH,s
        sta DBANK+cursor*4,s
        lda DST+cursor*4,s
        sec
        sbc #1
        sta DST+cursor*4,s
        lda DBANK+cursor*4,s
        sbc #0
        and #$00FF
        sta DBANK+cursor*4,s
    .endrepeat
    lda #$0044
    sta 1,s
    bra copy_loop
forward:
    lda #0
    sta BACK,s
    lda #$0054
    sta 1,s
copy_loop:
    ; Store count-minus-one, so a full bank is represented by $FFFF
    lda SRC,s
    pha
    lda BACK+2,s
    tax
    pla
    cpx #0
    bne :+
    eor #$FFFF
:
    sta CHUNK,s
    lda DST,s
    cpx #0
    bne :+
    eor #$FFFF
:
    cmp CHUNK,s
    bcs :+
    sta CHUNK,s
:
    lda HIGH,s
    bne :+
    lda COUNT,s
    dec a
    cmp CHUNK,s
    bcs :+
    sta CHUNK,s
:
    sep #$20
.a8
    lda DBANK,s
    sta 2,s
    lda SBANK,s
    sta 3,s
    lda #$6B
    sta 4,s
    rep #$20
.a16
    invoke
    txa
    sta SRC,s
    tya
    sta DST,s
    lda BACK,s
    bne retreat
    ; MVN leaves zero when its cursor reaches the next bank
    txa
    bne :+
    lda SBANK,s
    inc a
    and #$00FF
    sta SBANK,s
:
    tya
    bne subtract
    lda DBANK,s
    inc a
    and #$00FF
    sta DBANK,s
    bra subtract
retreat:
    cpx #$FFFF
    bne :+
    lda SBANK,s
    dec a
    and #$00FF
    sta SBANK,s
:
    cpy #$FFFF
    bne subtract
    lda DBANK,s
    dec a
    and #$00FF
    sta DBANK,s
subtract:
    ; Subtract in two steps to retain the carry for full-bank chunks
    sec
    lda COUNT,s
    sbc CHUNK,s
    sta COUNT,s
    lda HIGH,s
    sbc #0
    sta HIGH,s
    sec
    lda COUNT,s
    sbc #1
    sta COUNT,s
    lda HIGH,s
    sbc #0
    sta HIGH,s
    ora COUNT,s
    bne more
    bra done
more:
    brl copy_loop
done:
    tsc
    clc
    adc #22
    tcs
    plb
    ply
    lda 5+LIBC_RETURN_EXTRA,s
    tax
    lda 3+LIBC_RETURN_EXTRA,s
    rts

far_memset:
    frame
    sta SEED,s
    lda ARG,s
    sta DST,s
    lda ARG+2,s
    and #$00FF
    sta DBANK,s
    lda ARG+4,s
    sta COUNT,s
    lda ARG+6,s
    sta HIGH,s
    ora COUNT,s
    jeq done
fill_loop:
    ; Seed from our stack in bank zero, without borrowing direct-page scratch
    tsc
    clc
    adc #SEED
    sta SRC,s
    lda #0
    sta SBANK,s
    sta CHUNK,s
    lda #$0054
    sta 1,s
    sep #$20
.a8
    lda DBANK,s
    sta 2,s
    lda #0
    sta 3,s
    lda #$6B
    sta 4,s
    rep #$20
.a16
    invoke
    ; Include the seed in the bank-bounded chunk size
    lda DST,s
    eor #$FFFF
    sta CHUNK,s
    lda HIGH,s
    bne :+
    lda COUNT,s
    dec a
    cmp CHUNK,s
    bcs :+
    sta CHUNK,s
:
    lda CHUNK,s
    beq fill_advance
    dec a
    ; The source trails the destination by one byte to repeat the seed
    sta CHUNK,s
    lda DST,s
    sta SRC,s
    inc a
    sta DST,s
    sep #$20
.a8
    lda DBANK,s
    sta 3,s
    rep #$20
.a16
    invoke
    ; Restore the total chunk-minus-one for count accounting
    lda CHUNK,s
    inc a
    sta CHUNK,s
    bra fill_cursor
fill_advance:
    lda DST,s
    inc a
    tay
fill_cursor:
    tya
    sta DST,s
    bne fill_subtract
    lda DBANK,s
    inc a
    and #$00FF
    sta DBANK,s
fill_subtract:
    sec
    lda COUNT,s
    sbc CHUNK,s
    sta COUNT,s
    lda HIGH,s
    sbc #0
    sta HIGH,s
    sec
    lda COUNT,s
    sbc #1
    sta COUNT,s
    lda HIGH,s
    sbc #0
    sta HIGH,s
    ora COUNT,s
    jne fill_loop
    brl done
