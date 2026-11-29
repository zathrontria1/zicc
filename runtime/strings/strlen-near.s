.setcpu "65816"
.a16
.i16
.importzp __dp_scratch
.import _strlen
.export __zicc_strlen_near
.include "common.inc"
.segment "CODE"

__zicc_strlen_near:
    phy
    stx z:__dp_scratch
    cpx #0
    beq @null
    ldy #0
    sep #$20
    .a8
@scan:
    .repeat 4
        lda (__dp_scratch),y
        beq @length
        iny
    .endrepeat
    bne @scan
    rep #$20
    .a16
    pea $007F
    pei (__dp_scratch)
    bra @call_far
@null:
    push_near_string_arg __dp_scratch
@call_far:
    jsr .loword(_strlen)
    plx
    plx
    bra @done
@length:
    rep #$20
    .a16
    tya
@done:
    ply
    rts
