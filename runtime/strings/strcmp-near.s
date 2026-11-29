.setcpu "65816"
.a16
.i16
.importzp __dp_scratch
.import _strcmp
.export __zicc_strcmp_near
.include "common.inc"
.segment "CODE"

__zicc_strcmp_near:
    phy
    stx z:__dp_scratch
    sta z:__dp_scratch+2
    cmp #0
    beq @null
    cpx #0
    beq @null
    ldy #0
    sep #$20
    .a8
@compare:
    .repeat 2
        lda (__dp_scratch),y
        beq @zero
        cmp (__dp_scratch+2),y
        bne @different
        iny
    .endrepeat
    bne @compare

    ; Indexed addition carries into the next bank. After a full Y wrap,
    ; hand off the two advanced far pointers to the public implementation
    rep #$20
    .a16
    pea $007F
    pei (__dp_scratch+2)
    pea $007F
    pei (__dp_scratch)
    bra @call_far
@null:
    push_near_string_arg __dp_scratch+2
    push_near_string_arg __dp_scratch
@call_far:
    jsr .loword(_strcmp)
    plx
    plx
    plx
    plx
    bra @done
    .a8
@zero:
    cmp (__dp_scratch+2),y
    beq @equal
@different:
    rep #$20
    .a16
    lda #1
    bcs @done
    lda #$FFFF
    bra @done
@equal:
    rep #$20
    .a16
    lda #0
@done:
    ply
    rts
