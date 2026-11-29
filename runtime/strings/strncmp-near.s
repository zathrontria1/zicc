.setcpu "65816"
.a16
.i16
.importzp __dp_scratch
.import _strncmp
.export __zicc_strncmp_near
.include "common.inc"
.segment "CODE"

__zicc_strncmp_near:
    phy
    stx z:__dp_scratch
    sta z:__dp_scratch+2
    lda 5+LIBC_RETURN_EXTRA,s
    beq @equal
    tax
    lda z:__dp_scratch
    beq @null
    lda z:__dp_scratch+2
    beq @null
    ldy #0
    sep #$20
    .a8
@compare:
    lda (__dp_scratch),y
    beq @zero
    cmp (__dp_scratch+2),y
    bne @different
    iny
    dex
    bne @compare
@equal:
    rep #$20
    .a16
    lda #0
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
@null:
    phx
    push_near_string_arg __dp_scratch+2
    push_near_string_arg __dp_scratch
    jsr .loword(_strncmp)
    plx
    plx
    plx
    plx
    plx
@done:
    ply
    rts
