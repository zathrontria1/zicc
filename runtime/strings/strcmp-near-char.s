.setcpu "65816"
.a16
.i16
.export __zicc_strcmp_near_char
.segment "CODE"

; X is the near pointer and A holds the one nonzero character on the right
__zicc_strcmp_near_char:
    cpx #0
    beq @null
    sep #$20
    .a8
    cmp a:$0000,x
    bne @different
    lda a:$0001,x
    bra @end
@null:
    sep #$20
    .a8
    cmp f:$000000
    bne @different
    lda f:$000001
@end:
    rep #$20
    .a16
    beq @equal
    lda #1
    rts
    .a8
@different:
    rep #$20
    .a16
    bcc @positive
    lda #$FFFF
    rts
@positive:
    lda #1
    rts
@equal:
    lda #0
    rts
