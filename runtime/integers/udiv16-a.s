.setcpu "65816"
.a16
.i16
.importzp __arith_lhs, __arith_rhs
.import __udiv16_software, __udiv8
.export __udiv16_a
L=__arith_lhs
R=__arith_rhs
T=__arith_lhs+8
.segment "CODE"

; A = dividend, R = divisor. Return quotient in A and remainder in T
__udiv16_a:
    cmp z:R
    bcc @zero
    sta z:L
    lda z:R
    beq @fallback
    cmp #$0100
    bcs @wide
    jmp .loword(__udiv8)
@wide:
    lda z:L
    sbc z:R
    cmp z:R
    bcc @one
    sbc z:R
    cmp z:R
    bcc @two
@fallback:
    jmp .loword(__udiv16_software)
@zero:
    sta z:T
    lda #0
    rts
@one:
    sta z:T
    lda #1
    rts
@two:
    sta z:T
    lda #2
    rts
