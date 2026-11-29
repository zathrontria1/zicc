.setcpu "65816"
.a16
.i16
.importzp __arith_lhs, __arith_rhs
.export __mul16x32
L=__arith_lhs
R=__arith_rhs
T=__arith_lhs+8
.segment "CODE"
.macro accumulate_product I, J
    sep #$20
.a8
    .if J = 0
    ; WRMPYA latches; each multiplicand byte is written once
    lda z:L+I
    sta f:$004202
    .endif
    lda z:R+J
    sta f:$004203
    .if I+J = 3
    ; Eight cycles between the trigger write and reading its result
    clc
    lda z:T+3
    adc f:$004216
    sta z:T+3
    rep #$20
.a16
    .else
    rep #$20
.a16
    clc
    lda f:$004216
    adc z:T+I+J
    sta z:T+I+J
        .if I = 1 .and J = 0
    ; The first row adds a byte carry to a byte product, which fits a word
    ; The second row can overflow this word and must carry into the top byte
    sep #$20
.a8
    lda z:T+3
    adc #0
    sta z:T+3
    rep #$20
.a16
        .endif
    .endif
.endmacro

; Low 32 bits of a sign/zero-extended word times an arbitrary long
; Skip entire sets of partial products when the corresponding bytes are zero
__mul16x32:
    sep #$20
.a8
    lda z:L
    sta f:$004202
    lda z:R
    sta f:$004203
    rep #$20
.a16
    stz z:T+2
    lda f:$004216
    sta z:T
    ldx z:R+2
    bne @wide_first_row
    lda z:R+1
    bne @right_word
    lda z:L
    cmp #$0100
    bcs @left_word_right_byte
    ; A zero high byte in a sign/zero-extended word also proves it is nonnegative
    jmp .loword(mul16x32_result)
@left_word_right_byte:
    accumulate_product 1, 0
    jmp .loword(mul16x32_correct_sign)
@right_word:
    accumulate_product 0, 1
    bra @first_row_done
@wide_first_row:
    accumulate_product 0, 1
    accumulate_product 0, 2
    accumulate_product 0, 3
@first_row_done:
    lda z:L
    and #$FF00
    beq mul16x32_result
    accumulate_product 1, 0
    accumulate_product 1, 1
    cpx #0
    beq mul16x32_correct_sign
    accumulate_product 1, 2
mul16x32_correct_sign:
    ; (low_word - 65536) * R differs in its high result word by -R.low
    lda z:L+2
    bpl mul16x32_result
    sec
    lda z:T+2
    sbc z:R
    sta z:T+2
mul16x32_result:
    lda z:T
    ldx z:T+2
    rts
