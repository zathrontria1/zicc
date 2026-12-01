.setcpu "65816"
.a16
.i16
.export fgets, __stdin
.export __stdin_expression
.segment "BSS"
__stdin: .res 2
.segment "RODATA"
__stdin_expression:
    .incbin "build/input.bin"
    .byte 0
.segment "CODE"
fgets:
    phy
    pha                         ; Capacity
    phx                         ; Original destination
    lda 9,s
    cmp #.loword(__stdin)
    bne @failure
    lda 3,s
    beq @failure
    bmi @failure
    ldy #0
@next:
    lda 3,s
    cmp #1
    beq @terminate
    dec a
    sta 3,s
    phx
    tyx
    lda f:__stdin_expression,x
    plx
    and #$00FF
    beq @terminate
    sep #$20
    .a8
    sta a:$0000,x
    rep #$20
    .a16
    inx
    iny
    cmp #10
    bne @next
@terminate:
    sep #$20
    .a8
    stz a:$0000,x
    rep #$20
    .a16
    lda 1,s
    bra @done
@failure:
    lda #0
@done:
    plx
    plx
    ply
    rts
