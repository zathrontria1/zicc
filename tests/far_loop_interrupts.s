.setcpu "65816"
.a16
.i16
.export _loop_interrupt_enable, _loop_interrupt_disable
.segment "CODE"
_loop_interrupt_enable:
    sep #$20
.a8
    lda #100
    sta f:$004209
    lda #0
    sta f:$00420A
    lda f:$004210
    lda #$A0                    ; Explicit NMI and vertical IRQ enable
    sta f:$004200
    rep #$20
.a16
    cli
    rts
_loop_interrupt_disable:
    sei
    sep #$20
.a8
    lda f:$004210
    lda #0
    sta f:$004200
    rep #$20
.a16
    rts

; CPU writes also mark the test bytes initialized in the debugger
.export _seed_far_loop_data
_seed_far_loop_data:
    phx
    sep #$20
.a8
    lda #1
    ldx #0
@bank:
    sta f:$7E8000,x
    inx
    bne @bank
    ldx #256
@tail:
    sta f:$7F8000,x
    dex
    bpl @tail
    lda #0
    ldx #206
@padding:
    sta f:$7F8101,x
    dex
    bpl @padding

    lda #3
    ldx #11999
@copy:
    sta f:$7FA000,x
    dex
    bpl @copy
    lda #0
    sta f:$7FCEE0
    rep #$20
.a16
    plx
    rts
