; Termination shares the same halt loop as a normal return from main
.setcpu "65816"
.a16
.i16
.export __builtin_abort, abort, exit, quick_exit, _Exit
.import __main_exit, __STACK_TOP__
.segment "CODE"
__builtin_abort:
abort:
    lda #0
    bra terminate
exit:
quick_exit:
_Exit:
    txa
terminate:
    ldx #.loword(__STACK_TOP__)
    txs
    jml __main_exit
