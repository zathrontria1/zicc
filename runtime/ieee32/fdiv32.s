.setcpu "65816"
.a16
.i16
.export __fdiv32
.import __ieee_fdiv32_core
.segment "CODE"
__fdiv32:
    phy
    jsr .loword(__ieee_fdiv32_core)
    ply
    rts
