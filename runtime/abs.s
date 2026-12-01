.setcpu "65816"
.a16
.i16
.export abs
.segment "CODE"
abs:
    txa
    bpl abs_done
    eor #$ffff
    inc a
abs_done:
    rts
