.setcpu "65816"
.a16
.i16
.export strcoll
.import strcmp
.segment "CODE"
strcoll:
    jmp .loword(strcmp)
