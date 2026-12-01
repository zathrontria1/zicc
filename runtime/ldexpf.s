; Exact power-of-two scaling (binary32). The exponent arrives in A, with x on the stack
.setcpu "65816"
.macpack longbranch
.a16
.i16
.importzp __arith_lhs
.import errno
.export ldexpf
.ifndef ZICC_BINARY64
.export ldexp
.endif
.include "ldexp-common.inc"

.segment "CODE"
.ifndef ZICC_BINARY64
ldexp:
.endif
ldexpf:
    scale_float 2, 7, $7f80, $007f, 24, 0
