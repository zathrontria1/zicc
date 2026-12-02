; Near destination in X, near source in A, count at 3,S
.setcpu "65816"
.a16
.i16
.export __zicc_memcpy_near
.import memcpy
.segment "CODE"
__zicc_memcpy_near:
    phy
    phb
    phx
    txy
    tax
    lda 8,s
    beq @done
    ; Widened near sources retain physical bank progression when they cross
    txa
    beq @block
    eor #$FFFF
    inc a
    cmp 8,s
    bcs @block
    lda 8,s
    pha
    pea $007E
    txa
    pha
    lda 7,s
    tax
    jsr .loword(memcpy)
    .repeat 3
        plx
    .endrepeat
    bra @done
@block:
    lda 8,s
    dec a
    mvn #$7E, #$7E
@done:
    pla
    plb
    ply
    rts
