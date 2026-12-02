; Near destination in X; far source at 3,S; unsigned count at 7,S
.setcpu "65816"
.import far_memcpy
.a16
.i16
.export memcpy, __memcpy_resume
.segment "CODE"
memcpy:
    lda 7,s
    beq @empty
    clc
    adc 3,s
    bcc @block
    beq @block                  ; Ending exactly at the bank boundary is safe
    ; Widen the near destination and let the far engine split crossing banks
    pea 0
    lda 9,s
    pha
    lda 9,s
    pha
    lda 9,s
    pha
    pea $007E
    txa
    pha
    jsr .loword(far_memcpy)
    .repeat 6
        plx
    .endrepeat
    rts
@empty:
    txa
    rts
@block:
    phy
    phx
    phb
    ; A private stack thunk supplies MVN's immediate source bank. Execute in
    ; bank $00, where the hardware stack is mapped, then RTL back to our PBR
    ; Bytes at 1,S: $54, $7E, source bank, $6B (MVN source,$7E; RTL)
    sep #$20
.a8
    lda #$6B
    pha
    lda 11,s
    pha
    lda #$7E
    pha
    lda #$54
    pha
    rep #$20
.a16
    lda 6,s                     ; Original destination
    tay
    lda 12,s                    ; Source offset
    tax
    phk
    pea .loword(__memcpy_resume-1)
    sep #$20
.a8
    lda #0
    pha                         ; Thunk PBR
    rep #$20
.a16
    tsc
    clc
    adc #4                      ; Thunk address minus one for RTL
    pha
    lda 22,s                    ; Original count
    dec a
    rtl
__memcpy_resume:
    pla                         ; Discard thunk only after it returns
    pla
    plb
    pla
    ply
    rts
