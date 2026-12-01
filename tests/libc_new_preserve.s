; Independent stack/register/scratch probe, separate from C-generated callers
.setcpu "65816"
.importzp __dp_scratch
.a16
.i16
.export libc_new_preserve
.import strlen,strncpy,strcat,strncat,strncmp,memcmp,strchr,strrchr,memchr
.import strspn,strcspn,strpbrk,strstr,strtok,strxfrm,strcoll,sprintf,snprintf
.segment "BSS"
buffer: .res 64
saved_sp: .res 2
.segment "RODATA"
text: .asciiz "probe"
format: .asciiz "%d:%S"
.segment "CODE"
.macro require
    beq :+
    jmp failed
:
.endmacro
.macro seed
    tsc
    sta saved_sp
    ldy #$1357
    ldx #$001E
    lda #$2468
:
    sta z:__dp_scratch,x
    dex
    dex
    bpl :-
.endmacro
.macro verify
    cpy #$1357
    require
    tsc
    cmp saved_sp
    require
    tdc
    require
    php
    sep #$20
.a8
    pla
    and #$38
    rep #$20
.a16
    require
    sep #$20
.a8
    phb
    pla
    cmp #$7E
    rep #$20
.a16
    require
    ldx #$001E
:
    lda z:__dp_scratch,x
    cmp #$2468
    require
    dex
    dex
    bpl :-
.endmacro
.macro fartext
    pea .bankbyte(text)
    pea .loword(text)
.endmacro
libc_new_preserve:
    phy
    seed
    fartext
    jsr .loword(strlen)
    plx
    plx
    verify
    seed
    pea 3
    fartext
    ldx #.loword(buffer)
    jsr .loword(strncpy)
    plx
    plx
    plx
    verify
    seed
    fartext
    ldx #.loword(buffer)
    jsr .loword(strcat)
    plx
    plx
    verify
    seed
    pea 3
    fartext
    ldx #.loword(buffer)
    jsr .loword(strncat)
    plx
    plx
    plx
    verify
    seed
    pea 3
    fartext
    fartext
    jsr .loword(strncmp)
    plx
    plx
    plx
    plx
    plx
    verify
    seed
    pea 3
    fartext
    fartext
    jsr .loword(memcmp)
    plx
    plx
    plx
    plx
    plx
    verify
    seed
    fartext
    lda #'r'
    jsr .loword(strchr)
    plx
    plx
    verify
    seed
    fartext
    lda #'r'
    jsr .loword(strrchr)
    plx
    plx
    verify
    seed
    pea 3
    fartext
    lda #'r'
    jsr .loword(memchr)
    plx
    plx
    plx
    verify
    seed
    fartext
    fartext
    jsr .loword(strspn)
    plx
    plx
    plx
    plx
    verify
    seed
    fartext
    fartext
    jsr .loword(strcspn)
    plx
    plx
    plx
    plx
    verify
    seed
    fartext
    fartext
    jsr .loword(strpbrk)
    plx
    plx
    plx
    plx
    verify
    seed
    fartext
    fartext
    jsr .loword(strstr)
    plx
    plx
    plx
    plx
    verify
    seed
    fartext
    ldx #.loword(buffer)
    jsr .loword(strtok)
    plx
    plx
    verify
    seed
    pea 3
    fartext
    ldx #.loword(buffer)
    jsr .loword(strxfrm)
    plx
    plx
    plx
    verify
    seed
    fartext
    fartext
    jsr .loword(strcoll)
    plx
    plx
    plx
    plx
    verify
    seed
    fartext
    pea 17
    pea .bankbyte(format)
    pea .loword(format)
    ldx #.loword(buffer)
    jsr .loword(sprintf)
    plx
    plx
    plx
    plx
    plx
    verify
    seed
    fartext
    pea 17
    pea .bankbyte(format)
    pea .loword(format)
    ldx #.loword(buffer)
    lda #64
    jsr .loword(snprintf)
    plx
    plx
    plx
    plx
    plx
    verify
    lda #0
    ply
    rts
failed:
    lda #99
    ply
    rts
