#ifndef ZICC_SYMBOL_NAMES_H
#define ZICC_SYMBOL_NAMES_H

#include <ctype.h>
#include <stdio.h>
#include <string.h>

/*
 * Symbol naming rules for emitted assembly
 *
 * User code (C and ca65) and libc functions keep their own names with no prefix
 * Everything the compiler or runtime owns starts with two underscores
 * A user name that ca65 would read as an opcode or register is emitted as
 * __id_<name> because ca65 cannot quote symbols
 */

#define ZICC_RESERVED_PREFIX "__"
#define ZICC_ESCAPE_PREFIX "__id_"

/* Every word of three letters or less that ca65 refuses as a label (checked against ca65) */
static const char *const zicc_ca65_words[] = {
    "a",   "adc", "and", "asl", "bcc", "bcs", "beq", "bit", "bmi", "bne", "bpl", "bra", "brk",
    "brl", "bvc", "bvs", "clc", "cld", "cli", "clv", "cmp", "cop", "cpa", "cpx", "cpy", "dea",
    "dec", "dex", "dey", "eor", "f",   "ina", "inc", "inx", "iny", "jml", "jmp", "jsl", "jsr",
    "lda", "ldx", "ldy", "lsr", "mvn", "mvp", "nop", "ora", "pea", "pei", "per", "pha", "phb",
    "phd", "phk", "php", "phx", "phy", "pla", "plb", "pld", "plp", "plx", "ply", "rep", "rol",
    "ror", "rti", "rtl", "rts", "s",   "sbc", "sec", "sed", "sei", "sep", "sta", "stp", "stx",
    "sty", "stz", "swa", "tad", "tas", "tax", "tay", "tcd", "tcs", "tda", "tdc", "trb", "tsa",
    "tsb", "tsc", "tsx", "txa", "txs", "txy", "tya", "tyx", "wai", "wdm", "x",   "xba", "xce",
    "y",   "z"};

/* Case-insensitive because ca65 matches opcodes and registers in any case */
static int zicc_ca65_word(const char *name)
{
    char lower[4];
    size_t length = strlen(name);
    size_t i;

    if (length > 3) {
        return 0;
    }

    for (i = 0; i < length; ++i) {
        lower[i] = (char)tolower((unsigned char)name[i]);
    }

    lower[length] = '\0';

    for (i = 0; i < sizeof zicc_ca65_words / sizeof zicc_ca65_words[0]; ++i) {
        if (!strcmp(lower, zicc_ca65_words[i])) {
            return 1;
        }
    }

    return 0;
}

/* Name a C-visible symbol will have in assembly */
static void zicc_asm_name(char *out, size_t size, const char *name)
{
    if (zicc_ca65_word(name)) {
        snprintf(out, size, ZICC_ESCAPE_PREFIX "%s", name);
    } else {
        snprintf(out, size, "%s", name);
    }
}

#endif
