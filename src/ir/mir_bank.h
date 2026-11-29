#ifndef ZICC_MIR_BANK_H
#define ZICC_MIR_BANK_H

#include "ir_backend.h"

enum { LOOP_LOAD, LOOP_LITERAL, LOOP_ALU, LOOP_STORE, LOOP_STEP, LOOP_SAVE, LOOP_RESTORE };

typedef struct {
    int kind;
    int reg;
    int op;
    unsigned value;
} LoopInstruction;

enum { LOOP_TEST, LOOP_COMPARE };

typedef struct {
    int kind;
    int reg;
    int other;
    int op;
} LoopPredicate;

typedef struct {
    int cursor;
    unsigned value;
} BankLoopStore;

typedef struct {
    const LoopInstruction *instructions;
    unsigned instruction_count;
    const LoopPredicate *predicates;
    unsigned predicate_count;
    int sentinel;
    const BankLoopStore *stores;
    unsigned store_count;
    const LoopPredicate *result_test;
    int return_cursor;
    unsigned coefficient;
    unsigned constant;
    int cursor_x;
    int parameter_x;
    Type result_type;
} BankLoopPlan;

MirFunc *mir_select_bank_loop(const char *name, const char *rom_symbol, const BankLoopPlan *plan,
                             int long_return);
MirFunc *mir_select_bank_reduction(const char *name, const char *rom_symbol, unsigned stride,
                                  unsigned quantity_offset, unsigned price_offset,
                                  int long_return);

#endif
