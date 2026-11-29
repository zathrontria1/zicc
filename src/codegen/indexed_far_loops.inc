/* A common Y displacement replaces synchronized forward far-cursor updates.
 * Each cursor's accesses must precede its single step. Deferring those private
 * steps preserves the order of memory operations even when pointees alias. */
static int far_indexed_plan(RegisterLoop *loop, int *near)
{
    unsigned i;
    int stepped[2] = {0, 0};

    *near = -1;
    if (loop->remaining) {
        for (i = 0; i < loop->pointer_count; ++i) {
            if (!far_pointer(loop->pointers[i]->type))
                return 0;
        }
    }

    for (i = 0; i < loop->pointer_count; ++i) {
        if (far_pointer(loop->pointers[i]->type)) {
            if (loop->strides[i] != 1)
                return 0;
        } else {
            if (*near >= 0)
                return 0;

            *near = (int)i;
        }
    }

    for (i = 0; i < loop->instruction_count; ++i) {
        LoopInstruction *instruction = &loop->instructions[i];
        int reg = instruction->reg;

        if (!far_pointer(loop->pointers[reg]->type))
            continue;

        if (instruction->kind == LOOP_STEP) {
            if (stepped[reg] || instruction->op != 1) {
                return 0;
            }

            stepped[reg] = 1;
        } else if ((instruction->kind == LOOP_LOAD || instruction->kind == LOOP_STORE) &&
                   stepped[reg])
            return 0;
    }

    return 1;
}
