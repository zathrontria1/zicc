/* Fixed banks use native MVN; runtime banks use long-indirect transfers */
typedef struct {
    unsigned mode, cycles, bytes;
} CopyPlan;

static Expr *memset_destination(Expr *e)
{
    Symbol *fn;

    if (e->kind != EX_CALL || e->left || e->string || cg.parser->no_copy_selection)
        return NULL;

    fn = e->symbol;

    if (strcmp(fn->asm_name, "memset") || fn->defined || fn->internal || fn->old_style ||
        fn->variadic || fn->param_count != 3 || e->arg_count != 3 || fn->type.base != TY_VOID ||
        fn->type.pointers != 1 || far_pointer(fn->type) ||
        !same_type(value_type(fn->type), value_type(fn->params[0])) ||
        !word_integer(fn->params[1]) || !word_integer(fn->params[2]))
        return NULL;

    return e->args[0];
}
