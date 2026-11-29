typedef struct {
    unsigned key, label;
} WordSwitchCase;

static Statement *switch_constant_case(Statement *s)
{
    Expr *control = s->expression;
    uint64_t value =
        initializer_cast64(((uint64_t)control->value_high << 32) | control->value, control->type);
    unsigned low = (uint32_t)value,
             high = reg_width(control->type) == 8 ? (uint32_t)(value >> 32) : 0;
    Statement *item, *fallback = NULL;

    for (item = s->cases; item; item = item->case_next) {
        if (item->is_default)
            fallback = item;
        else if (item->case_value == low && item->case_value_high == high)
            return item;
    }

    return fallback;
}
