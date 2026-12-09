/* Bounded structured IR simplification. Facts describe only unescaped private
 * scalar objects: indirect stores and arbitrary callees cannot change them.
 * No object names, dimensions or benchmark inputs participate in selection. */

// The AST passes keep per-symbol facts in fixed tables. Instead of numbering every symbol
// in the file, they number only the symbols one function owns or mentions, so the tables
// stay small however large the file is
enum {
    BODY_SLOTS = 1024,
    BODY_SLOT_SPARE = 64 // room for temporaries the passes create after numbering
};

static struct {
    Symbol *symbols[BODY_SLOTS]; // slot -> symbol, in symbol table order
    unsigned count, serial;
} body_slots = {.serial = 1}; // fresh symbols hold serial 0, so they never look numbered

typedef struct {
    Expr *value[BODY_SLOTS];
} BodyFacts;

static int body_private(Symbol *v)
{
    return loop_private(v) && !object_volatile(v->type) && !structure_object(v->type) &&
           !v->type.array && value_width(v->type) <= 2;
}

static void body_slots_add(Symbol *v)
{
    if (body_slots.count == BODY_SLOTS) {
        fputs("zicc: internal error: AST pass symbol numbering overflowed\n", stderr);
        exit(EXIT_FAILURE);
    }

    v->body_serial = body_slots.serial;
    v->body_slot = body_slots.count;
    body_slots.symbols[body_slots.count++] = v;
}

static unsigned body_symbol(Symbol *v)
{
    // A symbol made after numbering (a new temporary) joins at the end, which keeps table order
    if (v->body_serial != body_slots.serial)
        body_slots_add(v);

    return v->body_slot;
}

static int body_slot_room(void)
{
    return body_slots.count < BODY_SLOTS;
}

static void body_slots_expr(Expr *e, Symbol **found, unsigned *count, unsigned limit)
{
    unsigned i;

    if (!e)
        return;

    if (e->symbol && e->symbol->body_serial != body_slots.serial) {
        e->symbol->body_serial = body_slots.serial;

        if (*count < limit)
            found[*count] = e->symbol;

        ++*count;
    }

    body_slots_expr(e->left, found, count, limit);
    body_slots_expr(e->right, found, count, limit);
    body_slots_expr(e->third, found, count, limit);

    for (i = 0; i < e->arg_count; ++i) {
        body_slots_expr(e->args[i], found, count, limit);
    }
}

static void body_slots_statements(Statement *s, Symbol **found, unsigned *count, unsigned limit)
{
    for (; s; s = s->next) {
        body_slots_expr(s->expression, found, count, limit);
        body_slots_expr(s->step, found, count, limit);
        body_slots_statements(s->initial, found, count, limit);
        body_slots_statements(s->body, found, count, limit);
        body_slots_statements(s->alternate, found, count, limit);
    }
}

static int body_slot_order(const void *a, const void *b)
{
    const Symbol *x = *(Symbol *const *)a, *y = *(Symbol *const *)b;

    return x < y ? -1 : x > y;
}

// Index every function's owned symbols once so body_slots_begin avoids scanning the whole table
static void body_owner_index_update(Parser *p)
{
    if (p->function_count + 1 > p->owner_head_count) {
        unsigned count = p->function_count + 1;

        free(p->owner_heads);
        p->owner_heads = allocate(count * sizeof *p->owner_heads);
        p->owner_head_count = count;
        p->owners_indexed = 0;
    }

    for (; p->owners_indexed < p->symbol_count; ++p->owners_indexed) {
        Symbol *v = &p->symbols[p->owners_indexed];

        if (v->owner && v->owner < p->owner_head_count) {
            v->owner_next = p->owner_heads[v->owner];
            p->owner_heads[v->owner] = p->owners_indexed + 1;
        }
    }
}

/* Number the symbols f owns plus every symbol its body mentions, in symbol table order.
 * Returns 0 when f uses too many symbols for the tables, and the caller then skips it */
static int body_slots_begin(Function *f)
{
    unsigned limit = BODY_SLOTS - BODY_SLOT_SPARE, count = 0, i;
    Symbol **found = body_slots.symbols;

    body_owner_index_update(cg.parser);
    ++body_slots.serial;
    body_slots.count = 0;

    if (f->id < cg.parser->owner_head_count) {
        for (i = cg.parser->owner_heads[f->id]; i; i = cg.parser->symbols[i - 1].owner_next) {
            Symbol *v = &cg.parser->symbols[i - 1];

            v->body_serial = body_slots.serial;

            if (count < limit)
                found[count] = v;

            ++count;
        }
    }

    body_slots_statements(f->body, found, &count, limit);

    if (count > limit) {
        // Leave nothing half numbered so a later lookup cannot match this attempt
        ++body_slots.serial;
        return 0;
    }

    qsort(found, count, sizeof *found, body_slot_order);

    for (i = 0; i < count; ++i) {
        found[i]->body_slot = i;
    }

    body_slots.count = count;
    return 1;
}

static Expr *body_clone(Expr *e)
{
    Expr *n;

    unsigned i;

    if (!e)
        return NULL;

    n = allocate(sizeof *n);
    *n = *e;
    expr_own_arguments(n);
    n->left = body_clone(e->left);
    n->right = body_clone(e->right);
    n->third = body_clone(e->third);

    for (i = 0; i < e->arg_count; ++i) {
        n->args[i] = body_clone(e->args[i]);
    }

    return n;
}

static Expr *body_object(Symbol *v, Location at)
{
    Expr *e = new_expr(EX_OBJECT, at, v->type);

    e->symbol = v;
    return e;
}

static Expr *body_literal(Type t, uint32_t value, Location at)
{
    Expr *e = new_expr(EX_INT, at, t);

    e->value = initializer_cast(value, t);
    return e;
}

static int body_private_callback(Symbol *v)
{
    return function_pointer(v->type) && !object_volatile(v->type) && loop_private(v) &&
           !cg.function->jump_label_count && !find_symbol(cg.parser, "$basic_asm");
}

static int body_fact_home(Symbol *v)
{
    return body_private(v) || body_private_callback(v) ||
           (loop_private(v) && !object_volatile(v->type) && !v->type.array &&
            (far_pointer(v->type) ||
             (!v->type.pointers && (v->type.base == TY_LONG || v->type.base == TY_LONGLONG ||
                                    v->type.base == TY_FLOAT))));
}

static Statement *body_statement(StatementKind kind, Location at)
{
    Statement *s = allocate(sizeof *s);

    s->kind = kind;
    s->location = at;
    return s;
}

static Statement *body_clone_statements(Statement *s)
{
    Statement *head = NULL, **tail = &head;

    for (; s; s = s->next) {
        Statement *n = allocate(sizeof *n);

        *n = *s;
        n->next = NULL;
        n->expression = body_clone(s->expression);
        n->step = body_clone(s->step);
        n->body = body_clone_statements(s->body);
        n->alternate = body_clone_statements(s->alternate);
        n->initial = body_clone_statements(s->initial);
        *tail = n;
        tail = &n->next;
    }

    return head;
}

static int body_equal(Expr *a, Expr *b)
{
    unsigned i;

    if (!a || !b)
        return a == b;
    if (a->kind != b->kind || a->op != b->op || a->value != b->value ||
        a->value_high != b->value_high || a->symbol != b->symbol || a->string != b->string ||
        a->arg_count != b->arg_count || !same_type(a->type, b->type))
        return 0;
    if (!body_equal(a->left, b->left) || !body_equal(a->right, b->right) ||
        !body_equal(a->third, b->third))
        return 0;

    for (i = 0; i < a->arg_count; ++i) {
        if (!body_equal(a->args[i], b->args[i])) {
            return 0;
        }
    }

    return 1;
}

static int body_effect(Expr *e)
{
    unsigned i;

    if (!e)
        return 0;
    if (e->kind == EX_CALL || e->kind == EX_ASSIGN || e->kind == EX_PRE || e->kind == EX_POST ||
        volatile_expression(e))
        return 1;
    if (body_effect(e->left) || body_effect(e->right) || body_effect(e->third))
        return 1;

    for (i = 0; i < e->arg_count; ++i) {
        if (body_effect(e->args[i])) {
            return 1;
        }
    }

    return 0;
}

static int body_mutating(Expr *e)
{
    unsigned i;

    if (!e)
        return 0;
    if (e->kind == EX_ASSIGN || e->kind == EX_PRE || e->kind == EX_POST)
        return 1;
    if (body_mutating(e->left) || body_mutating(e->right) || body_mutating(e->third))
        return 1;

    for (i = 0; i < e->arg_count; ++i) {
        if (body_mutating(e->args[i])) {
            return 1;
        }
    }

    return 0;
}

static int body_nested_updates(Expr *e)
{
    if (e && (e->kind == EX_ASSIGN || e->kind == EX_PRE || e->kind == EX_POST))
        return body_mutating(e->left) || body_mutating(e->right);

    return body_mutating(e);
}

static int body_fact_reads(Expr *e, Symbol *v)
{
    unsigned offset;

    if (!e)
        return 0;
    if (e->kind == EX_ADDRESS && direct_memory_object(e->left, &offset))
        return 0;
    if (e->kind == EX_OBJECT)
        return e->symbol == v && !e->type.array;

    return body_fact_reads(e->left, v) || body_fact_reads(e->right, v) ||
           body_fact_reads(e->third, v);
}

static void body_forget(BodyFacts *facts, Symbol *v)
{
    unsigned i;

    for (i = 0; i < body_slots.count; ++i) {
        if (facts->value[i] && (i == body_symbol(v) || body_fact_reads(facts->value[i], v))) {
            free_expression(facts->value[i]);
            facts->value[i] = NULL;
        }
    }
}

static void body_clear(BodyFacts *facts)
{
    unsigned i;
    unsigned limit = body_slots.count;

    for (i = 0; i < limit; ++i) {
        free_expression(facts->value[i]);
        facts->value[i] = NULL;
    }
}

static BodyFacts *body_copy_facts(BodyFacts *facts)
{
    BodyFacts *copy = allocate(sizeof *copy);
    unsigned i;
    unsigned limit = body_slots.count;

    for (i = 0; i < limit; ++i) {
        if (facts->value[i]) {
            copy->value[i] = body_clone(facts->value[i]);
        }
    }

    return copy;
}

/* Conservative within an expression: forget every assignment before replacing
 * any read. This avoids imposing an evaluation order on C operands/arguments. */
static void body_kill_expr(BodyFacts *facts, Expr *e)
{
    unsigned i;

    if (!e)
        return;
    if ((e->kind == EX_ASSIGN || e->kind == EX_PRE || e->kind == EX_POST) &&
        e->left->kind == EX_OBJECT)
        body_forget(facts, e->left->symbol);

    body_kill_expr(facts, e->left);
    body_kill_expr(facts, e->right);
    body_kill_expr(facts, e->third);

    for (i = 0; i < e->arg_count; ++i) {
        body_kill_expr(facts, e->args[i]);
    }
}

static void body_kill_statements(BodyFacts *facts, Statement *s)
{
    for (; s; s = s->next) {
        body_kill_expr(facts, s->expression);
        body_kill_expr(facts, s->step);
        body_kill_statements(facts, s->initial);
        body_kill_statements(facts, s->body);
        body_kill_statements(facts, s->alternate);
    }
}

static int callback_signature_matches(const Expr *call, const Symbol *target)
{
    const FunctionType *signature = call && call->left ? call->left->type.signature : NULL;
    int i;

    if (!signature || !target || !target->function || target->interrupt || target->old_style ||
        signature->count < 0 || signature->count != target->param_count ||
        signature->variadic != target->variadic || !same_type(signature->result, target->type)) {
        return 0;
    }

    for (i = 0; i < signature->count; ++i) {
        if (!same_type(unqualified_value(signature->parameters[i]), unqualified_value(target->params[i]))) {
            return 0;
        }
    }

    return 1;
}

static void body_direct_callback(Expr *call, Expr *known)
{
    Expr *target = known && known->kind == EX_ADDRESS ? known->left : known;

    if (!target || target->kind != EX_OBJECT || !callback_signature_matches(call, target->symbol)) {
        return;
    }

    call->symbol = target->symbol;
    free_expression(call->left);
    call->left = NULL;
}

static Expr *body_near_pointee(Expr *e)
{
    while (e->kind == EX_CAST && value_type(e->type).pointers &&
           !far_pointer(value_type(e->type)) && value_type(e->left->type).pointers &&
           !far_pointer(value_type(e->left->type))) {
        e = e->left;
    }

    return e;
}

static int body_repeatable_address(Expr *e)
{
    unsigned offset;
    e = body_near_pointee(e);

    if (!value_type(e->type).pointers || far_pointer(value_type(e->type)) || body_effect(e))
        return 0;
    if (near_object_address(e, &offset))
        return 1;
    if (e->kind == EX_BINARY && e->op == '+' &&
        (e->right->kind == EX_INT || (e->right->kind == EX_OBJECT && word_integer(e->right->type) &&
                                      body_private(e->right->symbol))))
        return body_repeatable_address(e->left);

    return e->kind == EX_OBJECT && body_private(e->symbol);
}

/* Follow static far relocations without evaluating any subexpression or
 * resolving a link-time bank. A byte offset is useful only inside its object. */
static Symbol *body_rom_home(Expr *e, int address, int64_t *offset)
{
    if (e->kind == EX_OBJECT) {
        Symbol *s = e->symbol;
        Relocation *r = s->relocations;

        if (s->owner)
            return NULL;
        if (address || e->type.array)
            return s;
        if (far_pointer(e->type) && s->type.banked && object_constant(s->type) &&
            !object_volatile(s->type) && s->defined && r && r->symbol && !r->symbol->function &&
            !r->next && !r->offset && r->size == width(s->type) && r->far_value &&
            !r->integer_value) {
            *offset += r->addend;
            return r->symbol;
        }
    } else if (e->kind == EX_ADDRESS) {
        return body_rom_home(e->left, 1, offset);
    } else if (e->kind == EX_MEMBER && (address || e->type.array)) {
        *offset += e->value;
        return body_rom_home(e->left, e->op == '.', offset);
    } else if (e->kind == EX_DEREF && (address || e->type.array)) {
        return body_rom_home(e->left, 0, offset);
    } else if (!address && far_pointer(value_type(e->type)) && e->kind == EX_CAST &&
               far_pointer(value_type(e->left->type))) {
        return body_rom_home(e->left, 0, offset);
    } else if (!address && far_pointer(value_type(e->type)) && e->kind == EX_BINARY &&
               (e->op == '+' || e->op == '-') && far_pointer(value_type(e->left->type)) &&
               e->right->kind == EX_INT && known_integer(e->right->type)) {
        int n = e->right->type.is_unsigned ? (int)(uint16_t)e->right->value
                                           : (int)(int16_t)e->right->value;
        int64_t bytes = (int64_t)n * width(pointed_type(value_type(e->left->type)));

        *offset += e->op == '+' ? bytes : -bytes;
        return body_rom_home(e->left, 0, offset);
    }

    return NULL;
}

static int body_rom_integer(Expr *e, uint32_t *bits)
{
    int64_t offset = 0;
    Symbol *home;

    unsigned n;

    if (cg.parser->no_known_values || !known_integer(e->type) || volatile_expression(e) ||
        (e->kind != EX_MEMBER && e->kind != EX_DEREF))
        return 0;

    home = body_rom_home(e, 1, &offset);
    n = width(e->type);

    if (!home || !home->type.banked || !home->defined || !home->initializer || home->relocations ||
        !object_constant(home->type) || volatile_type(home->type) || offset < 0 ||
        offset + n > width(home->type))
        return 0;

    *bits = home->initializer[offset];
    if (n == 2)
        *bits |= (uint32_t)home->initializer[offset + 1] << 8;

    return 1;
}

static void body_replace(Expr **at, BodyFacts *facts, int lvalue_context)
{
    Expr *e = *at;

    unsigned i;

    if (!e)
        return;
    if (e->kind == EX_CALL && e->left && e->left->kind == EX_OBJECT &&
        function_pointer(e->left->type))
        body_direct_callback(e, facts->value[body_symbol(e->left->symbol)]);
    if (!lvalue_context && e->kind == EX_OBJECT && facts->value[body_symbol(e->symbol)]) {
        Expr *n = body_clone(facts->value[body_symbol(e->symbol)]);

        free_expression(e);
        *at = n;
        return;
    }

    if (!lvalue_context && e->kind == EX_OBJECT && !e->type.pointers && !e->type.array &&
        e->type.base == TY_FLOAT) {
        Symbol *object = e->symbol;

        if (object->internal && object->defined && object->initializer && !object->relocations &&
            object_constant(object->type) && !object_volatile(object->type)) {
            uint32_t bits = 0;

            for (i = 0; i < 4; ++i) {
                bits |= (uint32_t)object->initializer[i] << (8 * i);
            }

            e->kind = EX_INT;
            e->symbol = NULL;
            e->type = type(TY_FLOAT, 0);
            e->value = bits;
            return;
        }
    }

    /* A bit-field node still needs the address of its enclosing storage word */
    body_replace(&e->left, facts,
                 e->kind == EX_ADDRESS || e->kind == EX_ASSIGN || e->kind == EX_PRE ||
                     e->kind == EX_POST || e->kind == EX_BITFIELD);
    body_replace(&e->right, facts, 0);
    body_replace(&e->third, facts, 0);

    for (i = 0; i < e->arg_count; ++i) {
        body_replace(&e->args[i], facts, 0);
    }

    uint32_t bits;

    if (!lvalue_context && body_rom_integer(e, &bits)) {
        Expr *literal = body_literal(unqualified_value(e->type), bits, e->location);

        free_expression(e);
        *at = literal;
        return;
    }

    if (e->kind == EX_DEREF) {
        if (!lvalue_context && !cg.parser->no_strength_reduction && e->type.base == TY_CHAR &&
            !e->type.pointers && !e->type.array && !volatile_expression(e)) {
            unsigned byte;
            String *string = scalar_string_offset(e->left, &byte);

            if (string && byte < string->size) {
                Expr *literal =
                    body_literal(unqualified_value(e->type), string->bytes[byte], e->location);
                free_expression(e);
                *at = literal;
                return;
            }
        }

        Expr *address = body_near_pointee(e->left);

        if (address->kind == EX_ADDRESS && !far_pointer(address->type)) {
            Expr *object = address->left;

            if (e->type.banked == object->type.banked &&
                (same_type(e->type, object->type) ||
                 (!e->type.array && !object->type.array &&
                  object_volatile(e->type) == object_volatile(object->type) &&
                  same_type(unqualified_value(e->type), unqualified_value(object->type))))) {
                object->location = e->location;
                address->left = NULL;
                free_expression(e);
                *at = object;
                body_replace(at, facts, lvalue_context);
                return;
            }
        }
    }

    if (e->kind == EX_MEMBER && e->op == TOK_ARROW && e->left->kind == EX_ADDRESS &&
        e->left->left->kind == EX_OBJECT && !far_pointer(e->left->type)) {
        Expr *address = e->left;

        e->left = address->left;
        address->left = NULL;
        free_expression(address);
        e->op = '.';
    }

    if (e->kind == EX_BINARY && (e->op == TOK_EQ || e->op == TOK_NE) &&
        !cg.parser->no_strength_reduction && value_type(e->left->type).pointers &&
        value_type(e->right->type).pointers && !far_pointer(value_type(e->left->type)) &&
        !far_pointer(value_type(e->right->type))) {
        Expr *left = body_near_pointee(e->left), *right = body_near_pointee(e->right);

        if (body_equal(left, right) && body_repeatable_address(left)) {
            free_expression(e->left);
            free_expression(e->right);
            fold_literal(e, e->op == TOK_EQ);
            return;
        }
    }

    scalar_refold_expr(e);
}

/* Facts never duplicate loads or nontrivial computations. Only constants and
 * copies (including offsets derived by an induction update) are substituted. */
static int body_fact_value(Expr *e)
{
    unsigned offset;

    if (e->kind == EX_INT)
        return 1;
    if (e->kind == EX_STRING)
        return 1;
    if (e->kind == EX_CAST && far_pointer(e->type) && e->left->kind == EX_STRING)
        return 1;
    if (e->kind == EX_OBJECT && e->symbol->function)
        return 1;
    if (e->kind == EX_ADDRESS && e->left->kind == EX_OBJECT && e->left->symbol->function)
        return 1;

    if (e->kind == EX_ADDRESS) {
        Symbol *s = near_object_address(e, &offset);

        return !far_pointer(e->type) &&
               ((s && !s->owner) || direct_memory_object(e->left, &offset));
    }

    if (e->kind == EX_OBJECT && e->type.array && !e->type.banked)
        return 1;
    if (e->kind == EX_CAST && e->type.pointers && !far_pointer(e->type)) {
        if (e->left->kind == EX_ADDRESS)
            return body_fact_value(e->left);

        return near_object_address(e, &offset) != NULL;
    }
    if (e->kind == EX_CAST && !e->type.pointers && numeric(e->type) && e->type.base != TY_FLOAT)
        return body_fact_value(e->left);
    if (e->kind == EX_BINARY && e->op == '+' && e->type.pointers &&
        !far_pointer(value_type(e->type)) && body_fact_value(e->left) && e->right->kind == EX_INT)
        return 1;
    if (far_pointer(e->type) && scalar_string_offset(e, &offset))
        return 1;

    uint32_t addend;

    if (function_address_relocation(e, &addend))
        return 1;

    return e->kind == EX_OBJECT && body_private(e->symbol);
}

static int body_exact_binary32_update(int op, Expr *left, Expr *right)
{
    float x, y;
    uint32_t bits;
    double a, b, result;

    if (!left || right->type.base != TY_FLOAT || !binary32_literal(left, &x, 1) ||
        !binary32_literal(right, &y, 1) || binary32_constant_operation(op, x, y, &bits))
        return 0;

    a = x;
    b = y;
    result = initializer_float(bits, left->type);

    if (op == '*')
        return result == a * b;
    if (op == '/')
        return result * b == a;
    if (op == '-')
        b = -b;

    /* Subtract the larger addend so a tiny addend cannot round away */
    if ((a < 0 ? -a : a) < (b < 0 ? -b : b)) {
        double swap = a;

        a = b;
        b = swap;
    }

    return result == a + b && result - a == b;
}

static int body_literal_function_add(Expr *address, Expr *amount)
{
    uint32_t offset, bits;

    return function_address_relocation(address, &offset) && !offset &&
           integer_constant(amount, &bits) && bits <= 65535;
}

static int body_literal_string_advance(Expr *value)
{
    unsigned offset = 0;
    String *string = value ? scalar_string_offset(value, &offset) : NULL;

    return string && offset < string->size;
}

static void body_expr(Expr **at, BodyFacts *facts, int discarded)
{
    Expr *e = *at, *known = NULL, *amount = NULL;
    Symbol *v = NULL;
    int operation = '+';

    if (!e)
        return;
    if (cg.function->uses_wide && body_nested_updates(e)) {
        body_kill_expr(facts, e);
        return;
    }

    if ((e->kind == EX_ASSIGN || e->kind == EX_PRE || e->kind == EX_POST) &&
        e->left->kind == EX_OBJECT &&
        (body_fact_home(e->left->symbol) ||
         (!e->left->symbol->owner && !object_volatile(e->left->type) &&
          facts->value[body_symbol(e->left->symbol)]))) {
        v = e->left->symbol;
        Expr *old = facts->value[body_symbol(v)];

        if (e->kind == EX_ASSIGN && e->op && old && wide_integer_literal(old) &&
            !body_effect(e->right)) {
            body_replace(&e->right, facts, 0);
            scalar_refold_expr(e->right);
        }

        if ((e->kind == EX_PRE || e->kind == EX_POST) && !v->type.pointers &&
            (v->type.base == TY_INT || v->type.base == TY_LONG) && facts->value[body_symbol(v)]) {
            known = body_clone(facts->value[body_symbol(v)]);
            operation = e->op == TOK_INC ? '+' : '-';
            amount = body_literal(type(TY_INT, 0), 1, e->location);
        } else if ((e->kind == EX_PRE || e->kind == EX_POST) && e->op == TOK_INC && v->owner &&
                   far_pointer(v->type) && width(pointed_type(value_type(v->type))) == 1 &&
                   body_literal_string_advance(old)) {
            known = body_clone(old);
            amount = body_literal(type(TY_INT, 0), 1, e->location);
        } else if (e->kind == EX_ASSIGN && (e->op == '+' || e->op == '-') && !v->type.pointers &&
                   v->type.base == TY_INT && e->right->kind == EX_INT &&
                   facts->value[body_symbol(v)] &&
                   same_type(common_type(v->type, e->right->type), promoted(v->type))) {
            known = body_clone(facts->value[body_symbol(v)]);
            operation = e->op;
            amount = body_clone(e->right);
        } else if (e->kind == EX_ASSIGN && e->op == '+' && v->owner && old &&
                   old->kind == EX_CAST && body_literal_function_add(old, e->right)) {
            known = body_clone(old);
            amount = body_clone(e->right);
        } else if (e->kind == EX_ASSIGN &&
                   (basic_integer_op(e->op) || e->op == '*' || e->op == '/' || e->op == '%') &&
                   !v->type.is_bool && old && wide_integer_literal(old) &&
                   wide_integer_literal(e->right) &&
                   same_type(common_type(v->type, e->right->type), promoted(v->type))) {
            known = body_clone(old);
            operation = e->op;
            amount = body_clone(e->right);
        } else if (e->kind == EX_ASSIGN && (e->op == TOK_SHL || e->op == TOK_SHR) &&
                   !v->type.pointers && !v->type.is_bool &&
                   (v->type.base == TY_CHAR || v->type.base == TY_INT || v->type.base == TY_LONG ||
                    v->type.base == TY_LONGLONG) &&
                   wide_integer_literal(e->right) && facts->value[body_symbol(v)] &&
                   wide_integer_literal(facts->value[body_symbol(v)])) {
            known = body_clone(facts->value[body_symbol(v)]);
            operation = e->op;
            amount = body_clone(e->right);
        } else if (e->kind == EX_ASSIGN && !v->type.pointers && v->type.base == TY_FLOAT &&
                   (e->op == '+' || e->op == '-' || e->op == '*' || e->op == '/') &&
                   body_exact_binary32_update(e->op, facts->value[body_symbol(v)], e->right)) {
            known = body_clone(facts->value[body_symbol(v)]);
            operation = e->op;
            amount = body_clone(e->right);
        } else if (e->kind == EX_ASSIGN && (e->op == '+' || e->op == '-') && v->type.pointers &&
                   !far_pointer(v->type) && e->right->kind == EX_INT &&
                   facts->value[body_symbol(v)]) {
            known = body_clone(facts->value[body_symbol(v)]);
            operation = e->op;
            amount = body_clone(e->right);
        }

        if (e->kind == EX_ASSIGN && !e->op && !v->type.pointers && v->type.base == TY_LONGLONG &&
            facts->value[body_symbol(v)] && !body_mutating(e->right))
            body_replace(&e->right, facts, 0);
    }

    body_kill_expr(facts, e);
    body_replace(at, facts, 0);
    e = *at;

    if (known) {
        if (v->type.pointers && known->kind == EX_BINARY && known->op == '+' &&
            known->right->kind == EX_INT) {
            uint32_t k = known->right->value, a = amount->value;

            known->right->value = (operation == '+' ? k + a : k - a) & 0xFFFF;
            facts->value[body_symbol(v)] = known;
            free_expression(amount);
        } else {
            Expr *sum =
                new_expr(EX_BINARY, e->location, v->type.pointers ? v->type : promoted(v->type));
            sum->op = operation;
            sum->left = known;
            sum->right = amount;
            scalar_refold_expr(sum);

            if (sum->kind == EX_INT && v->type.base == TY_CHAR)
                sum = convert(sum, unqualified_value(v->type));

            if (sum->kind == EX_INT ||
                (v->owner && sum->kind == EX_BINARY && v->type.base != TY_FLOAT &&
                 (operation == '+' || operation == '-'))) {
                facts->value[body_symbol(v)] = sum;
                uint32_t addend;

                if (v->owner &&
                    (sum->kind == EX_INT || function_address_relocation(sum, &addend) ||
                     (far_pointer(v->type) && scalar_string_offset(sum, &addend))) &&
                    (e->kind == EX_ASSIGN || e->kind == EX_PRE ||
                     (discarded && e->kind == EX_POST))) {
                    free_expression(e->right);
                    e->kind = EX_ASSIGN;
                    e->op = 0;
                    e->right = body_clone(sum);
                }
            } else
                free_expression(sum);
        }
    } else if (v && e->kind == EX_ASSIGN && !e->op) {
        Expr *source = e->right, *value;
        int memset_result = 0;

        if (v->type.pointers && !far_pointer(v->type)) {
            Expr *call = source;

            unsigned offset;

            if (call->kind == EX_CAST && call->left->type.pointers &&
                !far_pointer(call->left->type))
                call = call->left;

            Expr *destination = memset_destination(call);

            if (destination && body_repeatable_address(destination) &&
                (near_object_address(destination, &offset) || !body_mutating(call))) {
                source = destination;
                memset_result = 1;
            }
        }

        if ((!memset_result && !body_fact_value(source)) || loop_mentions(source, v))
            return;

        value = body_clone(source);

        if (!same_type(unqualified_value(v->type), unqualified_value(value->type))) {
            Expr *cast = new_expr(EX_CAST, e->location, v->type);

            cast->left = value;
            value = cast;
            scalar_refold_expr(value);
        }

        if (memset_result || body_fact_value(value))
            facts->value[body_symbol(v)] = value;
        else
            free_expression(value);
    }
}

static Statement *body_single(Statement *s)
{
    while (s && s->kind == ST_BLOCK && !s->next) {
        s = s->body;
    }

    return s;
}

static int body_step_direction(Expr *e, Symbol *v)
{
    uint32_t n;

    if (!e || !e->left || e->left->kind != EX_OBJECT || e->left->symbol != v)
        return 0;
    if (e->kind == EX_POST || e->kind == EX_PRE)
        return e->op == TOK_INC ? 1 : -1;
    if (e->kind == EX_ASSIGN && (e->op == '+' || e->op == '-') && integer_constant(e->right, &n) &&
        n == 1 && same_type(common_type(v->type, e->right->type), promoted(v->type)))
        return e->op == '+' ? 1 : -1;

    return 0;
}

static int body_unit_step(Expr *e, Symbol *v)
{
    return body_step_direction(e, v) == 1;
}

/* A finite exit from a single guarded progress step is equivalent to retrying
 * the predicate, then running the guarded actions once. Counter and bound are
 * private signed words, with a proven true entry and a nonoverflowing exit. */
static int body_retry_loop(Statement *s, BodyFacts *facts)
{
    Expr *c = s->expression, *entry;
    Statement *guard, *a;
    Symbol *v;
    uint32_t limit, start;
    int steps = 0;

    if (s->kind != ST_WHILE || !c || c->kind != EX_BINARY || (c->op != '<' && c->op != TOK_LE) ||
        c->left->kind != EX_OBJECT || !integer_constant(c->right, &limit))
        return 0;

    v = c->left->symbol;
    entry = facts->value[body_symbol(v)];

    if (!body_private(v) || v->type.pointers || v->type.base != TY_INT || v->type.is_unsigned ||
        !same_type(common_type(c->left->type, c->right->type), type(TY_INT, 0)) || !entry ||
        !integer_constant(entry, &start))
        return 0;
    if (c->op == '<')
        limit = (limit - 1) & 65535;
    if ((uint16_t)start != (uint16_t)limit || (int16_t)limit == 32767)
        return 0;

    guard = body_single(s->body);

    if (!guard || guard->next || guard->kind != ST_IF || guard->alternate ||
        body_mutating(guard->expression))
        return 0;
    if (scalar_writes_expr(guard->expression, v))
        return 0;

    a = body_single(guard->body);

    for (Statement *p = a; p; p = p->next) {
        if (p->kind != ST_EXPR)
            return 0;
        if (scalar_writes_expr(p->expression, v)) {
            if (!body_unit_step(p->expression, v) || ++steps != 1)
                return 0;
        }
    }

    if (steps != 1)
        return 0;

    {
        BodyFacts *inside = body_copy_facts(facts);
        Expr *test = body_clone(guard->expression), *neg;

        /* The counter retains the entry value on every retry */
        body_replace(&test, inside, 0);
        body_clear(inside);
        free(inside);
        neg = new_expr(EX_UNARY, test->location, type(TY_INT, 0));
        neg->op = '!';
        neg->left = test;
        free_expression(s->expression);
        s->expression = NULL;
        s->kind = ST_BLOCK;
        Statement *retry = body_statement(ST_WHILE, s->location);

        retry->expression = neg;
        retry->body = body_statement(ST_EMPTY, s->location);
        retry->next = a;
        s->body = retry;
        guard->body = NULL; /* ownership of the actions moved to the new block */
    }
    return 1;
}

static int body_flat_cost(Statement *s)
{
    int n = 0;

    for (; s; s = s->next) {
        if (s->kind == ST_BLOCK) {
            int k = body_flat_cost(s->body);

            if (k < 0)
                return -1;

            n += k;
        } else if (s->kind == ST_IF) {
            int yes = body_flat_cost(s->body), no = body_flat_cost(s->alternate);

            if (yes < 0 || no < 0)
                return -1;

            n += 1 + yes + no;
        } else if (s->kind == ST_EXPR)
            ++n;
        else if (s->kind != ST_EMPTY)
            return -1;

        if (n > 24)
            return -1;
    }

    return n;
}

static Statement *body_install_loop_actions(Statement *s, Statement *actions)
{
    Statement **entry = &s->initial;

    while (*entry) {
        entry = &(*entry)->next;
    }

    *entry = actions;
    free_statements(s->body);
    free_expression(s->expression);
    free_expression(s->step);
    s->kind = ST_BLOCK;
    s->body = s->initial;
    s->initial = NULL;
    s->expression = NULL;
    s->step = NULL;
    return actions;
}

static Statement *body_expand_loop(Statement *s, unsigned trips)
{
    Statement *actions = NULL, **tail = &actions;

    for (unsigned i = 0; i < trips; ++i) {
        *tail = body_clone_statements(s->body);
        while (*tail) {
            tail = &(*tail)->next;
        }

        if (s->step) {
            *tail = body_statement(ST_EXPR, s->location);
            (*tail)->expression = body_clone(s->step);
            tail = &(*tail)->next;
        }
    }

    return body_install_loop_actions(s, actions);
}

static void body_simulate_actions(Statement *s, BodyFacts *facts)
{
    for (; s; s = s->next) {
        if (s->kind == ST_FOR || s->kind == ST_WHILE || s->kind == ST_DO) {
            body_kill_statements(facts, s->initial);
            body_kill_expr(facts, s->expression);
            body_kill_expr(facts, s->step);
            body_kill_statements(facts, s->body);
            continue;
        }

        if (s->kind == ST_IF) {
            /* A conditional may kill a fact, but cannot publish a store on both paths */
            body_kill_expr(facts, s->expression);
            body_kill_statements(facts, s->body);
            body_kill_statements(facts, s->alternate);
            continue;
        }

        Expr *expression = body_clone(s->expression);

        body_expr(&expression, facts, 1);
        free_expression(expression);
        body_simulate_actions(s->body, facts);
    }
}

static int body_single_trip_region(Statement *s)
{
    for (; s; s = s->next) {
        switch (s->kind) {
        case ST_FOR:
        case ST_WHILE:
        case ST_DO:
            break;
        case ST_BLOCK:
        case ST_IF:
            if (!body_single_trip_region(s->body) || !body_single_trip_region(s->alternate))
                return 0;

            break;
        case ST_EXPR:
        case ST_EMPTY:
            break;
        default:
            return 0;
        }
    }

    return 1;
}

static int body_known_test(Expr *expression, BodyFacts *facts)
{
    Expr *test = body_clone(expression);
    uint32_t value = 0;
    int known;

    body_replace(&test, facts, 0);

    if (test->kind == EX_INT && test->type.pointers) {
        known = 1;
        value = test->value;
    } else
        known = (known_integer(test->type) || test->type.base == TY_LONG) &&
                integer_constant(test, &value);

    free_expression(test);
    return known ? (value != 0) : -1;
}

/* With an explicit initialization and no other writer, a global counter
 * also has a known short trip count. Expansion retains its original stores. */

static int body_short_trips(Statement *s, BodyFacts *facts, int budget)
{
    BodyFacts *trial;
    Statement *guard = body_single(s->body);
    int cost, trips, result, body_unused;

    if (cg.function->jump_label_count || !s->expression || body_effect(s->expression) ||
        (s->expression->kind == EX_INT && s->expression->value))
        return -1;

    cost = body_flat_cost(s->body);

    if (cost < 0 && !body_single_trip_region(s->body))
        return -1;
    if (s->kind != ST_DO) {
        result = body_known_test(s->expression, facts);

        if (result <= 0)
            return result;
    }

    body_unused = guard && !guard->next && guard->kind == ST_IF && !guard->alternate &&
                  !body_effect(guard->expression);
    trial = body_copy_facts(facts);

    for (trips = 1;; ++trips) {
        if (body_unused && body_known_test(guard->expression, trial) != 0)
            body_unused = 0;

        if (trips > (body_unused ? 8 : 4) ||
            (trips > 1 && (cost < 0 || cg.parser->no_loop_unroll || cost * trips > budget ||
                           body_asm_statements(s->body) ||
                           scalar_indirect(s->body, 1)))) {
            trips = -1;
            break;
        }

        if (!body_unused)
            body_simulate_actions(s->body, trial);

        if (s->step) {
            Expr *step = body_clone(s->step);

            body_expr(&step, trial, 1);
            free_expression(step);
        }

        result = body_known_test(s->expression, trial);

        if (result <= 0) {
            if (result < 0)
                trips = -1;

            break;
        }
    }

    body_clear(trial);
    free(trial);
    return trips;
}

enum {
    FIXED_INDEX_TRIPS = 4,
    FIXED_STORE_TRIPS = 16,
    FIXED_INDEX_BUDGET = 256,
    FIXED_INDEX_CONTROL_BYTES = 14,
    FIXED_SELECTION_BYTES = 26
};

typedef struct {
    Symbol *index;
    BodyFacts *invariants;
    Expr values[FIXED_STORE_TRIPS];
    unsigned trips, body_bytes, address_bytes, frame_accesses, indirect_accesses;
} FixedIndexLoop;

/* Constant subscripts through an opaque near pointer still require the
 * pointer load, but no longer need induction scaling on each iteration. */
static int body_fixed_pointer_index(Expr *e)
{
    unsigned levels = 0;

    while (e->kind == EX_DEREF) {
        Expr *address = e->left;
        uint32_t index;

        if (address->kind == EX_OBJECT && !address->type.array && address->type.pointers &&
            !far_pointer(address->type)) {
            e = address;
            ++levels;
            continue;
        }
        if (address->kind != EX_BINARY || address->op != '+' ||
            !value_type(address->left->type).pointers ||
            far_pointer(value_type(address->left->type)) ||
            !integer_constant(address->right, &index))
            return 0;

        e = address->left;
        ++levels;
    }

    return levels && e->kind == EX_OBJECT && !e->type.array && e->type.pointers;
}

/* Estimate the duplicated instruction bytes after folding the operands. An
 * indexed access only contributes savings when every copy resolves to the
 * same named home and a valid fixed offset. Frame-relative indexing has to
 * form a base address as well as scale the index. */
static int body_indexed_cost(Expr *e, FixedIndexLoop *loop)
{
    if (!e)
        return 1;
    if (loop->body_bytes > FIXED_INDEX_BUDGET || e->kind == EX_CALL || e->kind == EX_ADDRESS ||
        e->kind == EX_BITFIELD ||
        (!known_integer(e->type) && (e->type.pointers || e->type.array || e->type.base != TY_LONG)))
        return 0;

    if (e->kind == EX_DEREF || e->kind == EX_MEMBER) {
        Symbol *home = NULL;
        int indirect = 0;

        unsigned offset;

        if (loop_mentions(e, loop->index)) {
            for (unsigned i = 0; i < loop->trips; ++i) {
                Expr *copy = body_clone(e);
                Symbol *candidate;
                int displaced;

                scalar_replace_expr(&copy, loop->index, &loop->values[i]);
                body_replace(&copy, loop->invariants, 1);
                candidate = fixed_memory_object(copy, &offset);
                displaced = !candidate && body_fixed_pointer_index(copy);
                free_expression(copy);

                if (displaced) {
                    if (home)
                        return 0;

                    indirect = 1;
                    continue;
                }
                if (indirect || !candidate || (home && home != candidate))
                    return 0;

                home = candidate;
            }

            if (indirect) {
                loop->body_bytes += 9;
                loop->address_bytes += 8;
                ++loop->indirect_accesses;
                return 1;
            }

            loop->address_bytes += home->owner ? 12 : 5;

            if (home->owner)
                ++loop->frame_accesses;
        } else
            home = fixed_memory_object(e, &offset);

        if (!home || home->type.banked)
            return 0;

        loop->body_bytes += 3;
        return 1;
    }

    if ((e->kind == EX_PRE || e->kind == EX_POST) && !e->type.pointers && e->type.base == TY_INT &&
        e->left->kind == EX_OBJECT && body_private(e->left->symbol)) {
        /* A private word update can use one load, adjustment and store */
        loop->body_bytes += 6;
        return 1;
    }
    if (e->kind != EX_CAST)
        loop->body_bytes += (e->kind == EX_INT || e->kind == EX_OBJECT) ? 3 : 4;

    return body_indexed_cost(e->left, loop) && body_indexed_cost(e->right, loop) &&
           body_indexed_cost(e->third, loop);
}

static Expr *body_indexed_call_test(Statement *s)
{
    if (!s || s->kind != ST_IF || s->alternate)
        return NULL;

    Statement *arm = body_single(s->body);
    Expr *test = s->expression, *call = arm ? arm->expression : NULL;

    if (!arm || arm->next || arm->kind != ST_EXPR || !call || call->kind != EX_CALL ||
        !call->symbol || call->arg_count || test->kind != EX_BINARY ||
        (test->op != TOK_EQ && test->op != TOK_NE) || !word_integer(test->left->type) ||
        !word_integer(test->right->type))
        return NULL;

    return test;
}

static int body_indexed_region(Statement *s, FixedIndexLoop *loop)
{
    for (; s; s = s->next) {
        if (s->kind != ST_BLOCK && s->kind != ST_IF && s->kind != ST_EXPR && s->kind != ST_EMPTY)
            return 0;

        if (s->kind == ST_IF) {
            /* A one-sided word equality guard can branch over a direct call */
            Expr *test = body_indexed_call_test(s);

            if (test) {
                loop->body_bytes += 6;

                if (!body_indexed_cost(test->left, loop) || !body_indexed_cost(test->right, loop))
                    return 0;

                continue;
            }

            loop->body_bytes += 6;
        }

        if (!body_indexed_cost(s->expression, loop) || !body_indexed_region(s->body, loop) ||
            !body_indexed_region(s->alternate, loop))
            return 0;
    }

    return 1;
}

/* Fixed frame loads avoid the cursor update on every successful check */
static int body_fixed_call_scan(Statement *s, FixedIndexLoop *loop)
{
    uint32_t literal;

    s = body_single(s);
    Expr *test = body_indexed_call_test(s);

    return test && !s->next && loop->frame_accesses == 1 &&
           (integer_constant(test->left, &literal) || integer_constant(test->right, &literal)) &&
           loop->trips * loop->body_bytes <= 96;
}

static int body_indexed_values(Statement *s, FixedIndexLoop *loop, uint32_t start, int delta,
                               Expr *final)
{
    Type t = loop->index->type;

    unsigned bits = width(t) * 8;
    int64_t value =
        t.is_unsigned ? (int64_t)initializer_cast(start, t) : (int32_t)initializer_cast(start, t);
    int64_t limit = (INT64_C(1) << (bits - !t.is_unsigned)) - 1;
    int64_t minimum = t.is_unsigned ? 0 : -limit - 1;

    final->kind = EX_INT;
    final->type = t;
    final->location = s->location;

    for (;;) {
        Expr *test = body_clone(s->expression);
        uint32_t result;
        int known;

        final->value = initializer_cast((uint32_t)value, t);
        scalar_replace_expr(&test, loop->index, final);
        scalar_refold_expr(test);
        known = integer_constant(test, &result);
        free_expression(test);

        if (!known)
            return 0;
        if (!result)
            return loop->trips >= 2;
        if (loop->trips == FIXED_STORE_TRIPS || value + delta < minimum || value + delta > limit)
            return 0;

        loop->values[loop->trips++] = *final;
        value += delta;
    }
}

/* A batch of small fixed stores avoids a separate frame-address calculation
 * for every destination on each trip. Bound the emitted straight-line code. */
static int body_fixed_store_values(Expr *value, FixedIndexLoop *loop)
{
    for (unsigned i = 0; i < loop->trips; ++i) {
        Expr *copy = body_clone(value);

        scalar_replace_expr(&copy, loop->index, &loop->values[i]);
        scalar_refold_expr(copy);
        int literal = wide_integer_literal(copy);

        free_expression(copy);

        if (!literal)
            return 0;
    }

    return 1;
}

static int body_fixed_store_batch(Statement *s, FixedIndexLoop *loop)
{
    unsigned bytes = 0;
    int wide = 0;
    int static_short = !loop->frame_accesses && !loop->indirect_accesses && loop->address_bytes &&
                       loop->trips <= 3;

    if (loop->indirect_accesses == 1 && loop->trips <= FIXED_INDEX_TRIPS) {
        Statement *one = body_single(s);
        Expr *store = one && !one->next && one->kind == ST_EXPR ? one->expression : NULL;

        if (store && store->kind == EX_ASSIGN && !store->op && store->left->kind == EX_DEREF &&
            loop_mentions(store->left, loop->index) && store->right->kind == EX_BINARY &&
            (store->right->op == '/' || store->right->op == '%' || store->right->op == '*')) {
            return body_fixed_store_values(store->right, loop);
        }
    }

    if (!loop->frame_accesses && !static_short)
        return 0;

    s = body_single(s);

    if (static_short && s && s->kind == ST_IF && !s->next && !s->alternate &&
        !body_effect(s->expression)) {
        BodyFacts values = {0};

        for (unsigned i = 0; i < loop->trips; ++i) {
            values.value[body_symbol(loop->index)] = &loop->values[i];

            if (body_known_test(s->expression, &values) < 0)
                return 0;
        }

        s = body_single(s->body);
    }

    for (; s; s = s->next) {
        Expr *store = s->expression, *value;

        unsigned size;

        if (s->kind != ST_EXPR || !store || store->kind != EX_ASSIGN || store->op ||
            store->left->kind != EX_DEREF)
            return 0;

        Type t = store->left->type;

        if (!known_integer(t) && (t.pointers || t.array || t.base != TY_LONG))
            return 0;

        value = store->right;

        while (value->kind == EX_CAST && !value->type.pointers &&
               (known_integer(value->type) || value->type.base == TY_LONG)) {
            value = value->left;
        }

        if (value->kind != EX_INT && (value->kind != EX_OBJECT || value->symbol != loop->index) &&
            !(static_short && value->kind == EX_BINARY && body_fixed_store_values(value, loop)))
            return 0;

        size = width(t);
        wide |= size == 4;
        bytes += size == 4 ? 12 : size == 1 ? 10 : 6;
    }

    if (static_short)
        return bytes * (loop->trips - 1) <= FIXED_INDEX_CONTROL_BYTES;

    return (wide || loop->frame_accesses >= 2) && bytes * loop->trips <= FIXED_INDEX_BUDGET;
}

/* Fixed offsets remove both the scan induction and the dynamic index capture */
static int body_fixed_selection_batch(Statement *s, FixedIndexLoop *loop)
{
    Expr *test, *best, *value, *update, *select;
    Statement *arm;

    s = body_single(s);

    if (s && !s->next && s->kind == ST_EXPR && loop->trips == 2 && loop->address_bytes) {
        Expr *store = s->expression;

        if (store && store->kind == EX_ASSIGN && !store->op && store->left->kind == EX_OBJECT &&
            word_integer(store->left->type) && store->right->kind == EX_CHOOSE) {
            Expr *choice = store->right, *condition = choice->left;

            return condition->kind == EX_BINARY && comparison(condition->op) &&
                   condition->op != TOK_EQ && condition->op != TOK_NE &&
                   (body_equal(choice->right, store->left) ||
                    body_equal(choice->third, store->left)) &&
                   loop->body_bytes * loop->trips <= FIXED_INDEX_BUDGET;
        }
    }

    if (!s || s->next || s->kind != ST_IF || s->alternate || !(test = s->expression) ||
        test->kind != EX_BINARY || !comparison(test->op) || test->op == TOK_EQ ||
        test->op == TOK_NE)
        return 0;

    best = test->left;
    value = test->right;

    if (best->kind != EX_OBJECT) {
        best = test->right;
        value = test->left;
    }

    if (best->kind != EX_OBJECT || !word_integer(best->type) || !body_private(best->symbol) ||
        value->kind != EX_DEREF || !word_integer(value->type) ||
        !loop_mentions(value, loop->index) || loop->frame_accesses || loop->indirect_accesses)
        return 0;

    arm = body_single(s->body);

    if (!arm || !arm->next || arm->next->next || arm->kind != ST_EXPR || arm->next->kind != ST_EXPR)
        return 0;

    update = arm->expression;
    select = arm->next->expression;

    if (update && update->kind == EX_ASSIGN && !body_equal(update->left, best)) {
        Expr *swap = update;

        update = select;
        select = swap;
    }

    return update && update->kind == EX_ASSIGN && !update->op && body_equal(update->left, best) &&
           body_equal(update->right, value) && select && select->kind == EX_ASSIGN && !select->op &&
           select->left->kind == EX_OBJECT && word_integer(select->left->type) &&
           body_private(select->left->symbol) && select->left->symbol != best->symbol &&
           select->right->kind == EX_OBJECT && select->right->symbol == loop->index &&
           FIXED_SELECTION_BYTES * (loop->trips - 1) <= FIXED_INDEX_BUDGET;
}

/* Favor fixed-offset copies when several frame accesses would otherwise
 * rebuild addresses. Leave inexpensive counted and cursor loops to the
 * backend. The index is private, so only its final value can escape the loop. */
static Statement *body_expand_fixed_indices(Statement *s, BodyFacts *facts)
{
    FixedIndexLoop loop = {0};
    Expr final = {0}, *init;
    Statement *initial, *actions = NULL, **tail = &actions;
    uint32_t start;
    int delta, profitable;
    Statement selection = *s;
    int pre =
        s->expression && s->expression->kind == EX_PRE && s->expression->op == TOK_DEC && !s->step;

    if (cg.parser->no_loop_unroll || cg.parser->no_indexed_operands ||
        cg.function->jump_label_count || s->kind != ST_FOR || !s->expression ||
        (!pre && body_effect(s->expression)) || !scalar_indirect(s->body, 0))
        return NULL;

    initial = body_single(s->initial);

    if (!initial || initial->next || initial->kind != ST_EXPR)
        return NULL;

    init = initial->expression;

    if (!init || init->kind != EX_ASSIGN || init->op || init->left->kind != EX_OBJECT)
        return NULL;

    loop.index = init->left->symbol;

    if (loop.index->type.is_bool || !body_fact_home(loop.index) ||
        (!known_integer(loop.index->type) && loop.index->type.base != TY_LONG) ||
        !facts->value[body_symbol(loop.index)] ||
        !integer_constant(facts->value[body_symbol(loop.index)], &start) ||
        scalar_writes(s->body, loop.index) || volatile_statements(s->body))
        return NULL;

    if (pre) {
        if (!start || start > FIXED_INDEX_TRIPS + 1 || !body_equal(s->expression->left, init->left))
            return NULL;

        --start;
        delta = -1;
        selection.expression = s->expression->left;
    } else if (!(delta = body_step_direction(s->step, loop.index)))
        return NULL;

    if (!body_indexed_values(&selection, &loop, start, delta, &final))
        return NULL;

    loop.invariants = body_copy_facts(facts);
    body_kill_statements(loop.invariants, s->body);
    profitable = body_indexed_region(s->body, &loop);
    body_clear(loop.invariants);
    free(loop.invariants);
    unsigned control_bytes = FIXED_INDEX_CONTROL_BYTES + (width(loop.index->type) == 4 ? 18 : 0);

    if (!profitable)
        return NULL;
    if ((loop.trips > FIXED_INDEX_TRIPS ||
         (loop.frame_accesses < (width(loop.index->type) == 4 || loop.trips <= 3 ? 1u : 2u) &&
          loop.indirect_accesses < 2) ||
         loop.trips * loop.body_bytes > FIXED_INDEX_BUDGET ||
         loop.trips * loop.body_bytes > loop.body_bytes + loop.address_bytes + control_bytes) &&
        !body_fixed_store_batch(s->body, &loop) && !body_fixed_selection_batch(s->body, &loop) &&
        !body_fixed_call_scan(s->body, &loop))
        return NULL;

    for (unsigned i = 0; i < loop.trips; ++i) {
        *tail = body_clone_statements(s->body);
        scalar_replace(*tail, loop.index, &loop.values[i]);
        scalar_refold(*tail);

        while (*tail) {
            tail = &(*tail)->next;
        }
    }

    if (loop_observed_outside(cg.function->body, s, loop.index)) {
        Expr *store = new_expr(EX_ASSIGN, s->location, loop.index->type);

        store->left = body_object(loop.index, s->location);
        store->right = body_clone(&final);
        *tail = body_statement(ST_EXPR, s->location);
        (*tail)->expression = store;
    }

    return body_install_loop_actions(s, actions);
}

/* Give the normal fact pass a separate definition when the subscript writes
 * a private index that neither the array base nor the RHS can observe. */
static void body_split_index_store(Statement *s, BodyFacts *facts)
{
    Expr *store = s->expression, *address, *index;
    Symbol *home;
    Statement *write;
    uint32_t value;

    if (!store || store->kind != EX_ASSIGN || store->left->kind != EX_DEREF)
        return;

    address = store->left->left;

    if (address->kind != EX_BINARY || address->op != '+' ||
        !value_type(address->left->type).pointers)
        return;

    index = address->right;

    if ((index->kind != EX_ASSIGN && index->kind != EX_PRE && index->kind != EX_POST) ||
        index->left->kind != EX_OBJECT || !known_integer(index->type))
        return;

    home = index->left->symbol;

    if (!body_private(home) || loop_mentions(address->left, home) ||
        loop_mentions(store->right, home))
        return;

    if (index->kind == EX_ASSIGN) {
        if (index->op || index->right->kind != EX_INT || !integer_constant(index->right, &value))
            return;
    } else {
        Expr *known = facts->value[body_symbol(home)];
        uint32_t updated;

        if (!known || !integer_constant(known, &value))
            return;

        updated = index->op == TOK_INC ? value + 1 : value - 1;

        if (index->kind == EX_PRE)
            value = updated;

        index->kind = EX_ASSIGN;
        index->op = 0;
        index->right = body_literal(index->type, updated, index->location);
    }

    address->right = body_literal(index->type, value, index->location);
    write = body_statement(ST_EXPR, s->location);
    write->expression = store;
    write->next = s->next;
    s->expression = index;
    s->next = write;
}

static void body_split_update_value(Statement *s, BodyFacts *facts)
{
    Expr *e = s->expression, *update, **value = NULL;

    if (!e || cg.function->uses_wide)
        return;
    if (e->kind == EX_ASSIGN && !e->op && numeric(e->type) && e->left->kind == EX_OBJECT)
        value = &e->right;

    if (e->kind == EX_CALL && !e->left && e->symbol) {
        for (unsigned i = 0; i < e->arg_count; ++i) {
            if (e->args[i]->kind == EX_INT)
                continue;
            if (value || e->args[i]->kind != EX_ASSIGN)
                return;

            value = &e->args[i];
        }
    }

    if (!value || (update = *value)->kind != EX_ASSIGN || update->left->kind != EX_OBJECT ||
        !body_fact_home(update->left->symbol) || body_effect(update->right))
        return;

    body_expr(value, facts, 0);
    update = *value;

    if (update->kind != EX_ASSIGN || update->op || !wide_integer_literal(update->right) ||
        !same_type(unqualified_value(update->type), unqualified_value(update->right->type)))
        return;

    *value = body_clone(update->right);

    Statement *result = body_statement(ST_EXPR, s->location);

    result->expression = e;
    result->next = s->next;
    s->expression = update;
    s->next = result;
}

static void body_forward_fixed_load(Expr **at, Symbol *home, unsigned offset, Expr *value)
{
    Expr *e = *at;

    unsigned from;

    if (!e || e->kind == EX_ADDRESS)
        return;

    if ((e->kind == EX_MEMBER || e->kind == EX_DEREF) && fixed_memory_object(e, &from) == home) {
        if (from == offset &&
            same_type(unqualified_value(e->type), unqualified_value(value->type))) {
            *at = body_clone(value);
            free_expression(e);
            return;
        }

        unsigned written = width(value->type), read = width(e->type);

        if (wide_integer_literal(value) && known_integer(e->type) && !e->type.is_bool &&
            !volatile_expression(e) && written <= 4 && read && read < written && from >= offset &&
            from - offset <= written - read) {
            /* Extract the covered little-endian bytes in the read's signedness */
            *at = body_literal(e->type, value->value >> (8 * (from - offset)), e->location);
            free_expression(e);
            return;
        }
    }

    body_forward_fixed_load(&e->left, home, offset, value);
    body_forward_fixed_load(&e->right, home, offset, value);
    body_forward_fixed_load(&e->third, home, offset, value);
}

static void body_adjacent_fixed_value(Statement *s, BodyFacts *facts)
{
    Expr *store = s->expression;
    Statement *next = s->next;

    unsigned offset, string_offset;

    if (!next || !store || store->kind != EX_ASSIGN || store->op ||
        (store->left->kind != EX_MEMBER && store->left->kind != EX_DEREF) ||
        (!(store->right->kind == EX_INT && numeric(store->right->type)) &&
         !scalar_string_offset(store->right, &string_offset)) ||
        !same_type(unqualified_value(store->left->type), unqualified_value(store->right->type)) ||
        volatile_expression(store))
        return;

    Symbol *home = fixed_memory_object(store->left, &offset);

    unsigned width_stored = width(store->left->type);

    if (!home)
        return;

    BodyFacts empty = {0};
    int crossed_store = 0;

    for (unsigned budget = 0; next && budget < 8; ++budget, next = next->next) {
        Expr **use, *assignment;
        Symbol *other = NULL;

        unsigned address = 0, bytes = 0;

        if (next->kind == ST_EMPTY)
            continue;

        while (next->kind == ST_BLOCK && next->body) {
            next = next->body;
        }

        assignment = next->expression;

        if (next->kind == ST_EXPR && assignment && assignment->kind == EX_ASSIGN &&
            !assignment->op && !body_effect(assignment->left) &&
            !volatile_expression(assignment->left)) {
            use = &assignment->right;
            other = fixed_memory_object(assignment->left, &address);
            bytes = width(assignment->left->type);
        } else if (next->kind == ST_RETURN || next->kind == ST_IF)
            use = &next->expression;
        else
            break;

        if (!*use || body_effect(*use))
            break;
        if (!crossed_store)
            body_replace(use, facts, 0);

        body_forward_fixed_load(use, home, offset, store->right);
        body_replace(use, &empty, 0);

        if (!other ||
            (other == home && address < offset + width_stored && offset < address + bytes))
            break;

        crossed_store = 1;
    }
}

/* An unsigned unit step reaches zero by wraparound from any nonzero
 * value. A repeated, independent scalar assignment has one effect. */
static void body_fold_invariant_wrap(Statement *s)
{
    Expr *index = s->expression, *step = s->step, *assignment;
    Statement *body, *finish;

    if (s->kind != ST_FOR || s->initial || cg.function->jump_label_count || !index ||
        index->kind != EX_OBJECT || !known_integer(index->type) || !index->type.is_unsigned ||
        index->type.is_bool || !body_step_direction(step, index->symbol) || volatile_statement(s))
        return;

    body = body_single(s->body);

    if (!body || body->next || body->kind != ST_EXPR || !(assignment = body->expression) ||
        assignment->kind != EX_ASSIGN || assignment->op || assignment->left->kind != EX_OBJECT ||
        !known_integer(assignment->left->type) || assignment->left->symbol == index->symbol ||
        !literal_integer_tree(assignment->right) ||
        loop_mentions(assignment->right, index->symbol) ||
        loop_mentions(assignment->right, assignment->left->symbol))
        return;

    finish = body_statement(ST_EXPR, s->location);
    finish->expression = new_expr(EX_ASSIGN, s->location, index->type);
    finish->expression->left = body_clone(index);
    finish->expression->right = body_literal(index->type, 0, s->location);
    body->next = finish;
    free_expression(step);
    s->step = NULL;
    s->kind = ST_IF;
}

static void body_flow(Statement *s, BodyFacts *facts);

/* The second comparison of a selected minimum or maximum has one known
 * result per arm. Its bound must remain unchanged by the selected store. */
static void body_selected_bound_guard(Statement *s)
{
    Statement *guard = s->next;
    Expr *set = s->expression;

    if (s->kind != ST_EXPR || !set || set->kind != EX_ASSIGN || set->op || !guard ||
        guard->kind != ST_IF || guard->alternate || cg.function->jump_label_count ||
        set->right->kind != EX_CHOOSE || !word_integer(set->left->type) || volatile_expression(set))
        return;

    Expr *pick = set->right, *test = pick->left, *again = guard->expression;

    if (test->kind != EX_BINARY || !again || again->kind != EX_BINARY ||
        !((test->op == '<' && again->op == TOK_GE) || (test->op == '>' && again->op == TOK_LE)) ||
        !body_equal(pick->right, test->left) || !body_equal(pick->third, test->right) ||
        !body_equal(again->left, set->left) || !body_equal(again->right, test->right) ||
        !same_type(unqualified_value(set->left->type), unqualified_value(test->left->type)) ||
        !same_type(unqualified_value(set->left->type), unqualified_value(test->right->type)) ||
        body_effect(pick))
        return;

    unsigned offset;
    Symbol *home = direct_memory_object(set->left, &offset);
    Expr *bound = test->right;

    if (bound->kind == EX_BINARY && (bound->op == '+' || bound->op == '-') &&
        bound->right->kind == EX_INT)
        bound = bound->left;
    if (!home || (bound->kind != EX_INT && (bound->kind != EX_OBJECT || bound->symbol == home)))
        return;

    Statement *yes = body_statement(ST_EXPR, s->location),
              *no = body_statement(ST_EXPR, s->location);
    no->expression = body_clone(set);
    free_expression(no->expression->right);
    no->expression->right = pick->third;
    yes->expression = set;
    set->right = pick->right;
    no->next = guard->body;
    guard->body = NULL;
    s->expression = test;
    s->kind = ST_IF;
    s->body = yes;
    s->alternate = body_statement(ST_BLOCK, s->location);
    s->alternate->body = no;
    s->next = guard->next;
    free(pick);
    free_expression(guard->expression);
    free(guard);
}

/* A direct return leaves the false edge as the only successor */
static void body_guard_fallthrough(Statement *s, BodyFacts *facts)
{
    Statement *arm = body_single(s->body);
    Expr *test = s->expression, *object = test;
    uint32_t value = 0;

    if (cg.parser->no_known_values || cg.function->jump_label_count || s->alternate || !arm ||
        arm->next || arm->kind != ST_RETURN || body_asm_statements(cg.function->body))
        return;
    if (test->kind == EX_BINARY && test->op == TOK_NE && test->right->kind == EX_INT) {
        object = test->left;
        value = test->right->value;

        if (!same_type(unqualified_value(object->type), unqualified_value(test->right->type)))
            return;
    }
    if (object->kind != EX_OBJECT || !known_integer(object->type) || !body_private(object->symbol))
        return;

    unsigned index = body_symbol(object->symbol);
    free_expression(facts->value[index]);
    facts->value[index] = body_literal(object->type, value, object->location);
}

static void body_flow_until(Statement *s, Statement *end, BodyFacts *facts)
{
    for (; s && s != end; s = s->next) {
        body_fold_invariant_wrap(s);
        body_retry_loop(s, facts);
        body_selected_bound_guard(s);

        switch (s->kind) {
        case ST_EXPR:
            body_split_update_value(s, facts);
            body_split_index_store(s, facts);
            body_expr(&s->expression, facts, 1);
            body_adjacent_fixed_value(s, facts);
            break;
        case ST_RETURN:
            body_expr(&s->expression, facts, 0);
            break;
        case ST_BLOCK:
            body_flow_until(s->body, NULL, facts);
            break;
        case ST_IF: {
            BodyFacts *other;

            body_expr(&s->expression, facts, 0);

            if (s->expression->kind == EX_INT) {
                Statement *chosen = s->expression->value ? s->body : s->alternate;

                free_expression(s->expression);
                s->expression = NULL;
                s->kind = ST_BLOCK;
                s->body = chosen;
                s->alternate = NULL;
                body_flow(s->body, facts);
                break;
            }

            other = body_copy_facts(facts);
            body_flow(s->body, facts);
            body_flow(s->alternate, other);

            // Keep only the facts both arms agree on
            for (unsigned i = 0; i < BODY_SLOTS; ++i) {
                if (!body_equal(facts->value[i], other->value[i])) {
                    free_expression(facts->value[i]);
                    facts->value[i] = NULL;
                }
            }

            body_clear(other);
            free(other);
            body_guard_fallthrough(s, facts);
            break;
        }
        case ST_FOR:
        case ST_WHILE:
        case ST_DO: {
            BodyFacts *inside;
            Statement *expanded;
            int trips;

            body_flow(s->initial, facts);
            expanded = body_expand_fixed_indices(s, facts);

            if (expanded) {
                body_flow(expanded, facts);
                break;
            }

            trips = body_short_trips(s, facts, 24);

            if (trips >= 0) {
                body_flow(body_expand_loop(s, (unsigned)trips), facts);
                break;
            }

            // Inside the loop, forget anything the test, step or body may change
            inside = body_copy_facts(facts);
            body_kill_expr(inside, s->expression);
            body_kill_expr(inside, s->step);
            body_kill_statements(inside, s->body);
            body_flow(s->body, inside);
            body_clear(inside);
            free(inside);
            body_kill_expr(facts, s->expression);
            body_kill_expr(facts, s->step);
            body_kill_statements(facts, s->body);
            break;
        }
        case ST_SWITCH:
        case ST_CASE:
        case ST_BREAK:
        case ST_CONTINUE:
            body_clear(facts);
            break;
        default:
            break;
        }
    }
}

static void body_flow(Statement *s, BodyFacts *facts)
{
    body_flow_until(s, NULL, facts);
}

static unsigned body_reads(Expr *e, Symbol *v, int discarded)
{
    unsigned i, n = 0;

    if (!e)
        return 0;
    if (e->kind == EX_OBJECT && e->symbol == v)
        return 1;
    if (discarded && (e->kind == EX_ASSIGN || e->kind == EX_PRE || e->kind == EX_POST) &&
        e->left->kind == EX_OBJECT && e->left->symbol == v)
        return body_reads(e->right, v, 0);

    n = body_reads(e->left, v, 0) + body_reads(e->right, v, 0) + body_reads(e->third, v, 0);

    for (i = 0; i < e->arg_count; ++i) {
        n += body_reads(e->args[i], v, 0);
    }

    return n;
}

static unsigned body_statement_reads(Statement *s, Symbol *v)
{
    unsigned n = 0;

    for (; s; s = s->next) {
        n += body_reads(s->expression, v, s->kind == ST_EXPR) + body_reads(s->step, v, 1) +
             body_statement_reads(s->body, v) + body_statement_reads(s->alternate, v) +
             body_statement_reads(s->initial, v);
    }

    return n;
}

static int body_discard_effect(Expr *e)
{
    if (!e)
        return 0;
    if (e->kind == EX_CALL || e->kind == EX_ASSIGN ||
        e->kind == EX_PRE || e->kind == EX_POST || volatile_expression(e) ||
        (e->type.base == TY_DOUBLE && wide_scalar(value_type(e->type))))
        return 1;
    if (body_discard_effect(e->left) || body_discard_effect(e->right) ||
        body_discard_effect(e->third))
        return 1;

    for (unsigned i = 0; i < e->arg_count; ++i) {
        if (body_discard_effect(e->args[i]))
            return 1;
    }

    return 0;
}

static void body_drop_expr(Expr **at, Symbol *v)
{
    Expr *e = *at;

    if (!e)
        return;

    if ((e->kind == EX_ASSIGN || e->kind == EX_PRE || e->kind == EX_POST) &&
        e->left->kind == EX_OBJECT && e->left->symbol == v) {
        if (cg.function->jump_label_count && e->right && !body_effect(e->right) &&
            !literal_integer_tree(e->right))
            return;
        if (scalar_leaf_parameter(cg.function, v))
            return;
        if (v->type.base == TY_LONGLONG && !v->type.pointers &&
            (e->kind != EX_ASSIGN || e->op || !e->right || !wide_integer_literal(e->right)))
            return;

        Expr *value = e->right;

        e->right = NULL;
        free_expression(e);
        *at = value;
        int effect = !v->type.pointers && (v->type.base == TY_LONG || v->type.base == TY_LONGLONG)
                         ? body_discard_effect(value)
                         : body_effect(value);

        if (value && !effect) {
            free_expression(value);
            *at = NULL;
        }
    }
}

static void body_drop_stores(Statement *s, Symbol *v)
{
    for (; s; s = s->next) {
        if (s->kind == ST_EXPR) {
            body_drop_expr(&s->expression, v);

            if (!s->expression)
                s->kind = ST_EMPTY;
        }

        body_drop_expr(&s->step, v);
        body_drop_stores(s->body, v);
        body_drop_stores(s->alternate, v);
        body_drop_stores(s->initial, v);
    }
}

static void body_dead_locals(Function *f)
{
    unsigned round, i, j;
    int structured = !f->jump_label_count && !find_symbol(cg.parser, "$basic_asm");

    for (round = 0; round < 4; ++round) {
        for (i = 0; i < cg.parser->symbol_count; ++i) {
            Symbol *v = &cg.parser->symbols[i];

            unsigned bytes, offset;
            int single = !f->uses_wide && !v->type.pointers && v->type.base == TY_FLOAT;
            int wide_integer = structured && !v->type.pointers && v->type.base == TY_LONGLONG;

            if (v->owner != f->id || !v->offset ||
                (!body_private(v) && !body_private_callback(v) &&
                 !((single || wide_integer) && body_fact_home(v))))
                continue;

            if (scalar_leaf_parameter(f, v))
                continue;
            if (body_statement_reads(f->body, v))
                continue;

            body_drop_stores(f->body, v);

            if (statement_references(f->body, v))
                continue;

            bytes = (width(v->type) + 1) & ~1u;
            offset = v->offset;
            v->offset = 0;

            for (j = 0; j < cg.parser->symbol_count; ++j) {
                if (cg.parser->symbols[j].owner == f->id && cg.parser->symbols[j].offset > offset)
                    cg.parser->symbols[j].offset -= bytes;
            }

            f->slots -= bytes;
        }
    }
}

static Statement *body_flatten(Statement *s)
{
    Statement *head = NULL, **tail = &head;

    while (s) {
        Statement *next = s->next;

        s->next = NULL;

        if (s->kind == ST_EMPTY)
            free(s);
        else if (s->kind == ST_BLOCK) {
            *tail = body_flatten(s->body);
            s->body = NULL;
            free(s);
        } else
            *tail = s;

        while (*tail) {
            tail = &(*tail)->next;
        }

        s = next;
    }

    return head;
}

static unsigned body_cursor_step(Statement *s, Symbol **cursor)
{
    Expr *e = s->expression;
    uint32_t count = 1;

    unsigned size;

    if (s->kind != ST_EXPR || !e || !e->left || e->left->kind != EX_OBJECT)
        return 0;

    *cursor = e->left->symbol;
    if (!body_private(*cursor) || !(*cursor)->type.pointers || far_pointer((*cursor)->type))
        return 0;

    if (e->kind == EX_ASSIGN && e->op == '+') {
        if (!integer_constant(e->right, &count) || count > 65535)
            return 0;
    } else if ((e->kind != EX_PRE && e->kind != EX_POST) || e->op != TOK_INC)
        return 0;

    size = increment_step((*cursor)->type);
    return size && count <= 65535 / size ? (unsigned)count * size : 0;
}

static int body_cursor_written(Statement *s, Statement *stop, Symbol *v)
{
    for (; s && s != stop; s = s->next) {
        if (scalar_writes_expr(s->expression, v) || scalar_writes_expr(s->step, v) ||
            body_cursor_written(s->initial, NULL, v) || body_cursor_written(s->body, NULL, v) ||
            body_cursor_written(s->alternate, NULL, v))
            return 1;
    }

    return 0;
}

static Expr *body_cursor_base(Statement *head, Statement *loop, Symbol *v)
{
    Expr *base = NULL;

    for (; head != loop; head = head->next) {
        Expr *e = head->expression;

        if (!body_cursor_written(head, head->next, v))
            continue;

        base = NULL;

        if (head->kind == ST_EXPR && e && e->kind == EX_ASSIGN && !e->op &&
            e->left->kind == EX_OBJECT && e->left->symbol == v) {
            unsigned offset;
            Symbol *root = near_object_address(e->right, &offset);

            if (root && root->type.array && !root->owner && !root->type.banked)
                base = e->right;
        }
    }

    return base;
}

static void body_cursor_replace(Expr **at, Symbol *cursor, Expr *address)
{
    Expr *e = *at;

    unsigned i;

    if (!e)
        return;
    if (e->kind == EX_OBJECT && e->symbol == cursor) {
        *at = body_clone(address);
        free_expression(e);
        return;
    }

    body_cursor_replace(&e->left, cursor, address);
    body_cursor_replace(&e->right, cursor, address);
    body_cursor_replace(&e->third, cursor, address);

    for (i = 0; i < e->arg_count; ++i) {
        body_cursor_replace(&e->args[i], cursor, address);
    }
}

static void body_cursor_substitute(Statement *s, Statement *stop, Symbol *cursor, Expr *address)
{
    for (; s && s != stop; s = s->next) {
        body_cursor_replace(&s->expression, cursor, address);
        body_cursor_replace(&s->step, cursor, address);
        body_cursor_substitute(s->initial, NULL, cursor, address);
        body_cursor_substitute(s->body, NULL, cursor, address);
        body_cursor_substitute(s->alternate, NULL, cursor, address);
    }
}

static Expr *body_shared_cursor_address(Symbol *cursor, Expr *base, Symbol *index,
                                        unsigned displacement, Location at)
{
    Type bytes = pointer_to(type(TY_CHAR, 0));
    Expr *address = new_expr(EX_CAST, at, cursor->type), *sum = new_expr(EX_BINARY, at, bytes);

    unsigned base_offset;
    Symbol *object = near_object_address(base, &base_offset);

    address->left = sum;
    sum->op = '+';
    sum->left = new_expr(EX_CAST, at, bytes);
    sum->left->left = body_object(object, at);
    sum->right = body_object(index, at);

    if (base_offset + displacement) {
        Expr *offset = new_expr(EX_BINARY, at, bytes);

        offset->op = '+';
        offset->left = sum->left;
        offset->right = body_literal(index->type, (base_offset + displacement) & 65535u, at);
        sum->left = offset;
    }

    return address;
}

static void body_branched_cursor_use(Expr **e, Symbol *cursor, Expr *base, Symbol *index,
                                     unsigned displacement)
{
    if (!index || !loop_mentions(*e, cursor))
        return;

    Expr *address = body_shared_cursor_address(cursor, base, index, displacement, (*e)->location);

    body_cursor_replace(e, cursor, address);
    free_expression(address);
}

/* Analyze simple conditional paths up to the shared loop step. A continue
 * bypasses that step, so it must also bypass every cursor advance */
static int body_branched_cursor(Statement *s, Statement *stop, Symbol *cursor, Expr *base,
                                Symbol *index, int displacement)
{
    for (; s && s != stop; s = s->next) {
        Expr *e = s->expression;

        switch (s->kind) {
        case ST_EMPTY:
            break;
        case ST_BLOCK:
            displacement = body_branched_cursor(s->body, NULL, cursor, base, index, displacement);
            break;
        case ST_IF: {
            if (scalar_writes_expr(e, cursor))
                return -1;

            body_branched_cursor_use(&s->expression, cursor, base, index, (unsigned)displacement);
            int yes = body_branched_cursor(s->body, NULL, cursor, base, index, displacement);
            int no = body_branched_cursor(s->alternate, NULL, cursor, base, index, displacement);

            if (yes == -1 || no == -1 || (yes >= 0 && no >= 0 && yes != no))
                return -1;

            displacement = yes >= 0 ? yes : no;
            break;
        }
        case ST_EXPR: {
            Symbol *v = NULL;

            unsigned step = body_cursor_step(s, &v);

            if (step && v == cursor) {
                if (index) {
                    free_expression(s->expression);
                    s->expression = NULL;
                    s->kind = ST_EMPTY;
                }

                if (step > 65535u - (unsigned)displacement)
                    return -1;

                displacement += (int)step;
                break;
            }

            if (e && e->kind == EX_ASSIGN && !e->op && e->left->kind == EX_DEREF &&
                e->left->left->kind == EX_POST && e->left->left->op == TOK_INC &&
                lftr_object(e->left->left->left, cursor)) {
                step = increment_step(cursor->type);

                if (loop_mentions(e->right, cursor) || !step ||
                    step > 65535u - (unsigned)displacement)
                    return -1;

                if (index) {
                    free_expression(e->left->left);
                    e->left->left = body_shared_cursor_address(cursor, base, index,
                                                               (unsigned)displacement, e->location);
                }

                displacement += (int)step;
                break;
            }

            if (scalar_writes_expr(e, cursor))
                return -1;

            body_branched_cursor_use(&s->expression, cursor, base, index, (unsigned)displacement);
            break;
        }
        case ST_CONTINUE:
            return displacement == 0 ? -2 : -1;
        case ST_BREAK:
            return -2;
        case ST_RETURN:
            if (scalar_writes_expr(e, cursor))
                return -1;

            body_branched_cursor_use(&s->expression, cursor, base, index, (unsigned)displacement);
            return -2;
        default:
            return -1;
        }

        if (displacement < 0)
            return displacement;
    }

    return displacement;
}

static int body_cursor_bound_stores(Statement *s, Statement *stop, Symbol *bound, Expr **stores,
                                    unsigned *count)
{
    for (; s && s != stop; s = s->next) {
        Expr *set = plain_assignment(s);

        if (set && set->left->symbol == bound) {
            Type t = value_type(set->right->type);

            if (*count == 8 || !t.pointers || far_pointer(t))
                return 0;

            stores[(*count)++] = set;
        }

        if (!body_cursor_bound_stores(s->initial, NULL, bound, stores, count) ||
            !body_cursor_bound_stores(s->body, NULL, bound, stores, count) ||
            !body_cursor_bound_stores(s->alternate, NULL, bound, stores, count))
            return 0;
    }

    return 1;
}

// A changing end pointer can force each unbounded array address to be rebuilt in the loop
static int body_reloads_cursor_limit(Statement *loop, Symbol **cursors, unsigned count)
{
    Expr *test = loop->expression;

    if (count < 3u || test->kind != EX_BINARY || test->op != TOK_NE) {
        return 0;
    }

    for (unsigned i = 0; i < count; ++i) {
        Expr *limit = NULL;
        Expr *stores[8];
        unsigned writes = 0;

        if (lftr_object(test->left, cursors[i])) {
            limit = test->right;
        } else if (lftr_object(test->right, cursors[i])) {
            limit = test->left;
        }

        if (!limit || limit->kind != EX_OBJECT || !limit->type.pointers ||
            !body_cursor_bound_stores(loop->body->body, NULL, limit->symbol, stores, &writes)) {
            continue;
        }

        for (unsigned j = 0; j < writes; ++j) {
            unsigned offset;

            if (!near_object_address(stores[j]->right, &offset)) {
                return 1;
            }
        }
    }

    return 0;
}

/* Lockstep near cursors starting at fixed arrays share a byte induction
 * variable. Only the common trailing update changes the offset, so an early
 * continue keeps every cursor at its original element. Other cursors may
 * complete the same advance across branches before that common step. */
static void body_share_cursors(Function *f, Statement **head)
{
    Statement **link;

    unsigned serial = 0;

    for (link = head; *link; link = &(*link)->next) {
        Statement *loop = *link, *s, *first = NULL, *init;
        Symbol *cursors[8], *index;
        Expr *bases[8];

        unsigned count = 0, stride = 0, i, trailing;
        char name[64];
        Type word = type(TY_INT, 0);

        word.is_unsigned = 1;

        if (loop->kind != ST_WHILE || !loop->body || loop->body->kind != ST_BLOCK || !loop->expression)
            continue;

        for (s = loop->body->body; s; s = s->next) {
            Symbol *v = NULL;

            unsigned step = body_cursor_step(s, &v);

            if (!step || step != stride || count == 8) {
                count = 0;
                first = s;
                stride = step;
            }

            if (step)
                cursors[count++] = v;
        }

        if (count < 2 || !body_slot_room() || f->slots + 2 > 768)
            continue;

        for (i = 0; i < count; ++i) {
            unsigned j;

            for (j = 0; j < i && cursors[j] != cursors[i]; ++j) {
            }

            if (j < i || scalar_writes_expr(loop->expression, cursors[i]) ||
                body_cursor_written(loop->body->body, first, cursors[i]) ||
                loop_observed_outside(loop->next, NULL, cursors[i]) ||
                !(bases[i] = body_cursor_base(*head, loop, cursors[i])))
                break;
        }

        if (i != count)
            continue;

        if (body_reloads_cursor_limit(loop, cursors, count)) {
            continue;
        }

        trailing = count;

        for (s = *head; s != loop && count < 8; s = s->next) {
            Expr *assignment = plain_assignment(s), *base;
            Symbol *cursor;

            if (!assignment || !(cursor = assignment->left->symbol) || !body_private(cursor) ||
                !cursor->type.pointers || far_pointer(cursor->type))
                continue;

            for (i = 0; i < count && cursors[i] != cursor; ++i) {
            }

            if (i != count || loop_mentions(loop->expression, cursor) ||
                body_cursor_written(first, NULL, cursor) ||
                loop_observed_outside(loop->next, NULL, cursor) ||
                !(base = body_cursor_base(*head, loop, cursor)) ||
                body_branched_cursor(loop->body->body, first, cursor, base, NULL, 0) != (int)stride)
                continue;

            cursors[count] = cursor;
            bases[count++] = base;
        }

        snprintf(name, sizeof name, "__stride_%u_%u", f->id, ++serial);
        index = new_symbol(cg.parser, name, word, loop->location);
        index->owner = f->id;
        index->scope = 1;
        index->active = 1;
        index->internal = 1;
        index->offset = f->slots + 1;
        f->slots += 2;
        body_symbol(index);
        init = body_statement(ST_EXPR, loop->location);
        init->expression = new_expr(EX_ASSIGN, loop->location, word);
        init->expression->left = body_object(index, loop->location);
        init->expression->right = body_literal(word, 0, loop->location);
        init->next = loop;
        *link = init;
        link = &init->next;

        for (i = 0; i < count; ++i) {
            if (i >= trailing) {
                body_branched_cursor(loop->body->body, first, cursors[i], bases[i], index, 0);
                continue;
            }

            Expr *address =
                body_shared_cursor_address(cursors[i], bases[i], index, 0, loop->location);

            body_cursor_replace(&loop->expression, cursors[i], address);
            body_cursor_substitute(loop->body->body, first, cursors[i], address);
            free_expression(address);
        }

        while (first->next) {
            Statement *next = first->next;

            first->next = next->next;
            free_expression(next->expression);
            free(next);
        }

        free_expression(first->expression);
        first->expression = new_expr(EX_ASSIGN, first->location, word);
        first->expression->op = '+';
        first->expression->left = body_object(index, first->location);
        first->expression->right = body_literal(word, stride, first->location);
    }
}

/* Keep a pure definition on the path that needs it. If the left side of an
 * OR succeeds and its arm returns, the right side and later uses are dead. */
static void body_sink_guard_value(Statement *s)
{
    for (; s; s = s->next) {
        Statement *guard = s->next, *end;
        Expr *e = s->expression, *condition, *sequence;
        Symbol *v;

        if (s->kind != ST_EXPR || !e || e->kind != EX_ASSIGN || e->op ||
            e->left->kind != EX_OBJECT || !guard || guard->kind != ST_IF || guard->alternate)
            continue;

        v = e->left->symbol;
        condition = guard->expression;

        if (!body_private(v) || !v->scope || !condition || condition->kind != EX_BINARY ||
            condition->op != TOK_LOR || body_effect(e->right) || body_effect(condition->left) ||
            loop_mentions(condition->left, v) || !loop_mentions(condition->right, v) ||
            statement_references(guard->body, v))
            continue;

        end = body_single(guard->body);

        if (!end)
            continue;

        while (end->next) {
            end = end->next;
        }

        if (end->kind != ST_RETURN)
            continue;

        sequence = new_expr(EX_COMMA, condition->right->location, condition->right->type);
        sequence->left = e;
        sequence->right = condition->right;
        condition->right = sequence;
        s->kind = ST_EMPTY;
        s->expression = NULL;
    }
}

static int body_has_continue(Statement *s)
{
    for (; s; s = s->next) {
        if (s->kind == ST_CONTINUE || body_has_continue(s->body) || body_has_continue(s->alternate))
            return 1;
    }

    return 0;
}

static int body_counted_step(Expr *step)
{
    Expr *rhs;
    uint32_t n;

    if (!step || !step->left || step->left->kind != EX_OBJECT || step->type.base != TY_INT ||
        step->type.pointers || step->type.is_bool || width(step->type) != 2 ||
        volatile_expression(step))
        return 0;
    if (direct_increment(step))
        return step->op == TOK_INC;
    if (step->kind != EX_ASSIGN)
        return 0;
    if (step->op == '+')
        return integer_constant(step->right, &n) && n == 1;

    rhs = step->right;

    if (step->op || rhs->kind != EX_BINARY || rhs->op != '+' || reg_width(rhs->type) != 2)
        return 0;
    if (!body_equal(rhs->left, step->left) || !integer_constant(rhs->right, &n) || n != 1)
        return 0;

    free_expression(rhs);
    step->right = NULL;
    step->kind = EX_PRE;
    step->op = TOK_INC;
    return 1;
}

static int body_counted_test(Expr *test, Symbol *index)
{
    if (!test || test->kind != EX_BINARY || body_effect(test))
        return 0;

    if (test->op == '>' && test->right->kind == EX_OBJECT && test->right->symbol == index) {
        Expr *swap = test->left;

        test->left = test->right;
        test->right = swap;
        test->op = '<';
    }

    return test->left->kind == EX_OBJECT && test->left->symbol == index &&
           (test->op == '<' || test->op == TOK_NE);
}

static Statement **body_counted_tail(Statement *s)
{
    Statement **tail = &s->body;

    while (*tail && (*tail)->kind == ST_BLOCK && !(*tail)->next) {
        tail = &(*tail)->body;
    }

    while (*tail && (*tail)->next) {
        tail = &(*tail)->next;
    }

    return *tail && (*tail)->kind == ST_EXPR ? tail : NULL;
}

static int32_t body_index_constant(uint32_t bits, Type t)
{
    return t.is_unsigned ? (int32_t)(uint16_t)bits : (int16_t)bits;
}

static int body_index_interval(Expr *test, Symbol *index, int32_t *first, int32_t *limit)
{
    Expr *left, *right;
    uint32_t bits;
    int32_t bound;
    int op;
    Type t;

    if (!test || test->kind != EX_BINARY)
        return 0;

    op = test->op;
    left = test->left;
    right = test->right;

    if (op == TOK_LAND)
        return body_index_interval(left, index, first, limit) &&
               body_index_interval(right, index, first, limit);

    if (right->kind == EX_OBJECT && right->symbol == index) {
        Expr *swap = left;

        left = right;
        right = swap;

        if (op == '<' || op == TOK_LE)
            op = op == '<' ? '>' : TOK_GE;
        else if (op == '>' || op == TOK_GE)
            op = op == '>' ? '<' : TOK_LE;
    }

    t = common_type(left->type, right->type);

    if (left->kind != EX_OBJECT || left->symbol != index || !word_integer(t) ||
        t.is_unsigned != index->type.is_unsigned || !integer_constant(right, &bits))
        return 0;

    bound = body_index_constant(bits, t);

    if (op == '>' || op == TOK_GE || op == TOK_EQ) {
        int32_t lo = bound + (op == '>');

        if (lo > *first)
            *first = lo;
    }

    if (op == '<' || op == TOK_LE || op == TOK_EQ) {
        int32_t hi = bound + (op != '<');

        if (hi < *limit)
            *limit = hi;
    }

    return op == '>' || op == TOK_GE || op == '<' || op == TOK_LE || op == TOK_EQ;
}

/* A stable equality can select at most one iteration of a contiguous range */
static int body_counted_index_match(Statement *loop, Statement *guard, Symbol *index, int32_t first,
                                    int32_t end)
{
    Expr *test = guard->expression, *match, *counter, *distance, *range;
    Type word = type(TY_INT, 0);

    word.is_unsigned = 1;

    if (cg.parser->no_loop_unroll || !test || test->kind != EX_BINARY || test->op != TOK_EQ ||
        body_has_continue(guard->body) || body_asm_statements(cg.function->body))
        return 0;

    counter = test->left;
    match = test->right;

    if (counter->kind != EX_OBJECT || counter->symbol != index) {
        counter = test->right;
        match = test->left;
    }

    if (counter->kind != EX_OBJECT || counter->symbol != index || match->kind != EX_OBJECT ||
        match->symbol == index ||
        !same_type(unqualified_value(match->type), unqualified_value(counter->type)) ||
        !body_private(match->symbol) || scalar_writes(guard->body, match->symbol))
        return 0;

    distance = convert(body_clone(match), word);

    if (first) {
        Expr *subtract = new_expr(EX_BINARY, test->location, word);

        subtract->op = '-';
        subtract->left = distance;
        subtract->right = body_literal(word, (uint32_t)first, test->location);
        distance = subtract;
    }

    range = new_expr(EX_BINARY, test->location, type(TY_INT, 0));
    range->op = '<';
    range->left = distance;
    range->right = body_literal(word, (uint32_t)(end - first), test->location);
    scalar_replace(guard->body, index, match);
    free_expression(test);
    guard->expression = range;

    if (loop_observed_outside(cg.function->body, loop, index)) {
        Statement *exit = body_statement(ST_EXPR, loop->location);
        Expr *store = new_expr(EX_ASSIGN, loop->location, index->type);

        store->left = body_object(index, loop->location);
        store->right = body_literal(index->type, (uint32_t)end, loop->location);
        exit->expression = store;
        guard->next = exit;
    }

    return 1;
}

/* A constant guard on a private induction value can narrow the trip range.
 * Preserve the active iterations in order, including any volatile accesses. */
static void body_clip_counted_loop(Statement *s)
{
    Expr *start, *test = s->expression;
    Symbol *index = s->step->left->symbol;
    Statement *initial = body_single(s->initial), **arm = &s->body, *guard;
    uint32_t bits;
    int32_t first, limit, end;
    Type compare = index->type;

    if (cg.function->jump_label_count || !body_private(index) || !test || test->op != '<' ||
        !initial || initial->next || initial->kind != ST_EXPR || !(start = initial->expression) ||
        start->kind != EX_ASSIGN || start->op || start->left->kind != EX_OBJECT ||
        start->left->symbol != index || !integer_constant(start->right, &bits))
        return;

    first = body_index_constant(bits, index->type);
    limit = index->type.is_unsigned ? 65536 : 32768;

    if (!body_index_interval(test, index, &first, &limit) || first >= limit)
        return;

    end = limit;

    while (*arm && (*arm)->kind == ST_BLOCK && !(*arm)->next) {
        arm = &(*arm)->body;
    }

    guard = *arm;

    if (!guard || guard->next || guard->kind != ST_IF || guard->alternate ||
        scalar_writes(guard->body, index) || contains_break(guard->body))
        return;

    if (!body_index_interval(guard->expression, index, &first, &limit)) {
        if (body_counted_index_match(s, guard, index, body_index_constant(bits, index->type),
                                     end)) {
            *arm = NULL;
            free_statements(s->initial);
            s->initial = NULL;
            body_install_loop_actions(s, guard);
        }

        return;
    }

    if (first >= limit)
        first = limit = end;

    /* The header sees only the clipped interval and its one-past value */
    if (first >= 0)
        compare.is_unsigned = 1;

    free_expression(start->right);
    start->right = body_literal(index->type, (uint32_t)first, start->location);
    free_expression(test->right);
    test->right = body_literal(compare, (uint32_t)limit, test->location);
    *arm = guard->body;
    guard->body = NULL;
    free_statements(guard);

    if (limit != end && loop_observed_outside(cg.function->body, s, index)) {
        Statement *exit = body_statement(ST_EXPR, s->location);

        exit->expression = body_clone(start);
        free_expression(exit->expression->right);
        exit->expression->right = body_literal(index->type, (uint32_t)end, s->location);
        exit->next = s->next;
        s->next = exit;
    }
}

/* Use the same form for equivalent counting loops. Keep each update on the
 * same side of a continue, a volatile access, or any other side effect. */

static void body_counted_loops(Statement **head)
{
    for (; *head; head = &(*head)->next) {
        Statement *s = *head, *guard = s->next, *loop, *initial = s;
        Statement **tail;
        Expr *init, *test;
        uint32_t zero;

        while (initial && initial->kind == ST_BLOCK &&
               (initial == s || !initial->next)) {
            initial = initial->body;
        }

        /* From zero, an unsigned j < n enters exactly when n is nonzero */
        if (!cg.function->jump_label_count && initial &&
            initial->kind == ST_EXPR && (initial == s || !initial->next) &&
            (init = initial->expression) && init->kind == EX_ASSIGN && !init->op &&
            init->left->kind == EX_OBJECT && body_private(init->left->symbol) &&
            integer_constant(init->right, &zero) && !zero && guard && guard->kind == ST_IF &&
            !guard->alternate && (loop = body_single(guard->body)) &&
            loop->kind == ST_DO && !loop->next &&
            !body_has_continue(loop->body) &&
            body_counted_test(test = loop->expression, init->left->symbol) && test->op == '<' &&
            test->right->kind == EX_OBJECT && test->right->symbol != init->left->symbol &&
            common_type(test->left->type, test->right->type).is_unsigned &&
            reg_width(common_type(test->left->type, test->right->type)) == 2 &&
            body_equal(guard->expression, test->right) && (tail = body_counted_tail(loop)) &&
            body_counted_step((*tail)->expression) &&
            (*tail)->expression->left->symbol == init->left->symbol) {
            Statement *last = *tail;

            *tail = NULL;
            loop->step = last->expression;
            free(last);
            loop->kind = ST_FOR;
            loop->initial = s;
            s->next = NULL;
            loop->next = guard->next;
            guard->next = NULL;
            /* Detach the loop from the guard's optional braces before freeing them */
            {
                Statement **inner = &guard->body;

                while (*inner != loop) {
                    inner = &(*inner)->body;
                }

                *inner = NULL;
            }
            free_statements(guard);
            *head = s = loop;
        }

        body_counted_loops(&s->initial);
        body_counted_loops(&s->body);
        body_counted_loops(&s->alternate);

        if (s->kind == ST_FOR && body_counted_step(s->step) &&
            body_counted_test(s->expression, s->step->left->symbol))
            body_clip_counted_loop(s);

        if (s->kind == ST_WHILE && (tail = body_counted_tail(s)) && !body_has_continue(s->body) &&
            body_counted_step((*tail)->expression) &&
            body_counted_test(s->expression, (*tail)->expression->left->symbol)) {
            s->kind = ST_FOR;
            s->step = (*tail)->expression;
            (*tail)->expression = NULL;
            (*tail)->kind = ST_EMPTY;
        }
    }
}

enum { BODY_FAR_VALUE = 0, BODY_FAR_PTR = 1, BODY_FAR_TRUTH = 2, BODY_FAR_DISCARD = 3 };

static int body_asm_expr(Expr *e)
{
    unsigned i;

    if (!e)
        return 0;
    if (e->kind == EX_CALL && e->symbol && !strcmp(e->symbol->name, "$basic_asm"))
        return 1;
    if (body_asm_expr(e->left) || body_asm_expr(e->right) || body_asm_expr(e->third))
        return 1;

    for (i = 0; i < e->arg_count; ++i) {
        if (body_asm_expr(e->args[i]))
            return 1;
    }

    return 0;
}

static int body_asm_statements(Statement *s)
{
    for (; s; s = s->next) {
        if (body_asm_expr(s->expression) || body_asm_expr(s->step) ||
            body_asm_statements(s->initial) || body_asm_statements(s->body) ||
            body_asm_statements(s->alternate))
            return 1;
    }

    return 0;
}

static int body_near_far_source(Expr *e, const unsigned char *live, int allow_null)
{
    Type t;

    if (!e)
        return 0;
    if (e->kind == EX_INT)
        return allow_null && !e->value;

    t = value_type(e->type);

    if (e->kind == EX_OBJECT) {
        if (far_pointer(t))
            return live && live[body_symbol(e->symbol)] != 0;

        return t.pointers != 0;
    }
    if (e->kind == EX_ADDRESS)
        return !far_pointer(t);

    if (e->kind == EX_CAST) {
        if (!t.pointers)
            return 0;
        if (!far_pointer(t))
            return 1;

        return body_near_far_source(e->left, live, allow_null);
    }

    if (e->kind == EX_BINARY && (e->op == '+' || e->op == '-') && t.pointers) {
        if (value_type(e->left->type).pointers && !value_type(e->right->type).pointers)
            return body_near_far_source(e->left, live, 0);
        if (e->op == '+' && value_type(e->right->type).pointers &&
            !value_type(e->left->type).pointers)
            return body_near_far_source(e->right, live, 0);

        return 0;
    }

    if (e->kind == EX_CHOOSE)
        return body_near_far_source(e->right, live, allow_null) &&
               body_near_far_source(e->third, live, allow_null);
    if (e->kind == EX_ASSIGN && (!e->op || e->op == '+' || e->op == '-') &&
        e->left->kind == EX_OBJECT && live && live[body_symbol(e->left->symbol)]) {
        if (!e->op)
            return body_near_far_source(e->right, live, allow_null);

        return 1;
    }
    if ((e->kind == EX_PRE || e->kind == EX_POST) && e->left->kind == EX_OBJECT && live &&
        live[body_symbol(e->left->symbol)])
        return 1;

    return 0;
}

static void body_far_expr_check(Expr *e, unsigned char *live, int ctx, int lvalue_addr,
                                unsigned *uses, int *changed)
{
    unsigned i;

    if (!e)
        return;

    switch (e->kind) {
    case EX_INT:
    case EX_STRING:
    case EX_VA_START:
    case EX_RESULT_ADDR:
        return;
    case EX_OBJECT:
        i = body_symbol(e->symbol);

        if (live[i]) {
            if (lvalue_addr || ctx == BODY_FAR_VALUE) {
                live[i] = 0;
                *changed = 1;
            } else
                ++uses[i];
        }

        return;
    case EX_ADDRESS:
        body_far_expr_check(e->left, live,
                            (ctx == BODY_FAR_PTR || ctx == BODY_FAR_DISCARD) ? ctx : BODY_FAR_VALUE,
                            1, uses, changed);
        return;
    case EX_DEREF:
        if (!lvalue_addr && !e->type.array && !structure_object(e->type))
            body_far_expr_check(e->left, live, BODY_FAR_PTR, 0, uses, changed);
        else
            body_far_expr_check(e->left, live,
                                ctx == BODY_FAR_PTR && !lvalue_addr && !e->type.array
                                    ? BODY_FAR_PTR
                                    : BODY_FAR_VALUE,
                                0, uses, changed);

        return;
    case EX_MEMBER:
        if (e->op == TOK_ARROW) {
            int child_ctx = (!lvalue_addr && !e->type.array &&
                             (!structure_object(e->type) || ctx == BODY_FAR_PTR))
                                ? BODY_FAR_PTR
                                : BODY_FAR_VALUE;
            body_far_expr_check(e->left, live, child_ctx, 0, uses, changed);
        } else {
            int child_ctx = (!lvalue_addr && !e->type.array &&
                             (!structure_object(e->type) || ctx == BODY_FAR_PTR))
                                ? BODY_FAR_PTR
                                : BODY_FAR_VALUE;
            body_far_expr_check(e->left, live, child_ctx, lvalue_addr, uses, changed);
        }

        return;
    case EX_CAST: {
        Type to = value_type(e->type);

        if (!to.pointers && !to.array && to.base != TY_FLOAT &&
            (to.is_bool || reg_width(to) <= 2)) {
            Expr *in = e->left;

            while (in->kind == EX_CAST && !in->type.pointers && !in->type.array &&
                   in->type.base != TY_FLOAT && reg_width(in->type) == 4) {
                in = in->left;
            }

            body_far_expr_check(in, live, to.is_bool ? BODY_FAR_TRUTH : BODY_FAR_PTR, 0, uses,
                                changed);
            return;
        }

        if (to.pointers && !far_pointer(to)) {
            body_far_expr_check(e->left, live,
                                ctx == BODY_FAR_DISCARD ? BODY_FAR_DISCARD : BODY_FAR_PTR, 0, uses,
                                changed);
            return;
        }
        if (to.pointers && far_pointer(to) && value_type(e->left->type).pointers &&
            far_pointer(value_type(e->left->type))) {
            body_far_expr_check(e->left, live, ctx, 0, uses, changed);
            return;
        }

        body_far_expr_check(e->left, live, BODY_FAR_VALUE, 0, uses, changed);
        return;
    }
    case EX_UNARY:
        body_far_expr_check(e->left, live, e->op == '!' ? BODY_FAR_TRUTH : BODY_FAR_VALUE, 0, uses,
                            changed);
        return;
    case EX_BINARY:
        if ((e->op == '+' || e->op == '-') && value_type(e->type).pointers) {
            int ok = (ctx == BODY_FAR_PTR || ctx == BODY_FAR_DISCARD);

            if (value_type(e->left->type).pointers && !value_type(e->right->type).pointers) {
                body_far_expr_check(e->left, live, ok ? ctx : BODY_FAR_VALUE, 0, uses, changed);
                body_far_expr_check(e->right, live, BODY_FAR_VALUE, 0, uses, changed);
            } else if (e->op == '+' && value_type(e->right->type).pointers &&
                       !value_type(e->left->type).pointers) {
                body_far_expr_check(e->left, live, BODY_FAR_VALUE, 0, uses, changed);
                body_far_expr_check(e->right, live, ok ? ctx : BODY_FAR_VALUE, 0, uses, changed);
            } else {
                body_far_expr_check(e->left, live, BODY_FAR_VALUE, 0, uses, changed);
                body_far_expr_check(e->right, live, BODY_FAR_VALUE, 0, uses, changed);
            }

            return;
        }

        if (e->op == TOK_EQ || e->op == TOK_NE) {
            if (e->left->kind == EX_INT && !e->left->value) {
                body_far_expr_check(e->right, live, BODY_FAR_TRUTH, 0, uses, changed);
                return;
            }
            if (e->right->kind == EX_INT && !e->right->value) {
                body_far_expr_check(e->left, live, BODY_FAR_TRUTH, 0, uses, changed);
                return;
            }
            if (value_type(e->left->type).pointers && value_type(e->right->type).pointers &&
                body_near_far_source(e->left, live, 1) && body_near_far_source(e->right, live, 1)) {
                body_far_expr_check(e->left, live, BODY_FAR_PTR, 0, uses, changed);
                body_far_expr_check(e->right, live, BODY_FAR_PTR, 0, uses, changed);
                return;
            }
        }

        if (e->op == TOK_LAND || e->op == TOK_LOR) {
            body_far_expr_check(e->left, live, BODY_FAR_TRUTH, 0, uses, changed);
            body_far_expr_check(e->right, live, BODY_FAR_TRUTH, 0, uses, changed);
            return;
        }

        body_far_expr_check(e->left, live, BODY_FAR_VALUE, 0, uses, changed);
        body_far_expr_check(e->right, live, BODY_FAR_VALUE, 0, uses, changed);
        return;
    case EX_ASSIGN:
        if (e->left->kind == EX_OBJECT && live[body_symbol(e->left->symbol)]) {
            unsigned s = body_symbol(e->left->symbol);
            int valid_ctx = (ctx == BODY_FAR_DISCARD || ctx == BODY_FAR_PTR ||
                             (!e->op && ctx == BODY_FAR_TRUTH));

            if (!valid_ctx || (e->op && e->op != '+' && e->op != '-') ||
                (!e->op && !body_near_far_source(e->right, live, 1))) {
                live[s] = 0;
                *changed = 1;
                body_far_expr_check(e->right, live, BODY_FAR_VALUE, 0, uses, changed);
            } else if (!e->op) {
                body_far_expr_check(e->right, live, BODY_FAR_PTR, 0, uses, changed);
            } else {
                body_far_expr_check(e->right, live, BODY_FAR_VALUE, 0, uses, changed);
            }

            return;
        }

        if ((e->left->kind == EX_DEREF || e->left->kind == EX_MEMBER) && !e->left->type.array &&
            !structure_object(e->left->type))
            body_far_expr_check(e->left, live, BODY_FAR_PTR, 0, uses, changed);
        else
            body_far_expr_check(e->left, live, BODY_FAR_VALUE, 0, uses, changed);

        body_far_expr_check(e->right, live, BODY_FAR_VALUE, 0, uses, changed);
        return;
    case EX_PRE:
    case EX_POST:
        if (e->left->kind == EX_OBJECT && live[body_symbol(e->left->symbol)]) {
            unsigned s = body_symbol(e->left->symbol);

            if (ctx != BODY_FAR_DISCARD && ctx != BODY_FAR_PTR) {
                live[s] = 0;
                *changed = 1;
            }

            return;
        }

        if ((e->left->kind == EX_DEREF || e->left->kind == EX_MEMBER) && !e->left->type.array &&
            !structure_object(e->left->type))
            body_far_expr_check(e->left, live, BODY_FAR_PTR, 0, uses, changed);
        else
            body_far_expr_check(e->left, live, BODY_FAR_VALUE, 0, uses, changed);

        return;
    case EX_CHOOSE:
        body_far_expr_check(e->left, live, BODY_FAR_TRUTH, 0, uses, changed);
        body_far_expr_check(e->right, live, ctx, 0, uses, changed);
        body_far_expr_check(e->third, live, ctx, 0, uses, changed);
        return;
    case EX_COMMA:
        body_far_expr_check(e->left, live, BODY_FAR_DISCARD, 0, uses, changed);
        body_far_expr_check(e->right, live, ctx, 0, uses, changed);
        return;
    default:
        body_far_expr_check(e->left, live, BODY_FAR_VALUE, 0, uses, changed);
        body_far_expr_check(e->right, live, BODY_FAR_VALUE, 0, uses, changed);
        body_far_expr_check(e->third, live, BODY_FAR_VALUE, 0, uses, changed);

        for (i = 0; i < e->arg_count; ++i) {
            body_far_expr_check(e->args[i], live, BODY_FAR_VALUE, 0, uses, changed);
        }

        return;
    }
}

static void body_far_stmt_check(Statement *s, unsigned char *live, unsigned *uses, int *changed)
{
    for (; s; s = s->next) {
        int cond =
            (s->kind == ST_IF || s->kind == ST_WHILE || s->kind == ST_DO || s->kind == ST_FOR);
        body_far_expr_check(s->expression, live,
                            s->kind == ST_EXPR ? BODY_FAR_DISCARD
                            : cond             ? BODY_FAR_TRUTH
                                               : BODY_FAR_VALUE,
                            0, uses, changed);
        body_far_expr_check(s->step, live, BODY_FAR_DISCARD, 0, uses, changed);
        body_far_stmt_check(s->initial, live, uses, changed);
        body_far_stmt_check(s->body, live, uses, changed);
        body_far_stmt_check(s->alternate, live, uses, changed);
    }
}

static Type body_near_pointer_type(Type t)
{
    t = value_type(t);
    t.far_pointers &= ~pointer_bit(t.pointers);
    return t;
}

static void body_unwrap_near_expr(Expr **at, Type target)
{
    Expr *e = *at;

    if (!e)
        return;
    if (e->kind == EX_INT && !e->value) {
        e->type = target;
        return;
    }

    if (e->kind == EX_CAST) {
        if (!far_pointer(value_type(e->type)))
            return;

        if (e->left->kind == EX_INT && !e->left->value) {
            Expr *z = e->left;

            e->left = NULL;
            free_expression(e);
            z->type = target;
            *at = z;
            return;
        }

        if (!far_pointer(value_type(e->left->type)) && value_type(e->left->type).pointers) {
            if (!e->left->type.array &&
                same_type(unqualified_value(e->left->type), unqualified_value(target)) &&
                !(e->left->kind == EX_OBJECT && e->left->symbol->dpage &&
                  !e->left->symbol->owner)) {
                Expr *inner = e->left;

                e->left = NULL;
                free_expression(e);
                *at = inner;
            } else
                e->type = target;

            return;
        }

        if (far_pointer(value_type(e->left->type))) {
            body_unwrap_near_expr(&e->left, target);

            if (!far_pointer(value_type(e->left->type))) {
                Expr *inner = e->left;

                e->left = NULL;
                free_expression(e);
                *at = inner;
            }

            return;
        }
    }

    if (e->kind == EX_BINARY && (e->op == '+' || e->op == '-')) {
        if (value_type(e->left->type).pointers && !value_type(e->right->type).pointers) {
            Type pt = body_near_pointer_type(e->left->type);

            body_unwrap_near_expr(&e->left, pt);
            e->type = pt;
        } else if (e->op == '+' && value_type(e->right->type).pointers &&
                   !value_type(e->left->type).pointers) {
            Type pt = body_near_pointer_type(e->right->type);

            body_unwrap_near_expr(&e->right, pt);
            e->type = pt;
        }

        return;
    }

    if (e->kind == EX_CHOOSE) {
        body_unwrap_near_expr(&e->right, target);
        body_unwrap_near_expr(&e->third, target);
        e->type = target;
    }
}

static void body_narrow_far_expr(Expr **at, const unsigned char *live, int lvalue_addr)
{
    Expr *e = *at;
    int was_left_far, was_left_banked, deref_addr;

    unsigned i;

    if (!e)
        return;
    if (e->kind == EX_OBJECT) {
        if (live[body_symbol(e->symbol)])
            e->type = e->symbol->type;

        return;
    }

    was_left_far = e->left ? far_pointer(value_type(e->left->type)) : 0;
    was_left_banked = e->left ? e->left->type.banked : 0;
    deref_addr = e->kind == EX_ADDRESS;
    body_narrow_far_expr(&e->left, live, deref_addr);
    body_narrow_far_expr(&e->right, live, 0);
    body_narrow_far_expr(&e->third, live, 0);

    for (i = 0; i < e->arg_count; ++i) {
        body_narrow_far_expr(&e->args[i], live, 0);
    }

    if (e->kind == EX_DEREF) {
        if (was_left_far && !far_pointer(value_type(e->left->type)))
            e->type.banked = 0;

        if (!lvalue_addr && !e->type.array && !structure_object(e->type) &&
            far_pointer(value_type(e->left->type)) && body_near_far_source(e->left, NULL, 0)) {
            body_unwrap_near_expr(&e->left, body_near_pointer_type(e->left->type));
            e->type.banked = 0;
        }
    } else if (e->kind == EX_MEMBER) {
        if (e->op == TOK_ARROW) {
            if (was_left_far && !far_pointer(value_type(e->left->type)))
                e->type.banked = 0;

            if (!lvalue_addr && !e->type.array && !structure_object(e->type) &&
                far_pointer(value_type(e->left->type)) && body_near_far_source(e->left, NULL, 0)) {
                body_unwrap_near_expr(&e->left, body_near_pointer_type(e->left->type));
                e->type.banked = 0;
            }
        } else if (was_left_banked && !e->left->type.banked)
            e->type.banked = 0;
    } else if (e->kind == EX_BINARY) {
        if ((e->op == '+' || e->op == '-') && far_pointer(e->type)) {
            if (value_type(e->left->type).pointers && !far_pointer(value_type(e->left->type)) &&
                !value_type(e->right->type).pointers)
                e->type = value_type(e->left->type);
            else if (e->op == '+' && value_type(e->right->type).pointers &&
                     !far_pointer(value_type(e->right->type)) &&
                     !value_type(e->left->type).pointers)
                e->type = value_type(e->right->type);
        } else if (e->op == TOK_EQ || e->op == TOK_NE) {
            if (e->left->kind == EX_INT && !e->left->value && far_pointer(e->left->type) &&
                value_type(e->right->type).pointers && !far_pointer(value_type(e->right->type)))
                e->left->type = value_type(e->right->type);
            if (e->right->kind == EX_INT && !e->right->value && far_pointer(e->right->type) &&
                value_type(e->left->type).pointers && !far_pointer(value_type(e->left->type)))
                e->right->type = value_type(e->left->type);
            if (value_type(e->left->type).pointers && !far_pointer(value_type(e->left->type)) &&
                far_pointer(value_type(e->right->type)) && body_near_far_source(e->right, NULL, 1))
                body_unwrap_near_expr(&e->right, body_near_pointer_type(e->left->type));
            if (value_type(e->right->type).pointers && !far_pointer(value_type(e->right->type)) &&
                far_pointer(value_type(e->left->type)) && body_near_far_source(e->left, NULL, 1))
                body_unwrap_near_expr(&e->left, body_near_pointer_type(e->right->type));
        }
    } else if (e->kind == EX_ADDRESS) {
        if (far_pointer(value_type(e->type)) && was_left_banked && !e->left->type.banked)
            e->type.far_pointers &= ~pointer_bit(e->type.pointers);
    } else if (e->kind == EX_CAST) {
        if (far_pointer(value_type(e->type)) && was_left_far &&
            value_type(e->left->type).pointers && !far_pointer(value_type(e->left->type)))
            e->type.far_pointers &= ~pointer_bit(e->type.pointers);
    } else if (e->kind == EX_CHOOSE) {
        if (far_pointer(value_type(e->type)) && value_type(e->right->type).pointers &&
            !far_pointer(value_type(e->right->type)) && value_type(e->third->type).pointers &&
            !far_pointer(value_type(e->third->type)))
            e->type.far_pointers &= ~pointer_bit(e->type.pointers);
    } else if ((e->kind == EX_ASSIGN || e->kind == EX_PRE || e->kind == EX_POST) &&
               e->left->kind == EX_OBJECT && live[body_symbol(e->left->symbol)]) {
        e->type = e->left->symbol->type;

        if (e->kind == EX_ASSIGN && !e->op)
            body_unwrap_near_expr(&e->right, e->left->symbol->type);
    }
}

static void body_narrow_far_statements(Statement *s, const unsigned char *live)
{
    for (; s; s = s->next) {
        body_narrow_far_expr(&s->expression, live, 0);
        body_narrow_far_expr(&s->step, live, 0);
        body_narrow_far_statements(s->initial, live);
        body_narrow_far_statements(s->body, live);
        body_narrow_far_statements(s->alternate, live);
    }
}

static void body_narrow_far_locals(Function *f)
{
    unsigned char live[BODY_SLOTS] = {0};

    unsigned uses[BODY_SLOTS] = {0};
    unsigned i;
    int changed, any = 0;

    if (body_asm_statements(f->body))
        return;

    for (i = 0; i < body_slots.count; ++i) {
        Symbol *v = body_slots.symbols[i];

        if (v->owner == f->id && v->offset && !scalar_leaf_parameter(f, v) && !v->storage &&
            !v->type.array && !v->type.element && !object_volatile(v->type) &&
            far_pointer(value_type(v->type)) && loop_private(v)) {
            live[i] = 1;
            any = 1;
        }
    }

    if (any) {
        do {
            changed = 0;
            memset(uses, 0, sizeof uses);
            body_far_stmt_check(f->body, live, uses, &changed);
        } while (changed);

        for (i = 0; i < body_slots.count; ++i) {
            if (live[i]) {
                Symbol *v = body_slots.symbols[i];

                v->type.far_pointers &= ~pointer_bit(v->type.pointers);
                v->near_nowrap = 1;
            }
        }
    }

    body_narrow_far_statements(f->body, live);
}

static int body_table_constant(Expr *e)
{
    unsigned offset;

    while (e->kind == EX_CAST && e->type.pointers && e->left->type.pointers &&
           far_pointer(e->type) == far_pointer(e->left->type)) {
        e = e->left;
    }

    return !body_effect(e) && (constant_address(e) ||
                               (value_type(e->type).pointers && !far_pointer(value_type(e->type)) &&
                                near_object_address(e, &offset)));
}

static void body_remove_local(Function *f, Symbol *v)
{
    unsigned bytes = ((width(v->type) + 1) & ~1u) + (structure_object(v->type) ? 2 : 0);

    for (unsigned i = 0; i < cg.parser->symbol_count; ++i) {
        Symbol *other = &cg.parser->symbols[i];

        if (other->owner == f->id && other->offset > v->offset)
            other->offset -= bytes;
    }

    v->offset = 0;
    f->slots -= bytes;
}

static int vr_index(Expr *e);

static int body_unused_array_path(Expr *e, Symbol *array)
{
    if (e->kind == EX_OBJECT)
        return e->symbol == array;
    if (e->kind == EX_DEREF)
        return !far_pointer(value_type(e->left->type)) && body_unused_array_path(e->left, array);

    return e->kind == EX_BINARY && e->op == '+' && value_type(e->left->type).pointers &&
           vr_index(e->right) && body_unused_array_path(e->left, array);
}

static int body_unused_fixed_stores(Statement *s, Symbol *home, int remove)
{
    for (; s; s = s->next) {
        Expr *store = s->expression;

        unsigned offset;

        if (s->kind == ST_EXPR && store && store->kind == EX_ASSIGN && !store->op &&
            !volatile_expression(store) && body_table_constant(store->right) &&
            !expression_references(store->right, home) &&
            (fixed_memory_object(store->left, &offset) == home ||
             (home->type.array && body_unused_array_path(store->left, home)))) {
            if (remove) {
                free_expression(store);
                s->expression = NULL;
                s->kind = ST_EMPTY;
            }
        } else if (expression_references(store, home))
            return 0;

        if (expression_references(s->step, home) ||
            !body_unused_fixed_stores(s->initial, home, remove) ||
            !body_unused_fixed_stores(s->body, home, remove) ||
            !body_unused_fixed_stores(s->alternate, home, remove))
            return 0;
    }

    return 1;
}

static void body_drop_unused_homes(Function *f)
{
    if (cg.parser->no_body_optimizations || cg.parser->no_strength_reduction ||
        f->jump_label_count || body_asm_statements(f->body))
        return;

    for (unsigned i = 0; i < cg.parser->symbol_count; ++i) {
        Symbol *v = &cg.parser->symbols[i];

        if (v->owner != f->id || !v->offset)
            continue;

        if (v->type.array || structure_object(v->type)) {
            if (v->type.array
                    ? object_volatile(array_element(v->type))
                    : !v->scope || volatile_type(v->type) || find_symbol(cg.parser, "$basic_asm"))
                continue;

            if (!body_unused_fixed_stores(f->body, v, 0))
                continue;

            body_unused_fixed_stores(f->body, v, 1);
        } else {
            if ((v->type.pointers ? !far_pointer(v->type)
                                  : v->type.base != TY_LONG && v->type.base != TY_LONGLONG) ||
                object_volatile(v->type) || scalar_leaf_parameter(f, v) || !loop_private(v) ||
                body_statement_reads(f->body, v))
                continue;

            body_drop_stores(f->body, v);

            if (statement_references(f->body, v))
                continue;
        }

        body_remove_local(f, v);
    }
}

/* Flat case labels can be removed before inlining. A nested case can be
 * entered from outside its statement, and a nested break can skip the suffix. */
static void body_fold_constant_switch(Statement *s)
{
    Expr *control = s->expression;
    Statement *head = s->body, *entry, *item, *next, *kept = NULL, **tail = &kept;
    int active = 0;

    if (control->kind != EX_INT)
        return;

    entry = switch_constant_case(s);

    if (head->kind == ST_BLOCK && !head->next)
        head = head->body;

    for (item = head; item; item = item->next) {
        Statement *arm = item, single;

        while (arm->kind == ST_CASE) {
            if (arm == entry)
                active = 1;

            arm = arm->body;

            if (arm->next)
                return;
        }

        single = *arm;
        single.next = NULL;

        if (statement_has_case(&single) ||
            (active && arm->kind != ST_BREAK && contains_break(&single)))
            return;
        if (active && (arm->kind == ST_BREAK || arm->kind == ST_RETURN || arm->kind == ST_CONTINUE))
            active = 0;
    }

    if (head != s->body) {
        s->body->body = NULL;
        free_statements(s->body);
    }

    active = 0;

    for (item = head; item; item = next) {
        next = item->next;
        item->next = NULL;

        while (item->kind == ST_CASE) {
            Statement *arm = item->body;

            if (item == entry) {
                active = 1;
                entry = NULL;
            }

            free(item);
            item = arm;
        }

        if (active && item->kind == ST_BREAK)
            active = 0;

        if (active) {
            *tail = item;
            tail = &item->next;

            if (item->kind == ST_RETURN || item->kind == ST_CONTINUE)
                active = 0;
        } else
            free_statements(item);
    }

    free_expression(control);
    s->kind = ST_BLOCK;
    s->expression = NULL;
    s->cases = NULL;
    s->body = kept;
}

static void body_fold_constant_switches(Statement *s)
{
    for (; s; s = s->next) {
        if (s->kind == ST_SWITCH)
            body_fold_constant_switch(s);

        body_fold_constant_switches(s->initial);
        body_fold_constant_switches(s->body);
        body_fold_constant_switches(s->alternate);
    }
}

static unsigned body_count_expr_symbol(Expr *e, Symbol *v)
{
    unsigned n = 0, i;

    if (!e)
        return 0;
    if (e->kind == EX_OBJECT && e->symbol == v)
        ++n;

    n += body_count_expr_symbol(e->left, v);
    n += body_count_expr_symbol(e->right, v);
    n += body_count_expr_symbol(e->third, v);

    for (i = 0; i < e->arg_count; ++i) {
        n += body_count_expr_symbol(e->args[i], v);
    }

    return n;
}

static unsigned body_count_stmt_symbol(Statement *s, Symbol *v)
{
    unsigned n = 0;

    for (; s; s = s->next) {
        n += body_count_expr_symbol(s->expression, v);
        n += body_count_expr_symbol(s->step, v);
        n += body_count_stmt_symbol(s->initial, v);
        n += body_count_stmt_symbol(s->body, v);
        n += body_count_stmt_symbol(s->alternate, v);
    }

    return n;
}

static int body_reads_only_privates_and_rodata(Expr *e)
{
    unsigned i;

    if (!e)
        return 1;
    if (e->kind == EX_INT || e->kind == EX_STRING)
        return 1;
    if (e->kind == EX_OBJECT)
        return e->symbol && (body_private(e->symbol) || (object_constant(e->symbol->type) &&
                                                         !object_volatile(e->symbol->type)));
    if (e->kind == EX_CALL || e->kind == EX_ASSIGN || e->kind == EX_PRE || e->kind == EX_POST)
        return 0;
    if (e->kind == EX_BINARY && (e->op == '/' || e->op == '%')) {
        uint32_t d = 0;

        if (!integer_constant(e->right, &d) || !d)
            return 0;
    }

    if (e->kind == EX_DEREF || (e->kind == EX_MEMBER && e->op == TOK_ARROW)) {
        Expr *cur = e->left;

        while (cur && (cur->kind == EX_CAST || cur->kind == EX_ADDRESS ||
                       (cur->kind == EX_BINARY && (cur->op == '+' || cur->op == '-')))) {
            if (cur->kind == EX_BINARY) {
                Expr *off = value_type(cur->right->type).pointers ? cur->left : cur->right;

                if (!body_reads_only_privates_and_rodata(off))
                    return 0;

                cur = off == cur->left ? cur->right : cur->left;
            } else
                cur = cur->left;
        }

        if (!cur || cur->kind != EX_OBJECT || !object_constant(cur->symbol->type) ||
            object_volatile(cur->symbol->type))
            return 0;

        return 1;
    }

    if (e->kind == EX_MEMBER) {
        if (e->op == '.')
            return body_reads_only_privates_and_rodata(e->left);

        return 0;
    }
    if (e->kind == EX_ADDRESS)
        return e->left && e->left->kind == EX_OBJECT && object_constant(e->left->symbol->type);
    if (!body_reads_only_privates_and_rodata(e->left) ||
        !body_reads_only_privates_and_rodata(e->right) ||
        !body_reads_only_privates_and_rodata(e->third))
        return 0;

    for (i = 0; i < e->arg_count; ++i) {
        if (!body_reads_only_privates_and_rodata(e->args[i]))
            return 0;
    }

    return 1;
}

static int body_writes_expr_locals(Expr *e, Expr *read_tree)
{
    unsigned i;

    if (!e)
        return 0;
    if ((e->kind == EX_ASSIGN || e->kind == EX_PRE || e->kind == EX_POST) && e->left &&
        e->left->kind == EX_OBJECT && body_count_expr_symbol(read_tree, e->left->symbol))
        return 1;
    if (body_writes_expr_locals(e->left, read_tree) ||
        body_writes_expr_locals(e->right, read_tree) ||
        body_writes_expr_locals(e->third, read_tree))
        return 1;

    for (i = 0; i < e->arg_count; ++i) {
        if (body_writes_expr_locals(e->args[i], read_tree))
            return 1;
    }

    return 0;
}

static int body_substitute_single(Expr **at, Symbol *v, Expr *rhs, Type vtype)
{
    Expr *e = *at;

    unsigned i;

    if (!e)
        return 0;

    if (e->kind == EX_OBJECT && e->symbol == v) {
        Expr *rep = body_clone(rhs);

        if (!same_type(rep->type, vtype))
            rep = convert(rep, vtype);

        free_expression(e);
        *at = rep;
        return 1;
    }

    if ((e->kind == EX_BINARY && (e->op == TOK_LAND || e->op == TOK_LOR)) || e->kind == EX_CHOOSE)
        return body_substitute_single(&e->left, v, rhs, vtype);
    if (body_substitute_single(&e->left, v, rhs, vtype) ||
        body_substitute_single(&e->right, v, rhs, vtype) ||
        body_substitute_single(&e->third, v, rhs, vtype))
        return 1;

    for (i = 0; i < e->arg_count; ++i) {
        if (body_substitute_single(&e->args[i], v, rhs, vtype))
            return 1;
    }

    return 0;
}

static void body_flatten_tree(Statement *s)
{
    for (; s; s = s->next) {
        if (s->kind == ST_BLOCK)
            s->body = body_flatten(s->body);

        body_flatten_tree(s->initial);
        body_flatten_tree(s->body);
        body_flatten_tree(s->alternate);
    }
}

static void body_forward_single_locals(Function *f, Statement *s, unsigned loops)
{
    for (; s; s = s->next) {
        if (s->kind == ST_BLOCK)
            body_forward_single_locals(f, s->body, loops);
        else {
            unsigned nested =
                loops + (s->kind == ST_FOR || s->kind == ST_WHILE || s->kind == ST_DO);
            body_forward_single_locals(f, s->initial, loops);
            body_forward_single_locals(f, s->body, nested);
            body_forward_single_locals(f, s->alternate, loops);
        }

        if (!loops || s->kind != ST_EXPR || !s->expression || s->expression->kind != EX_ASSIGN ||
            s->expression->op || !s->expression->left || s->expression->left->kind != EX_OBJECT)
            continue;

        Symbol *v = s->expression->left->symbol;
        Expr *rhs = s->expression->right;

        if (!v || v->owner != f->id || !v->scope || !body_private(v) || object_volatile(v->type) ||
            v->type.pointers || v->type.array || v->type.is_bool || !known_integer(v->type) ||
            body_effect(rhs) || volatile_expression(rhs) ||
            !body_reads_only_privates_and_rodata(rhs) || scalar_writes(f->body, v) != 1 ||
            body_count_stmt_symbol(f->body, v) != 2)
            continue;

        Statement *p = s->next;

        while (p) {
            unsigned hits = (p->kind == ST_EXPR || p->kind == ST_RETURN)
                                ? body_count_expr_symbol(p->expression, v)
                                : (p->kind == ST_EMPTY ? 0u : 2u);

            if (!hits) {
                if (p->kind == ST_EMPTY) {
                    p = p->next;
                    continue;
                }
                if (p->kind != ST_EXPR || volatile_expression(p->expression) ||
                    body_writes_expr_locals(p->expression, rhs))
                    break;

                p = p->next;
                continue;
            }

            if (hits == 1 && (p->kind == ST_EXPR || p->kind == ST_RETURN) &&
                !volatile_expression(p->expression) &&
                !body_writes_expr_locals(p->expression, rhs) &&
                body_substitute_single(&p->expression, v, rhs, v->type)) {
                free_expression(s->expression);
                s->expression = NULL;
                s->kind = ST_EMPTY;
            }

            break;
        }
    }
}

static int body_widen_byte_expr_ok(Expr *e, Symbol *v, int is_call_arg)
{
    unsigned i;

    if (!e)
        return 1;
    if (is_call_arg && e->kind == EX_OBJECT && e->symbol == v)
        return 0;

    if ((e->kind == EX_ASSIGN || e->kind == EX_PRE || e->kind == EX_POST) && e->left &&
        e->left->kind == EX_OBJECT && e->left->symbol == v) {
        if (e->kind == EX_ASSIGN && !e->op) {
            Expr *rhs = e->right;

            if (!rhs || !rhs->known.valid || rhs->known.min < 0 || rhs->known.max > 255)
                return 0;

            while (rhs->kind == EX_CAST && !rhs->type.pointers && rhs->type.base == TY_CHAR &&
                   rhs->type.is_unsigned) {
                rhs = rhs->left;

                if (!rhs || !rhs->known.valid || rhs->known.min < 0 || rhs->known.max > 255)
                    return 0;
            }
        } else if (e->kind == EX_PRE || e->kind == EX_POST) {
            if (!e->left->known.valid || e->left->known.min < 0 ||
                (e->op == TOK_INC ? e->left->known.max >= 255
                                  : (e->left->known.min <= 0 || e->left->known.max > 255)))
                return 0;
        } else {
            if (!e->known.valid || e->known.min < 0 || e->known.max > 255 ||
                !e->left->known.valid || !e->right->known.valid)
                return 0;

            if (e->op == '+') {
                if (e->left->known.max + e->right->known.max > 255 ||
                    e->left->known.min + e->right->known.min < 0)
                    return 0;
            } else if (e->op == '-') {
                if (e->left->known.min - e->right->known.max < 0 ||
                    e->left->known.max - e->right->known.min > 255)
                    return 0;
            } else if (e->op == TOK_SHR) {
                if (e->left->known.min < 0 || e->left->known.max > 255 || e->right->known.min < 0 ||
                    e->right->known.max >= 16)
                    return 0;
            } else if (e->op == '&') {
                if (e->left->known.min < 0 || e->left->known.max > 255)
                    return 0;
            } else if (e->op == '|' || e->op == '^') {
                if (e->left->known.min < 0 || e->left->known.max > 255 || e->right->known.min < 0 ||
                    e->right->known.max > 255)
                    return 0;
            } else if (e->op == TOK_SHL) {
                if (e->left->known.min < 0 || e->left->known.max > 255 || e->right->known.min < 0 ||
                    e->right->known.max >= 8 || (e->left->known.max << e->right->known.max) > 255)
                    return 0;
            } else
                return 0;
        }
    }

    if (!body_widen_byte_expr_ok(e->left, v, 0) || !body_widen_byte_expr_ok(e->right, v, 0) ||
        !body_widen_byte_expr_ok(e->third, v, 0))
        return 0;

    for (i = 0; i < e->arg_count; ++i) {
        if (!body_widen_byte_expr_ok(e->args[i], v, e->kind == EX_CALL))
            return 0;
    }

    return 1;
}

static int body_widen_byte_stmt_ok(Statement *s, Symbol *v)
{
    for (; s; s = s->next) {
        if (!body_widen_byte_expr_ok(s->expression, v, 0) ||
            !body_widen_byte_expr_ok(s->step, v, 0) || !body_widen_byte_stmt_ok(s->initial, v) ||
            !body_widen_byte_stmt_ok(s->body, v) || !body_widen_byte_stmt_ok(s->alternate, v))
            return 0;
    }

    return 1;
}

static void body_widen_byte_expr_apply(Expr *e, Symbol *v)
{
    unsigned i;

    if (!e)
        return;

    body_widen_byte_expr_apply(e->left, v);
    body_widen_byte_expr_apply(e->right, v);
    body_widen_byte_expr_apply(e->third, v);

    for (i = 0; i < e->arg_count; ++i) {
        body_widen_byte_expr_apply(e->args[i], v);
    }

    if (e->kind == EX_OBJECT && e->symbol == v)
        e->type = v->type;
    else if ((e->kind == EX_ASSIGN || e->kind == EX_PRE || e->kind == EX_POST) && e->left &&
             e->left->kind == EX_OBJECT && e->left->symbol == v) {
        e->type = v->type;

        if (e->kind == EX_ASSIGN && !e->op && e->right && e->right->kind == EX_CAST &&
            !e->right->type.pointers && e->right->type.base == TY_CHAR &&
            e->right->type.is_unsigned)
            e->right->type = v->type;
    }
}

static void body_widen_byte_stmt_apply(Statement *s, Symbol *v)
{
    for (; s; s = s->next) {
        body_widen_byte_expr_apply(s->expression, v);
        body_widen_byte_expr_apply(s->step, v);
        body_widen_byte_stmt_apply(s->initial, v);
        body_widen_byte_stmt_apply(s->body, v);
        body_widen_byte_stmt_apply(s->alternate, v);
    }
}

static int body_widen_byte_useful_expr(Expr *e, Symbol *v, int in_address)
{
    unsigned i;

    if (!e)
        return 0;
    if (in_address && e->kind == EX_OBJECT && e->symbol == v)
        return 1;
    if (e->kind == EX_DEREF)
        return body_widen_byte_useful_expr(e->left, v, 1);
    if (e->kind == EX_MEMBER) {
        if (e->op == TOK_ARROW)
            return body_widen_byte_useful_expr(e->left, v, 1);

        return body_widen_byte_useful_expr(e->left, v, in_address);
    }
    if (body_widen_byte_useful_expr(e->left, v, in_address) ||
        body_widen_byte_useful_expr(e->right, v, in_address) ||
        body_widen_byte_useful_expr(e->third, v, in_address))
        return 1;

    for (i = 0; i < e->arg_count; ++i) {
        if (body_widen_byte_useful_expr(e->args[i], v, 0))
            return 1;
    }

    return 0;
}

static int body_widen_byte_useful_stmt(Statement *s, Symbol *v)
{
    for (; s; s = s->next) {
        if ((s->kind == ST_IF || s->kind == ST_FOR || s->kind == ST_WHILE || s->kind == ST_DO) &&
            s->expression && s->expression->kind == EX_OBJECT && s->expression->symbol == v)
            return 1;
        if ((s->kind == ST_FOR || s->kind == ST_WHILE || s->kind == ST_DO) &&
            (loop_mentions(s->expression, v) || loop_mentions(s->step, v)))
            return 1;
        if (body_widen_byte_useful_expr(s->expression, v, 0) ||
            body_widen_byte_useful_expr(s->step, v, 0) ||
            body_widen_byte_useful_stmt(s->initial, v) || body_widen_byte_useful_stmt(s->body, v) ||
            body_widen_byte_useful_stmt(s->alternate, v))
            return 1;
    }

    return 0;
}

static void body_widen_unsigned_bytes(Function *f)
{
    unsigned i;
    int changed = 0;
    int prepared = 0;

    for (i = 0; i < cg.parser->symbol_count; ++i) {
        Symbol *v = &cg.parser->symbols[i];

        if (v->owner != f->id || !v->scope || !body_private(v) || object_volatile(v->type) ||
            v->type.pointers || v->type.array || v->type.base != TY_CHAR || !v->type.is_unsigned ||
            v->type.is_bool) {
            continue;
        }

        if (!prepared) {
            known_prepare(f);
            prepared = 1;
        }

        if (body_widen_byte_stmt_ok(f->body, v) && body_widen_byte_useful_stmt(f->body, v)) {
            v->type.base = TY_INT;
            v->type.is_unsigned = 0; /* unsigned char promotes to signed int */
            v->type.is_plain_char = 0;
            body_widen_byte_stmt_apply(f->body, v);
            changed = 1;
        }
    }

    if (changed) {
        scalar_refold(f->body);
    }
}

/* A postupdate in a final call passes the old value. No later statement
 * can observe its private write on this path. */

/* Compare constant returns after conversion to the target result type.
 * A pure integral condition cannot distinguish two identical returns. */
static void body_simplify_branches(Statement *s, Type result)
{
    for (; s; s = s->next) {
        body_simplify_branches(s->initial, result);
        body_simplify_branches(s->body, result);
        body_simplify_branches(s->alternate, result);
        Statement *yes = body_single(s->body), *no = body_single(s->alternate);
        uint32_t a, b;

        if (s->kind != ST_IF || !yes || !no || !literal_integer_tree(s->expression) ||
            body_effect(s->expression))
            continue;

        /* A goto whose target opens the opposite arm reaches the same
         * statement on both outcomes. Keep that label for external entries. */
        if (yes->kind == ST_LABEL && no->kind == ST_GOTO && !no->next &&
            no->jump_label == yes->jump_label) {
            free_statements(s->alternate);
            s->alternate = NULL;
        } else if (no->kind == ST_LABEL && yes->kind == ST_GOTO && !yes->next &&
                   yes->jump_label == no->jump_label) {
            free_statements(s->body);
            s->body = s->alternate;
            s->alternate = NULL;
        } else if (!known_integer(result) || width(result) > 4 || yes->next || no->next ||
                   yes->kind != ST_RETURN || no->kind != ST_RETURN || !yes->expression ||
                   !no->expression || !integer_constant(yes->expression, &a) ||
                   !integer_constant(no->expression, &b) ||
                   initializer_cast(a, result) != initializer_cast(b, result))
            continue;

        free_expression(s->expression);
        s->expression = NULL;
        free_statements(s->alternate);
        s->alternate = NULL;
        s->kind = ST_BLOCK;
    }
}

/* A direct call to the C termination routine ends the reachable statement
 * list. Keep declarations with a local definition or incompatible type. */
static int body_library_exit(Symbol *callee)
{
    return callee && !callee->defined && !callee->internal && !callee->variadic &&
           !callee->interrupt && callee->param_count == 1 && !strcmp(callee->name, "exit") &&
           same_type(callee->type, type(TY_VOID, 0)) &&
           same_type(callee->params[0], type(TY_INT, 0));
}

static int body_termination_call(const Expr *e)
{
    if (!e || e->kind != EX_CALL || e->left || !e->symbol)
        return 0;

    Symbol *callee = e->symbol;

    if (e->arg_count == 1)
        return body_library_exit(callee);

    return !e->arg_count && !callee->defined && !callee->internal && !callee->variadic &&
           !callee->interrupt && !callee->param_count && !strcmp(callee->name, "abort") &&
           same_type(callee->type, type(TY_VOID, 0));
}

static int body_trim_after_exit(Statement *s)
{
    for (; s; s = s->next) {
        int child_stops = body_trim_after_exit(s->body);
        int alternate_stops = body_trim_after_exit(s->alternate);
        int stops =
            s->kind == ST_BLOCK ? child_stops : s->kind == ST_IF && child_stops && alternate_stops;

        if (s->kind == ST_EXPR && body_termination_call(s->expression))
            stops = 1;
        if (stops) {
            free_statements(s->next);
            s->next = NULL;
            return 1;
        }
    }

    return 0;
}

static void body_optimize(Function *f)
{
    BodyFacts *facts;

    if (cg.parser->no_strength_reduction || cg.parser->no_body_optimizations ||
        f->symbol->interrupt || statement_has_case(f->body))
        return;

    if (!body_slots_begin(f))
        return;

    body_narrow_far_locals(f);
    body_counted_loops(&f->body);
    facts = allocate(sizeof *facts);
    body_flow(f->body, facts);
    body_clear(facts);
    free(facts);
    scalar_refold(f->body);

    if (!f->jump_label_count && !body_asm_statements(f->body))
        body_trim_after_exit(f->body);

    if (f->body->kind == ST_BLOCK) {
        f->body->body = body_flatten(f->body->body);
        body_sink_guard_value(f->body->body);

        if (!cg.parser->no_indexed_operands && !f->jump_label_count &&
            !body_asm_statements(f->body))
            body_share_cursors(f, &f->body->body);
    }

    if (!f->jump_label_count && !body_asm_statements(f->body)) {
        body_flatten_tree(f->body);
        body_forward_single_locals(f, f->body, 0);
    }

    body_dead_locals(f);

    if (!cg.parser->no_known_values && !f->jump_label_count && !body_asm_statements(f->body))
        body_widen_unsigned_bytes(f);

    body_drop_unused_homes(f);

    // Dead stores leave empty statements behind, so flatten the top level again
    if (f->body->kind == ST_BLOCK)
        f->body->body = body_flatten(f->body->body);
}
