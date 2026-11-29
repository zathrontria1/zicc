#ifdef _MSC_VER
#define __far
#define __dpage
#define __noinline __declspec(noinline)
#endif

typedef struct
{
    int x;
    int y;
    int attr;
} item_t;

int cold_hits;
int cold_last;
int out_words[8];

// Defined after its callers, so they cannot know which registers it uses
__noinline int cold_take(int n);
__noinline void cold_mark(item_t *i);

item_t items[6] = {
    { 3, 10, 0x40 }, { 9, 20, 0x00 }, { 5, 30, 0x40 }, { 9, 40, 0x40 }, { 7, 50, 0x00 }, { 9, 60, 0x40 },
};

unsigned items_end = sizeof items; // byte offset just past the last item

static unsigned tail_payload[2] = {0x2468u, 0xace1u};
static unsigned *tail_watch;
static volatile unsigned tail_fields[5];

__noinline void tail_receive(unsigned size, unsigned mode, const unsigned int * __far source, unsigned port)
{
    tail_fields[0] = size;
    tail_fields[1] = mode;
    tail_fields[2] = source[1];
    tail_fields[3] = port;
    tail_fields[4] = tail_watch ? *tail_watch : 0u;
}

__noinline void tail_reuse_slot(const unsigned int * __far source, unsigned offset, unsigned size)
{
    cold_last = offset;
    tail_receive(size, 0x71u, source, 0xdau);
}

__noinline void tail_keep_slot(const unsigned int * __far source, unsigned offset, unsigned size)
{
    cold_last = offset;
    tail_watch = &size;
    tail_receive(size, 0x91u, source, 0xeau);
}

// Only items whose x matches reach_x call cold_take, so most passes skip the call
__noinline int walk(item_t *i, item_t *end, int reach_x, int bias)
{
    int total = 0;
    int group = 4;
    int high = 0;
    int *out = out_words;

    while (i != end)
    {
        if ((unsigned)(reach_x - i->x) == 0 && cold_take(i->y))
        {
            total += 100;
        }

        high >>= 2;
        high |= i->attr & 0x40;
        *out++ = i->x + bias;
        total += i->y;

        if (--group == 0)
        {
            group = 4;
            total ^= high;
        }

        i++;
    }

    return total + (int)(out - out_words) * 3 + high + group;
}

// Same work with the call made on every pass, so nothing can be shared with walk
__noinline int walk_reference(item_t *i, item_t *end, int reach_x, int bias)
{
    int total = 0;
    int group = 4;
    int high = 0;
    int count = 0;

    for (; i != end; i++)
    {
        int hit = 0;

        if (reach_x == i->x)
        {
            hit = cold_take(i->y);
        }

        total += hit ? 100 : 0;
        high = (high >> 2) | (i->attr & 0x40);
        out_words[count++] = i->x + bias;
        total += i->y;
        group--;

        if (group == 0)
        {
            group = 4;
            total ^= high;
        }
    }

    return total + count * 3 + high + group;
}

__noinline int count_hits(int n)
{
    int hits = 0;
    int k;

    for (k = 0; k < n; k++)
    {
        if ((k & 7) == 5 && cold_take(k))
        {
            hits += 10;
        }

        hits += k;
    }

    return hits;
}

// The last two arguments arrive on the stack and are needed again after the call
__noinline int late_arguments(int a, int b, int c, int d)
{
    int t = cold_take(a);

    return t + b + c + d + c * d;
}

// The byte offset stays in Y, which callees keep, so the rare call needs no save around it
__noinline void mark_flagged(void)
{
    unsigned off = 0;

    while (off != items_end)
    {
        item_t *item = (item_t *)((unsigned char *)items + off);

        if (item->attr == 0x40)
        {
            cold_mark(item);
        }

        off += sizeof(item_t);
    }
}

__noinline void cold_mark(item_t *i)
{
    i->y++;
    cold_hits++;
}

__noinline int cold_take(int n)
{
    int a = n * 3;
    int b = n ^ 0x55;
    int c = n + 7;
    int d = a - b;
    int e = c * 5;

    cold_hits++;
    cold_last = a + b + c + d + e;

    return (n & 1) == 0;
}

int main(void)
{
    int expected_hits = 0;
    int k;

    if (walk(items, items + 6, 9, 1) != walk_reference(items, items + 6, 9, 1))
    {
        return 1;
    }

    if (walk(items, items + 6, 4, 2) != walk_reference(items, items + 6, 4, 2))
    {
        return 2;
    }

    cold_hits = 0;
    walk(items, items + 6, 9, 0);

    if (cold_hits != 3 || out_words[5] != 9)
    {
        return 3;
    }

    for (k = 0; k < 40; k++)
    {
        if ((k & 7) == 5 && (k & 1) == 0)
        {
            expected_hits += 10;
        }

        expected_hits += k;
    }

    if (count_hits(40) != expected_hits)
    {
        return 4;
    }

    if (late_arguments(4, 5, 6, 7) != 1 + 5 + 6 + 7 + 42)
    {
        return 5;
    }

    cold_hits = 0;
    mark_flagged();

    if (cold_hits != 4 || items[0].y != 11 || items[1].y != 20 || items[5].y != 61)
    {
        return 6;
    }

    tail_watch = 0;
    tail_reuse_slot(tail_payload, 0x139u, 0x584u);

    if (cold_last != 0x139 || tail_fields[0] != 0x584u || tail_fields[1] != 0x71u ||
        tail_fields[2] != 0xace1u || tail_fields[3] != 0xdau || tail_fields[4] != 0u) {
        return 7;
    }

    tail_keep_slot(tail_payload, 0x217u, 0x931u);
    tail_watch = 0;

    if (cold_last != 0x217 || tail_fields[0] != 0x931u || tail_fields[1] != 0x91u ||
        tail_fields[2] != 0xace1u || tail_fields[3] != 0xeau || tail_fields[4] != 0x931u) {
        return 8;
    }

    return 0;
}
