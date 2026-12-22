#ifdef _MSC_VER
#define __noinline __declspec(noinline)
#endif

#include <stdint.h>

// Values that can live in either direct page or a stack slot, and flags that only steer branches
typedef struct
{
    uint16_t x;
    uint16_t y;
    uint16_t state;
} actor_t;

actor_t actor;
uint16_t words[8] = {1, 0xFFFFu, 300, 7, 0x8000u, 12, 0x1234, 99};

// Defined in another file, so its callers must assume it uses all of direct page. A value needed after
// the call lives on the stack
extern uint16_t history;
uint16_t remember(uint16_t value);

// The later arguments arrive on the stack and are read once or twice, so a copy only adds work
__noinline uint16_t few_reads(actor_t *a, uint16_t step, uint16_t low, uint16_t high, uint16_t bonus)
{
    uint16_t x = (uint16_t)(a->x + step);
    uint16_t y = (uint16_t)(a->y ^ step);

    if (x < low)
    {
        a->state = y;
        x = low;
    }

    if ((uint16_t)(x + y) > high)
    {
        a->state = (uint16_t)(x - y);
        x = (uint16_t)(x + high);
    }

    if (y & 1u)
    {
        x = (uint16_t)(x + bonus);
    }

    a->x = x;
    a->y = y;

    return x;
}

// The loop reads its mask on every pass, so one copy to direct page pays
__noinline uint16_t loop_reads(const uint16_t *from, uint16_t count, uint16_t bias, uint16_t mask)
{
    uint16_t sum = bias;

    while (count)
    {
        sum = (uint16_t)(sum + ((*from++ + sum) & mask));
        sum = (uint16_t)(sum ^ mask);
        --count;
    }

    return sum;
}

// The best value lives across the calls. A path that keeps it should not copy it out and store it back
__noinline uint16_t kept_across_calls(uint16_t a, uint16_t b, uint16_t limit, uint16_t bonus)
{
    uint16_t best = remember(a);
    uint16_t next = remember(b);

    if (next > limit)
    {
        best = next;
    }

    if (best & 1u)
    {
        best = (uint16_t)(best + bonus);
    }

    next = remember(limit);

    if (next < best)
    {
        best = next;
    }

    remember(bonus);

    return best;
}

// Whether the words differ is tested in two later places
__noinline uint16_t differ_twice(actor_t *a, uint16_t left, uint16_t right)
{
    int differs = left != right;
    uint16_t total = 0;

    if (a->state)
    {
        total = remember(left);

        if (differs)
        {
            total = (uint16_t)(total + 3u);
        }
    }
    else
    {
        a->state = 4;
    }

    if (differs)
    {
        return (uint16_t)(total + 1u);
    }

    return total;
}

// The same with the test turned around
__noinline uint16_t equal_twice(actor_t *a, uint16_t left, uint16_t right)
{
    int same = left == right;
    uint16_t total = 0;

    if (a->state)
    {
        total = remember(left);

        if (same)
        {
            total = (uint16_t)(total + 3u);
        }
    }
    else
    {
        a->state = 4;
    }

    if (same)
    {
        return (uint16_t)(total + 1u);
    }

    return total;
}

// This flag is also returned as a number, so it has to stay 0 or 1
__noinline uint16_t returned_flag(actor_t *a, uint16_t left, uint16_t right)
{
    int differs = left != right;

    if (a->state)
    {
        remember(right);
    }

    if (differs)
    {
        a->y = 9;
    }

    return (uint16_t)differs;
}

static uint16_t mixed;

static void mix(uint16_t value)
{
    mixed = (uint16_t)(((mixed << 5) | (mixed >> 11)) + value);
}

int main(void)
{
    static const uint16_t values[] = {0, 1, 2, 255, 256, 257, 0x7FFFu, 0x8000u, 0xFF00u, 0xFFFFu};
    uint16_t i;
    uint16_t j;

    for (i = 0; i < 10; ++i)
    {
        for (j = 0; j < 10; ++j)
        {
            uint16_t a = values[i];
            uint16_t b = values[j];
            uint16_t state = (uint16_t)((i + j) & 1u);

            actor.x = a;
            actor.y = b;
            actor.state = 0;
            mix(few_reads(&actor, b, 200, 40000u, a));
            mix(actor.x);
            mix(actor.y);
            mix(actor.state);
            mix(loop_reads(words, (uint16_t)(j & 7u), a, b));

            mix(kept_across_calls(a, b, 9000, 30));
            mix(history);

            actor.state = state;

            mix(differ_twice(&actor, a, b));
            mix(equal_twice(&actor, a, b));
            mix(returned_flag(&actor, a, b));
            actor.state = 0;

            if (differ_twice(&actor, a, b) != (a != b) || actor.state != 4)
            {
                return 1;
            }

            actor.state = 0;

            if (equal_twice(&actor, a, b) != (a == b) || actor.state != 4)
            {
                return 2;
            }

            mix(differ_twice(&actor, a, b));
            mix(equal_twice(&actor, a, b));
            actor.y = 5;

            if (returned_flag(&actor, a, b) != (a != b) || actor.y != (a != b ? 9 : 5))
            {
                return 3;
            }

            mix(history);
        }
    }

    // The host build and the console build must both arrive at this number
    return mixed == EXPECTED_MIX ? 0 : 4;
}
