#ifdef _MSC_VER
#define __noinline __declspec(noinline)
#define __far
#endif

#include <stdbool.h>
#include <stdint.h>

// An animation clip lookup shaped like Dragon's obj_anim_set(): both the branch and its join index
// a far clip table with the same id, so the far address is built once above the branch
typedef struct
{
    uint8_t first_step;
    uint8_t step_count;
    uint8_t loop_step;
    uint8_t pad;
} clip_t;

typedef struct
{
    uint8_t clip;
    uint8_t step;
    uint8_t slot;
} anim_t;

#define NO_LOOP 255u
#define CLIP_COUNT 6u

static const clip_t clip_table[CLIP_COUNT] =
{
    {0, 1, NO_LOOP, 0},
    {1, 3, 0, 0},
    {4, 4, 2, 0},
    {8, 2, NO_LOOP, 0},
    {10, 5, 1, 0},
    {15, 1, 0, 0}
};

anim_t live;
anim_t model;
unsigned bumps;

// The branch and the join both index clips with id, so one address serves both
__noinline bool anim_set(anim_t *a, unsigned id, const clip_t * __far clips)
{
    unsigned step = 0;

    if (id == a->clip)
    {
        step = a->step + 1;

        if (step >= clips[id].step_count)
        {
            step = clips[id].loop_step;

            if (step == NO_LOOP)
            {
                return false;
            }
        }
    }

    a->clip = (uint8_t)id;
    a->step = (uint8_t)step;
    a->slot = (uint8_t)(step + clips[id].first_step);
    return true;
}

// Negative: a path that leaves before the join never builds the address, so it must stay below the branch
__noinline unsigned early_exit(anim_t *a, unsigned id, const clip_t * __far clips)
{
    unsigned count = 0;

    if (id == a->clip)
    {
        count = clips[id].step_count;
    }

    if (count == 0)
    {
        return 0;
    }

    a->slot = (uint8_t)(clips[id].first_step + count);
    return count;
}

// Negative: a store between the two reads changes which id the join looks at
__noinline unsigned reload_id(anim_t *a, unsigned id, const clip_t * __far clips)
{
    unsigned count = 0;

    if (id == a->clip)
    {
        count = clips[id].step_count;
    }

    a->clip = (uint8_t)(id + 1u);
    id = a->clip;
    return count + clips[id].first_step;
}

// Negative: the join's index only exists on one side, so the two sums are different values
__noinline unsigned other_index(anim_t *a, unsigned id, const clip_t * __far clips)
{
    unsigned count = 0;
    unsigned next = a->step;

    if (id == a->clip)
    {
        count = clips[id].step_count;
        next = id + 1u;
    }

    return count + clips[next].loop_step;
}

// Plain near-table version used as the expected behaviour
static bool model_set(anim_t *a, unsigned id)
{
    unsigned step = 0;

    if (id == a->clip)
    {
        step = a->step + 1u;

        if (step >= clip_table[id].step_count)
        {
            step = clip_table[id].loop_step;

            if (step == NO_LOOP)
            {
                return false;
            }
        }
    }

    a->clip = (uint8_t)id;
    a->step = (uint8_t)step;
    a->slot = (uint8_t)(step + clip_table[id].first_step);
    return true;
}

int main(void)
{
    const clip_t * __far far_clips = clip_table;
    unsigned seed = 7;

    live.clip = 0;
    live.step = 0;
    model = live;

    // A long pseudo random walk over clips hits restarts, advances, loops and held final steps
    for (unsigned i = 0; i < 600; ++i)
    {
        unsigned id;
        bool want;
        bool got;

        seed = (seed * 75u + 74u) & 0xFFFFu;
        id = (seed >> 3) % CLIP_COUNT;

        // Stay on the same clip about half the time so steps advance
        if ((seed & 1u) != 0)
        {
            id = live.clip;
        }

        want = model_set(&model, id);
        got = anim_set(&live, id, far_clips);

        if (got != want)
        {
            return 1;
        }

        if (live.clip != model.clip || live.step != model.step || live.slot != model.slot)
        {
            return 2;
        }

        // A held step leaves the clip alone but the walk must keep going
        if (!got)
        {
            live.step = 0;
            model.step = 0;
        }
    }

    for (unsigned id = 0; id < CLIP_COUNT; ++id)
    {
        for (unsigned clip = 0; clip < CLIP_COUNT; ++clip)
        {
            unsigned count = clip_table[id].step_count;
            unsigned first = clip_table[id].first_step;
            unsigned want_exit = clip == id ? count : 0u;
            unsigned want_reload;
            unsigned want_other;
            anim_t probe;

            probe.clip = (uint8_t)clip;
            probe.step = 1;
            probe.slot = 0;

            if (early_exit(&probe, id, far_clips) != want_exit)
            {
                return 3;
            }

            if (want_exit != 0u && probe.slot != (uint8_t)(first + count))
            {
                return 4;
            }

            // The last id has no id + 1 entry to read back
            if (id + 1u >= CLIP_COUNT)
            {
                continue;
            }

            probe.clip = (uint8_t)clip;
            want_reload = (clip == id ? count : 0u) + clip_table[id + 1u].first_step;

            if (reload_id(&probe, id, far_clips) != want_reload || probe.clip != (uint8_t)(id + 1u))
            {
                return 5;
            }

            probe.clip = (uint8_t)clip;
            probe.step = (uint8_t)((clip + 1u) % CLIP_COUNT);
            want_other = clip == id ? count + clip_table[id + 1u].loop_step : clip_table[probe.step].loop_step;

            if (other_index(&probe, id, far_clips) != want_other)
            {
                return 6;
            }
        }
    }

    return 0;
}
