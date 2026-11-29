#ifdef _MSC_VER
#define __noinline __declspec(noinline)
#define __far
#define __dpage
#endif

#include <stdint.h>

// A door search like Dragon's map_find_door(): a far list of signed boxes is tested against a
// fixed point. Each bound is read fresh from the list, so it is the compare's memory operand
typedef struct
{
    int left;
    int right;
    int top;
    int bottom;
    int pad[3];
} box_t;

typedef struct
{
    int x;
    int y;
} point_t;

#define BOX_COUNT 6

box_t boxes[BOX_COUNT];
__dpage const box_t * __far m_boxes;
unsigned m_box_count;
point_t point;

__noinline const box_t * __far find_box(const point_t * __far p)
{
    const box_t * __far box = m_boxes;
    int remaining = m_box_count;

    while (remaining != 0)
    {
        if (p->x >= box->left && p->x < box->right && p->y >= box->top && p->y < box->bottom)
        {
            return box;
        }

        remaining--;
        box++;
    }

    return 0;
}

static int reference(int x, int y)
{
    for (int i = 0; i < (int)m_box_count; ++i)
    {
        if (x >= boxes[i].left && x < boxes[i].right && y >= boxes[i].top && y < boxes[i].bottom)
        {
            return i;
        }
    }

    return -1;
}

// Points and boxes near both ends of the signed range, where a plain unsigned compare or a
// subtract without its overflow fix would pick the wrong side
static const int edges[] = {-32768, -32767, -300, -1, 0, 1, 255, 32766, 32767};

int main(void)
{
    static const int lefts[BOX_COUNT] = {-32768, -300, 0, 32700, -5, 100};
    static const int rights[BOX_COUNT] = {-32767, 1, 256, 32767, 5, 32767};
    static const int tops[BOX_COUNT] = {-32768, -1, -32768, 0, 30000, -100};
    static const int bottoms[BOX_COUNT] = {32767, 32767, 0, 32767, 32767, 100};
    unsigned edge_count = sizeof edges / sizeof edges[0];

    for (unsigned i = 0; i < BOX_COUNT; ++i)
    {
        boxes[i].left = lefts[i];
        boxes[i].right = rights[i];
        boxes[i].top = tops[i];
        boxes[i].bottom = bottoms[i];
    }

    m_boxes = boxes;

    for (unsigned count = 0; count <= BOX_COUNT; count += 3)
    {
        m_box_count = count;

        for (unsigned xi = 0; xi < edge_count; ++xi)
        {
            for (unsigned yi = 0; yi < edge_count; ++yi)
            {
                const box_t * __far found;
                int expected;

                point.x = edges[xi];
                point.y = edges[yi];
                found = find_box(&point);
                expected = reference(point.x, point.y);

                if (expected < 0 ? found != 0 : found != &boxes[expected])
                {
                    return 1 + (int)xi;
                }
            }
        }
    }

    return 0;
}
