#ifdef _MSC_VER
#define __noinline __declspec(noinline)
#endif

#include <stdint.h>

// A signed shift lowers to an xor and a subtract, so the constant that follows it should
// fold into that subtract instead of becoming a second sec and sbc
int16_t shifted;
int16_t wide_in;

__noinline int16_t shift_minus(int16_t value)
{
    return (int16_t)((value >> 4) - 128);
}

__noinline int16_t shift_plus(int16_t value)
{
    return (int16_t)((value >> 3) + 1000);
}

__noinline int16_t shift_both(int16_t value)
{
    return (int16_t)(((value >> 2) - 77) + 300);
}

__noinline int16_t two_adds(int16_t value)
{
    return (int16_t)((value ^ 0x1234) + 5 + 9);
}

int main(void)
{
    int32_t value;

    for (value = -32768; value < 32768; value += 97)
    {
        int16_t v = (int16_t)value;

        if (shift_minus(v) != (int16_t)((v >> 4) - 128))
        {
            return 1;
        }

        if (shift_plus(v) != (int16_t)((v >> 3) + 1000))
        {
            return 2;
        }

        if (shift_both(v) != (int16_t)(((v >> 2) - 77) + 300))
        {
            return 3;
        }

        if (two_adds(v) != (int16_t)((v ^ 0x1234) + 14))
        {
            return 4;
        }
    }

    return 0;
}
