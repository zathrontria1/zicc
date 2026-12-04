void f(unsigned *p, unsigned n, unsigned c)
{
    unsigned i;

    c = (c & 1u) | 6u;

    for (i = 0; i < n; ++i) {
        p[i] = p[i] << c;
    }
}
