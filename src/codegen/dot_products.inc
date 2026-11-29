/* Loop-invariant signed-byte dot-product strength reduction:
 *   sum_k (+|-) v_k * c_k   (v_k in [-128, 127], loop-invariant c_k in [-255, 255])
 * Before the loop, each c_k is packed as (|c_k| | (mask_k << 8)) where
 *   mask_k = $80 (128) if c_k >= 0,  $7F (127) if c_k < 0,
 * and neg_bias = -sum_k (|c_k| * mask_k).
 * Inside the loop, each term computes unsigned (v_k ^ mask_k) * |c_k| in .a8
 * using the $4202/$4203/$4216 hardware multiplier and sums onto neg_bias. */

static int dot_reserved_symbol(const Symbol *v)
{
    unsigned i;

    if (!v)
        return 0;

    for (i = 0; i < dot_state.count; ++i) {
        if (dot_state.dots[i].bias_sym == v)
            return 1;
    }

    for (i = 0; i < dot_state.pack_count; ++i) {
        if (dot_state.packs[i].pack_sym == v)
            return 1;
    }

    return 0;
}
