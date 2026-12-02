"""Regression checks for 2-constant shifts, XBA variable shifts, and scaled far loads."""

from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent
ZICC = ROOT / "bin" / "zicc.exe"


def compile_s(src: str, tmp: Path, name: str) -> str:
    c_path = tmp / f"{name}.c"
    s_path = tmp / f"{name}.s"
    c_path.write_text(src, encoding="utf-8")
    subprocess.run(
        [str(ZICC), str(c_path), "-o", str(s_path), "-I", str(ROOT / "include"), "--ir-verify"],
        cwd=ROOT,
        check=True,
    )
    return s_path.read_text(encoding="utf-8")


def main():
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)

        # 1. 2-constant ternary shift: x >> (cond ? 0 : 8)
        s_ternary = compile_s(
            """
            #include <stdint.h>
            uint16_t pick_byte(uint16_t x, uint16_t col) {
                return (x >> ((col & 1u) ? 0u : 8u)) & 0xffu;
            }
            """,
            tmp,
            "ternary_shift",
        )
        assert "    xba\n" in s_ternary, s_ternary
        assert "    dex\n    bne " not in s_ternary, s_ternary

        # 2. Variable 16-bit shift >= 8 uses XBA fast path
        s_var = compile_s(
            """
            #include <stdint.h>
            uint16_t var_lshr(uint16_t x, uint16_t n) {
                return x >> n;
            }
            """,
            tmp,
            "var_shift",
        )
        assert "    cpx #$0008\n" in s_var and "    xba\n" in s_var, s_var

        # 3. Scaled far pointer indexing with bounded index emits lda [__arith_lhs],y
        s_far = compile_s(
            """
            #include <stdint.h>
            uint16_t sum_far(const uint16_t * __far p, uint16_t n) {
                uint16_t s = 0;
                if (n > 16u) n = 16u;
                for (uint16_t i = 0; i < n; i++) {
                    s += p[i * 2u] + p[i * 2u + 1u];
                }
                return s;
            }
            """,
            tmp,
            "far_scaled",
        )
        assert re.search(r"lda \[__arith_lhs[^\]]*\],y", s_far), s_far

    print("PASS: 2-constant shift, XBA variable shift, and scaled far-pointer indexing")


if __name__ == "__main__":
    main()
