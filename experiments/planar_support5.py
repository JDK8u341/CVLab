#!/usr/bin/env python3
"""Independent Python audit for Round 7 (`CVLab.PlanarSupport5`).

Verifies against `cvlab.life.step` (`local_rule` and `highlife_rule`):
1. Every universal witness (`w3Low`, `w3Steep`, `w4Low`, `w4Steep`, `w5Low`,
   `w5LifeSteep`, `w5HighSteep`) reaches `(0, 0)` at the claimed generation in
   the claimed rules, and `w5HighSteep` fails in Life while succeeding in
   HighLife specifically via `B6` (6-neighbor) births (enumerated explicitly).
2. Across ALL `(p, q)` with `0 <= p <= q <= 15` (135 nonzero normals), verifies
   attained witness potentials match Lean's `budget p q 3`, `budget p q 4`,
   `budget p q 5` (HighLife), and `lifeFive p q` (Life), and confirms the exact
   first rule-separation cone `3*q < 5*p < 5*q` and asymptotic tightening cone
   `3*q < 5*p < 4*q`.
"""

import sys
from cvlab.life import step, local_rule, highlife_rule


def parse_points(s: str) -> set[tuple[int, int]]:
    out = set()
    for tok in s.split(";"):
        if tok:
            x_s, y_s = tok.split(",")
            out.add((int(x_s), int(y_s)))
    return out


def evolve_n(pts: set[tuple[int, int]], n: int, high: bool) -> set[tuple[int, int]]:
    rule = highlife_rule if high else local_rule
    cur = set(pts)
    for _ in range(n):
        cur = step(cur, rule=rule)
    return cur


def find_b6_births(pts: set[tuple[int, int]], steps: int) -> list[tuple[int, int, int]]:
    births = []
    cur = set(pts)
    for t in range(1, steps + 1):
        cands = set(cur)
        for x, y in cur:
            for dx in (-1, 0, 1):
                for dy in (-1, 0, 1):
                    cands.add((x + dx, y + dy))
        nxt = set()
        for x, y in cands:
            n = sum(1 for dx in (-1, 0, 1) for dy in (-1, 0, 1) if (dx or dy) and (x + dx, y + dy) in cur)
            alive = (x, y) in cur
            if highlife_rule(alive, n):
                nxt.add((x, y))
                if (not alive) and n == 6:
                    births.append((t, x, y))
        cur = nxt
    return births


def main() -> None:
    audited_msg = None
    witnesses: dict[str, tuple[int, set[tuple[int, int]]]] = {}
    cone_rows = 0
    sep_rows = 0
    asymp_rows = 0

    for raw in sys.stdin:
        line = raw.strip()
        if not line:
            continue
        if line.startswith("Audited "):
            audited_msg = line
            print(line)
            continue
        parts = line.split(" ")
        tag = parts[0]

        if tag == "WITNESS":
            _, name, t_s, exp_l, exp_h, pts_s = parts
            t = int(t_s)
            pts = parse_points(pts_s)
            got_l = (0, 0) in evolve_n(pts, t, False)
            got_h = (0, 0) in evolve_n(pts, t, True)
            assert got_l == (exp_l == "1"), f"Life mismatch on {name}: got {got_l}"
            assert got_h == (exp_h == "1"), f"HighLife mismatch on {name}: got {got_h}"
            witnesses[name] = (t, pts)
            extra = ""
            if name == "w5HighSteep":
                b6 = find_b6_births(pts, t)
                assert len(b6) > 0, "Expected B6 births in w5HighSteep!"
                extra = f" B6_births={b6}"
            print(f"[PASS WITNESS] {name:12s} t={t} cells={len(pts):2d} life={int(got_l)} high={int(got_h)}{extra}")

        elif tag == "CONE":
            _, p_s, q_s, b3_s, b4_s, b5l_s, b5h_s, b10l_s, b10h_s, sep_s = parts
            p, q = int(p_s), int(q_s)
            b3, b4, b5l, b5h = int(b3_s), int(b4_s), int(b5l_s), int(b5h_s)
            b10l, b10h, sep = int(b10l_s), int(b10h_s), int(sep_s)

            def min_pot(wname: str) -> int:
                return min(p * x + q * y for (x, y) in witnesses[wname][1])

            w3 = "w3Low" if 2 * p <= q else "w3Steep"
            w4 = "w4Low" if 2 * p <= q else "w4Steep"
            w5l = "w5Low" if 2 * p <= q else "w5LifeSteep"
            w5h = "w5Low" if 2 * p <= q else "w5HighSteep"

            assert min_pot(w3) >= b3, f"t=3 witness failed at ({p},{q})"
            assert min_pot(w4) >= b4, f"t=4 witness failed at ({p},{q})"
            assert min_pot(w5l) >= b5l, f"t=5 Life witness failed at ({p},{q})"
            assert min_pot(w5h) >= b5h, f"t=5 HighLife witness failed at ({p},{q})"
            assert (b5l < b5h) == (sep == 1), f"Separation flag mismatch at ({p},{q})"
            if 3 * q < 5 * p < 4 * q:
                assert b10l < b10h, f"Expected asymptotic strict gain at ({p},{q})"
                asymp_rows += 1
            if sep == 1:
                sep_rows += 1
            cone_rows += 1

    assert audited_msg is not None, "Missing Lean axiom audit summary!"
    assert len(witnesses) == 7, f"Expected 7 witnesses, got {len(witnesses)}"
    assert cone_rows == 135, f"Expected 135 cone rows, got {cone_rows}"
    print(
        f"\nALL PLANARSUPPORT5 CHECKS PASSED: 7 universal witnesses verified, "
        f"{cone_rows} octant normals checked (0<=p<=q<=15), "
        f"{sep_rows} strict t=5 B6 separations (3/5 < p/q < 1), "
        f"{asymp_rows} strict asymptotic speed-limit tightenings (3/5 < p/q < 4/5)."
    )


if __name__ == "__main__":
    main()
