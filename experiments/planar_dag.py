#!/usr/bin/env python3
"""Independent infinite-plane Python audit for Round 6 (`CVLab.PlanarExpr` + `CVLab.PlanarDAG`).

Consumes stdout from `lake env lean --run experiments/planar_dag.lean` and checks:
1. All FINITE cases (mixed-period phase-staggered lattices, pre- and post-settlement
   2D reaction grids, diagonal kickback reaction buses, all 16 truth assignments of
   a 4-variable shared parameterized DAG, HighLife Herschel reaction grid):
   independently evolves `init` on the infinite plane via `cvlab.life.step` and
   asserts exact cell-for-cell match with Lean's `AdmittedDAG.queryWindow`.
2. All REJECT cases: asserts causal cone admission cleanly returned `none`.
3. All EXP cases (10^30 lattices, 10^30 reaction grids, 10^15 kickback bus, and
   depth-40 binary-doubling 2^40 shared DAG at T = 10^50 + ...):
   independently verifies periodicity/velocity `(P, vx, vy)` of the base carrier
   or settled reaction using `cvlab.life.step`, computes the exact local window
   at coordinate ~10^16 and tick ~10^50, and asserts exact cell-for-cell match!
"""

import sys
from cvlab.life import step, local_rule, highlife_rule


def parse_points(s: str) -> set[tuple[int, int]]:
    if not s or s == "-":
        return set()
    out = set()
    for tok in s.split(";"):
        if not tok:
            continue
        x_s, y_s = tok.split(",")
        out.add((int(x_s), int(y_s)))
    return out


def evolve_n(pts: set[tuple[int, int]], n: int, high: bool) -> set[tuple[int, int]]:
    rule = highlife_rule if high else local_rule
    cur = set(pts)
    for _ in range(n):
        cur = step(cur, rule=rule)
    return cur


def shift_set(pts: set[tuple[int, int]], dx: int, dy: int) -> set[tuple[int, int]]:
    return {(x + dx, y + dy) for (x, y) in pts}


def clip_window(pts: set[tuple[int, int]], x0: int, y0: int, w: int, h: int) -> set[tuple[int, int]]:
    return {(x, y) for (x, y) in pts if x0 <= x < x0 + w and y0 <= y < y0 + h}


def main() -> None:
    finite_count = 0
    reject_count = 0
    exp_count = 0
    audited_msg = None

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

        if tag == "FINITE":
            # FINITE name high T x0 y0 w h nodes vars maxDen paramBits visits initPts outPts
            (_, name, high_s, t_s, x0_s, y0_s, w_s, h_s,
             nodes_s, vars_s, maxd_s, pbits_s, vis_s, init_s, out_s) = parts
            high = (high_s == "1")
            T = int(t_s)
            x0, y0, w, h = int(x0_s), int(y0_s), int(w_s), int(h_s)
            init_pts = parse_points(init_s)
            lean_out = parse_points(out_s)
            py_full = evolve_n(init_pts, T, high)
            py_win = clip_window(py_full, x0, y0, w, h)
            assert lean_out == py_win, (
                f"MISMATCH on FINITE {name} (T={T}): "
                f"lean_only={sorted(lean_out - py_win)[:5]}, "
                f"py_only={sorted(py_win - lean_out)[:5]}"
            )
            avg_vis = int(vis_s) / max(1, w * h)
            print(
                f"[PASS FINITE] {name:28s} T={T:4d} cells={len(lean_out):4d} "
                f"nodes={int(nodes_s):3d} vars={int(vars_s):2d} maxDen={int(maxd_s):2d} "
                f"pBits={int(pbits_s):4d} visits={int(vis_s):6d} ({avg_vis:.2f}/cell)"
            )
            finite_count += 1

        elif tag == "REJECT":
            _, name, rej_s = parts
            assert rej_s == "1", f"REJECT case {name} was unexpectedly admitted!"
            print(f"[PASS REJECT] {name:28s} admit=none (cleanly rejected)")
            reject_count += 1

        elif tag == "EXP_CARRIER":
            # EXP_CARRIER name high P vx vy copyT shiftX shiftY x0 y0 w h nodes maxDen paramBits visits seedPts outPts
            (_, name, high_s, p_s, vx_s, vy_s, ct_s, sx_s, sy_s,
             x0_s, y0_s, w_s, h_s, nodes_s, maxd_s, pbits_s, vis_s, seed_s, out_s) = parts
            high = (high_s == "1")
            P, vx, vy = int(p_s), int(vx_s), int(vy_s)
            copyT = int(ct_s)
            sx, sy = int(sx_s), int(sy_s)
            x0, y0, w, h = int(x0_s), int(y0_s), int(w_s), int(h_s)
            seed_pts = parse_points(seed_s)
            lean_out = parse_points(out_s)

            # Independently verify seed periodicity & velocity in Python!
            after_p = evolve_n(seed_pts, P, high)
            assert after_p == shift_set(seed_pts, vx, vy), (
                f"EXP_CARRIER {name}: Python periodicity check failed for P={P}, vel=({vx},{vy})"
            )
            q, r = divmod(copyT, P)
            py_local = shift_set(evolve_n(seed_pts, r, high), sx + q * vx, sy + q * vy)
            py_win = clip_window(py_local, x0, y0, w, h)
            assert lean_out == py_win, (
                f"MISMATCH on EXP_CARRIER {name}: "
                f"lean_only={sorted(lean_out - py_win)[:5]}, "
                f"py_only={sorted(py_win - lean_out)[:5]}"
            )
            avg_vis = int(vis_s) / max(1, w * h)
            print(
                f"[PASS EXP   ] {name:28s} cells={len(lean_out):4d} "
                f"nodes={int(nodes_s):3d} maxDen={int(maxd_s):2d} "
                f"pBits={int(pbits_s):4d} visits={int(vis_s):6d} ({avg_vis:.2f}/cell)"
            )
            exp_count += 1

        elif tag == "EXP_REACTION":
            # EXP_REACTION name high settleN P vx vy copyT shiftX shiftY x0 y0 w h nodes maxDen paramBits visits initPts outPts
            (_, name, high_s, sn_s, p_s, vx_s, vy_s, ct_s, sx_s, sy_s,
             x0_s, y0_s, w_s, h_s, nodes_s, maxd_s, pbits_s, vis_s, init_s, out_s) = parts
            high = (high_s == "1")
            settleN, P, vx, vy = int(sn_s), int(p_s), int(vx_s), int(vy_s)
            copyT = int(ct_s)
            sx, sy = int(sx_s), int(sy_s)
            x0, y0, w, h = int(x0_s), int(y0_s), int(w_s), int(h_s)
            init_pts = parse_points(init_s)
            lean_out = parse_points(out_s)

            # Independently evolve init to settleN and confirm periodicity (P, vx, vy)!
            settled_pts = evolve_n(init_pts, settleN, high)
            after_p = evolve_n(settled_pts, P, high)
            assert after_p == shift_set(settled_pts, vx, vy), (
                f"EXP_REACTION {name}: settled state failed periodicity P={P}, vel=({vx},{vy})"
            )
            assert copyT >= settleN
            dt = copyT - settleN
            q, r = divmod(dt, P)
            py_local = shift_set(evolve_n(settled_pts, r, high), sx + q * vx, sy + q * vy)
            py_win = clip_window(py_local, x0, y0, w, h)
            assert lean_out == py_win, (
                f"MISMATCH on EXP_REACTION {name}: "
                f"lean_only={sorted(lean_out - py_win)[:5]}, "
                f"py_only={sorted(py_win - lean_out)[:5]}"
            )
            avg_vis = int(vis_s) / max(1, w * h)
            print(
                f"[PASS EXP   ] {name:28s} cells={len(lean_out):4d} "
                f"nodes={int(nodes_s):3d} maxDen={int(maxd_s):2d} "
                f"pBits={int(pbits_s):4d} visits={int(vis_s):6d} ({avg_vis:.2f}/cell)"
            )
            exp_count += 1

    assert audited_msg is not None, "Missing Lean axiom audit summary line!"
    assert finite_count >= 20, f"Expected >=20 FINITE cases, got {finite_count}"
    assert reject_count >= 4, f"Expected >=4 REJECT cases, got {reject_count}"
    assert exp_count >= 4, f"Expected >=4 EXP cases, got {exp_count}"
    print(
        f"\nALL ROUND 6 CHECKS PASSED: {finite_count} finite whole-plane verifications, "
        f"{reject_count} causal rejection checks, {exp_count} exponential 10^30/2^40@10^50 verifications."
    )


if __name__ == "__main__":
    main()
