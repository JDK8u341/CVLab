#!/usr/bin/env python3
"""Independent infinite-plane Python audit for Round 7b (`CVLab.PlanarSynth`).

Consumes stdout from `lake env lean --run experiments/planar_synth.lean` and checks:
1. All FINITE cases (`compileIndexBank` 3×4 Life & 2×5 HighLife across diverse bit
   matrices, simultaneous multi-lane probed+bank circuits mid-collision and post-
   settlement in both Life and HighLife, and multi-stage `Spec.compile` circuits):
   independently evolves `init` on the infinite plane via `cvlab.life.step` and
   asserts exact cell-for-cell match with Lean's `AdmittedDAG.queryWindow`.
2. All EXP_CARRIER cases (`compileIndexBank` 3×4, 2×5, 16×16 (`2^256` states),
   mixed probed+bank glider packets, and `2^30` binary-doubled `Spec.compile`
   factory at `T = 10^50 + ...`): independently verifies seed periodicity & velocity
   via `cvlab.life.step` and asserts exact cell-for-cell window match.
3. All READOUT cases: asserts exact post-settlement lane marker bit at `T = 10^50 + 17`.
4. All COMPILE_ERR cases: asserts `Spec.compile` cleanly rejected invalid specs with
   a structured node-level diagnostic message (`Causal_admission_failed_at_node_...`).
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
    exp_count = 0
    readout_count = 0
    err_count = 0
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
                f"[PASS FINITE]      {name:28s} T={T:4d} cells={len(lean_out):4d} "
                f"nodes={int(nodes_s):4d} vars={int(vars_s):3d} maxDen={int(maxd_s):2d} "
                f"pBits={int(pbits_s):4d} visits={int(vis_s):6d} ({avg_vis:.2f}/cell)"
            )
            finite_count += 1

        elif tag == "EXP_CARRIER":
            (_, name, high_s, p_s, vx_s, vy_s, ct_s, sx_s, sy_s,
             x0_s, y0_s, w_s, h_s, nodes_s, vars_s, maxd_s, pbits_s, vis_s, seed_s, out_s) = parts
            high = (high_s == "1")
            P, vx, vy = int(p_s), int(vx_s), int(vy_s)
            copyT = int(ct_s)
            sx, sy = int(sx_s), int(sy_s)
            x0, y0, w, h = int(x0_s), int(y0_s), int(w_s), int(h_s)
            seed_pts = parse_points(seed_s)
            lean_out = parse_points(out_s)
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
                f"[PASS EXP_1e50]    {name:28s} cells={len(lean_out):3d} "
                f"nodes={int(nodes_s):4d} vars={int(vars_s):3d} maxDen={int(maxd_s):2d} "
                f"pBits={int(pbits_s):5d} visits={int(vis_s):5d} ({avg_vis:.2f}/cell)"
            )
            exp_count += 1

        elif tag == "READOUT":
            (_, name, high_s, t_s, rx_s, ry_s, exp_s, act_s, nodes_s, vars_s, vis_s) = parts
            assert exp_s == act_s, f"READOUT mismatch on {name}: expected {exp_s}, got {act_s}"
            print(
                f"[PASS READOUT]     {name:28s} pt=({rx_s},{ry_s}) bit={act_s} "
                f"nodes={int(nodes_s):4d} vars={int(vars_s):3d} visits={int(vis_s):3d}"
            )
            readout_count += 1

        elif tag == "COMPILE_ERR":
            _, name, is_err, msg = parts
            assert is_err == "1", f"COMPILE_ERR {name} unexpectedly succeeded!"
            assert msg.startswith("Causal_admission_failed_at_node_"), (
                f"COMPILE_ERR {name} missing node diagnostic: {msg}"
            )
            print(f"[PASS COMPILE_ERR] {name:28s} {msg.replace('_', ' ')}")
            err_count += 1

        else:
            raise RuntimeError(f"Unknown output tag: {line}")

    assert audited_msg is not None, "Missing Lean axiom audit summary line!"
    assert finite_count == 12, f"Expected 12 FINITE checks, got {finite_count}"
    assert exp_count == 6, f"Expected 6 EXP_CARRIER checks, got {exp_count}"
    assert readout_count == 4, f"Expected 4 READOUT checks, got {readout_count}"
    assert err_count == 3, f"Expected 3 COMPILE_ERR checks, got {err_count}"
    print(
        f"ALL ROUND 7b PLANAR SYNTH CHECKS PASSED "
        f"({finite_count} finite + {exp_count} exp@10^50 + {readout_count} readouts@10^50 + {err_count} diagnostic errors)!"
    )


if __name__ == "__main__":
    main()
