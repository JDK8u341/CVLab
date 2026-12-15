#!/usr/bin/env python3
"""Independent infinite-plane Python audit for Round 8 (`CVLab.PlanarTimeCone` + `CVLab.PlanarInteract`).

Consumes stdout from `lake env lean --run experiments/planar_interact.lean` and checks:
1. STATS assertions: verifies structural non-expansion (`unexpandedBgNodes`, `arraySplits`,
   `condBranches`), O(1) history skipping (`skippedTicks > 3*10^50` vs tiny `simulatedTicks`),
   and automatic emergent secondary feedback (`secondaryFeedbacks >= 1`).
2. FINITE checks: independently evolves full-plane `init` via `cvlab.life.step` (`local_rule`
   or `highlife_rule`) and asserts exact cell-for-cell whole-plane equality!
3. LOCAL_WIN checks: independently evolves local interacting seeds `localT` ticks, shifts by
   `(shiftX, shiftY)`, clips to `[x0, x0+w) × [y0, y0+h)`, and asserts exact cell-for-cell
   equality (covering `10^50` delayed collisions, `10^30` interacting lattices, `10^15` surgical
   arrays, and `2^256 + 2^40` gated circuits!).
4. EXP_CARRIER checks: independently verifies periodicity & velocity of emergent/background
   carriers via `cvlab.life.step` and asserts exact cell-for-cell match at `T ~ 10^50`/`10^51`.
5. BOWTIE_ERR checks: verifies structured failure diagnostic on insufficient settle budget.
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
    stats_map: dict[str, dict[str, int]] = {}
    finite_count = 0
    local_count = 0
    exp_count = 0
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

        if tag == "STATS":
            (_, name, nodes_s, bg_s, skip_s, sim_s, cells_s, probes_s, cbr_s, aspl_s, sfb_s) = parts
            st = {
                "nodes": int(nodes_s),
                "unexpandedBg": int(bg_s),
                "skippedTicks": int(skip_s),
                "simulatedTicks": int(sim_s),
                "simulatedCells": int(cells_s),
                "probes": int(probes_s),
                "condBranches": int(cbr_s),
                "arraySplits": int(aspl_s),
                "secondaryFeedbacks": int(sfb_s),
            }
            stats_map[name] = st
            skip_disp = f"{st['skippedTicks']:.3e}" if st["skippedTicks"] >= 10**9 else str(st["skippedTicks"])
            print(
                f"[STATS]            {name:28s} nodes={st['nodes']:4d} bgUnexp={st['unexpandedBg']:4d} "
                f"skip={skip_disp:>10s} simT={st['simulatedTicks']:3d} cells={st['simulatedCells']:2d} "
                f"probes={st['probes']:5d} cBr={st['condBranches']} aSpl={st['arraySplits']} fb={st['secondaryFeedbacks']}"
            )

        elif tag == "FINITE":
            (_, name, high_s, t_s, x0_s, y0_s, w_s, h_s, nodes_s, vis_s, init_s, out_s) = parts
            high = (high_s == "1")
            T = int(t_s)
            x0, y0, w, h = int(x0_s), int(y0_s), int(w_s), int(h_s)
            init_pts = parse_points(init_s)
            lean_out = parse_points(out_s)
            py_full = evolve_n(init_pts, T, high)
            py_win = clip_window(py_full, x0, y0, w, h)
            assert py_full == py_win, (
                f"FINITE {name} window clipped live cells! outside={sorted(py_full - py_win)[:5]}"
            )
            assert lean_out == py_full, (
                f"MISMATCH on FINITE {name} (T={T}): "
                f"lean_only={sorted(lean_out - py_full)[:5]}, "
                f"py_only={sorted(py_full - lean_out)[:5]}"
            )
            avg_vis = int(vis_s) / max(1, w * h)
            print(
                f"[PASS FINITE]      {name:28s} T={T:4d} cells={len(lean_out):3d} "
                f"nodes={int(nodes_s):4d} visits={int(vis_s):6d} ({avg_vis:.2f}/cell)"
            )
            finite_count += 1

        elif tag == "LOCAL_WIN":
            (_, name, high_s, lt_s, sx_s, sy_s, x0_s, y0_s, w_s, h_s,
             nodes_s, vis_s, init_s, out_s) = parts
            high = (high_s == "1")
            localT = int(lt_s)
            sx, sy = int(sx_s), int(sy_s)
            x0, y0, w, h = int(x0_s), int(y0_s), int(w_s), int(h_s)
            init_pts = parse_points(init_s)
            lean_out = parse_points(out_s)
            py_ev = shift_set(evolve_n(init_pts, localT, high), sx, sy)
            py_win = clip_window(py_ev, x0, y0, w, h)
            assert lean_out == py_win, (
                f"MISMATCH on LOCAL_WIN {name} (localT={localT}): "
                f"lean_only={sorted(lean_out - py_win)[:5]}, "
                f"py_only={sorted(py_win - lean_out)[:5]}"
            )
            avg_vis = int(vis_s) / max(1, w * h)
            print(
                f"[PASS LOCAL_WIN]   {name:28s} localT={localT:3d} cells={len(lean_out):3d} "
                f"nodes={int(nodes_s):4d} visits={int(vis_s):6d} ({avg_vis:.2f}/cell)"
            )
            local_count += 1

        elif tag == "EXP_CARRIER":
            (_, name, high_s, p_s, vx_s, vy_s, ct_s, sx_s, sy_s,
             x0_s, y0_s, w_s, h_s, nodes_s, vis_s, seed_s, out_s) = parts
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
                f"nodes={int(nodes_s):4d} visits={int(vis_s):5d} ({avg_vis:.2f}/cell)"
            )
            exp_count += 1

        elif tag == "BOWTIE_ERR":
            _, name, is_err, msg = parts
            assert is_err == "1", f"BOWTIE_ERR {name} unexpectedly succeeded!"
            assert msg.startswith("bowtie:"), f"BOWTIE_ERR {name} unexpected message: {msg}"
            print(f"[PASS BOWTIE_ERR]  {name:28s} {msg.replace('_', ' ')}")
            err_count += 1

        else:
            raise RuntimeError(f"Unknown output tag: {line}")

    # Quantitative structural & history-skipping assertions!
    assert audited_msg is not None, "Missing Lean axiom audit summary line!"
    assert stats_map["delayed_1e50_kickback"]["skippedTicks"] > 3 * 10**50
    assert stats_map["delayed_1e50_kickback"]["simulatedTicks"] <= 100
    assert stats_map["cascade_stage2_1e50"]["skippedTicks"] > 3 * 10**50
    assert stats_map["cascade_stage2_1e50"]["simulatedTicks"] <= 160
    assert stats_map["secondary_feedback_eater"]["secondaryFeedbacks"] >= 1
    assert stats_map["surgical_1e15_array"]["arraySplits"] >= 1
    assert stats_map["surgical_1e15_array"]["nodes"] < 40
    assert stats_map["bank2p256_2p40_and_gate"]["unexpandedBg"] > 500
    assert 2 <= stats_map["bank2p256_2p40_and_gate"]["condBranches"] <= 4

    assert finite_count == 20, f"Expected 20 FINITE checks, got {finite_count}"
    assert local_count == 23, f"Expected 23 LOCAL_WIN checks, got {local_count}"
    assert exp_count == 5, f"Expected 5 EXP_CARRIER checks, got {exp_count}"
    assert err_count == 1, f"Expected 1 BOWTIE_ERR check, got {err_count}"

    print(
        f"ALL ROUND 8 INTERACTING COMPOSITION CHECKS PASSED "
        f"({len(stats_map)} bowtie ops, {finite_count} full-plane finite + "
        f"{local_count} local/10^30/10^15/gate windows + {exp_count} deep@10^50/10^51 + {err_count} diagnostic error)!"
    )


if __name__ == "__main__":
    main()
