#!/usr/bin/env python3
"""Independent infinite-plane audit for CVLab.PlanarSchedule.

Reads pipe-separated test cases emitted by
`lake env lean --run experiments/planar_scheduler.lean` on stdin, simulates
each finite-horizon case independently using `cvlab.life.step` (both Life and
HighLife), and verifies exact whole-plane cell-by-cell agreement along with
directional horizon, fleeing-carrier extraction, and huge-horizon invariants.
"""

from __future__ import annotations

import sys
from typing import FrozenSet, Tuple

from cvlab.life import highlife_rule, local_rule, step

Point = Tuple[int, int]


def parse_points(raw: str) -> FrozenSet[Point]:
    raw = raw.strip()
    if not raw:
        return frozenset()
    pts = set()
    for token in raw.split(";"):
        token = token.strip()
        if not token:
            continue
        xs, ys = token.split(",")
        pts.add((int(xs), int(ys)))
    return frozenset(pts)


def evolve_plane(high: int, live: FrozenSet[Point], steps: int) -> FrozenSet[Point]:
    rule = highlife_rule if high else local_rule
    cur = live
    for _ in range(steps):
        cur = step(cur, rule=rule)
    return cur


def apart(a: FrozenSet[Point], b: FrozenSet[Point]) -> bool:
    for px, py in a:
        for qx, qy in b:
            if abs(px - qx) <= 2 and abs(py - qy) <= 2:
                return False
    return True


def main() -> int:
    saw_sentinel = False
    horizon_checked = 0
    runs_checked = 0
    huge_checked = 0

    for raw_line in sys.stdin:
        line = raw_line.strip()
        if not line:
            continue
        if line == "scheduler_checked":
            saw_sentinel = True
            continue
        if line.startswith("Audited "):
            continue

        parts = line.split("|")
        header = parts[0].strip().split()
        tag = header[0]

        if tag == "horizon":
            if len(parts) != 3:
                raise AssertionError(f"Malformed horizon line: {line}")
            label = header[1]
            dist = int(header[2])
            dir_jump = int(header[3])
            orth_jump = int(header[4])
            pts_a = parse_points(parts[1])
            pts_b = parse_points(parts[2])

            if label.startswith("diag_"):
                assert dir_jump == 2 * dist - 5, f"{label}: {dir_jump} != {2 * dist - 5}"
                assert orth_jump == (dist - 1) // 2, f"{label}: {orth_jump} != {(dist - 1) // 2}"
                assert dir_jump > orth_jump, f"{label}: diagonal did not beat orthogonal"

            if dir_jump <= 25:
                for high in (0, 1):
                    cur_a = pts_a
                    cur_b = pts_b
                    cur_m = pts_a | pts_b
                    for t in range(dir_jump):
                        assert apart(cur_a, cur_b), f"{label} high={high} touched at t={t}"
                        cur_a = evolve_plane(high, cur_a, 1)
                        cur_b = evolve_plane(high, cur_b, 1)
                        cur_m = evolve_plane(high, cur_m, 1)
                    assert cur_m == (cur_a | cur_b), f"{label} high={high} decoupling failed at t={dir_jump}"
            horizon_checked += 1

        elif tag == "run":
            if len(parts) != 3:
                raise AssertionError(f"Malformed run line: {line}")
            label = header[1]
            high = int(header[2])
            ticks = int(header[3])
            probes = int(header[4])
            jumps = int(header[5])
            skipped = int(header[6])
            extractions = int(header[7])
            final_active = int(header[8])
            final_carriers = int(header[9])
            init_pts = parse_points(parts[1])
            lean_final = parse_points(parts[2])

            expected_final = evolve_plane(high, init_pts, ticks)
            if lean_final != expected_final:
                extra = sorted(lean_final - expected_final)[:5]
                missing = sorted(expected_final - lean_final)[:5]
                raise AssertionError(
                    f"Mismatch on {label} (high={high}, T={ticks}): "
                    f"extra={extra} missing={missing}"
                )

            if label.startswith("quiet_"):
                assert probes == 0, f"{label}: expected 0 probes, got {probes}"
                assert jumps <= 1, f"{label}: expected <=1 jump, got {jumps}"
            elif label == "index_off":
                assert jumps >= 2, f"{label}: expected >=2 macro jumps, got {jumps}"
                # In Life, settledOff is empty (clean annihilation); in HighLife, a 2x2 block is extracted.
                if high == 1:
                    assert extractions >= 1, f"{label}: expected settledOff extraction in HighLife"
                assert final_active == 0, f"{label}: expected empty final active, got {final_active}"
            elif label == "index_on":
                assert jumps >= 2, f"{label}: expected >=2 macro jumps, got {jumps}"
                assert extractions >= 1, f"{label}: expected settledOn extraction, got {extractions}"
                assert final_active == 0, f"{label}: expected empty final active, got {final_active}"
            elif label.startswith("staggered_"):
                assert jumps >= 3, f"{label}: expected >=3 macro jumps, got {jumps}"
                min_ext = 2 if high == 1 else 1
                assert extractions >= min_ext, f"{label}: expected >={min_ext} extractions, got {extractions}"
                assert final_active == 0, f"{label}: expected empty final active, got {final_active}"
            elif label.startswith("escape_"):
                assert extractions >= 2, f"{label}: expected >=2 extracted fleeing carriers, got {extractions}"
                assert final_carriers >= 2, f"{label}: fleeing carriers re-absorbed"
            runs_checked += 1

        elif tag == "huge":
            label = header[1]
            high = int(header[2])
            ticks = int(header[3])
            probes = int(header[4])
            jumps = int(header[5])
            skipped = int(header[6])
            extractions = int(header[7])
            readout = int(header[8])
            expected_bit = int(header[9])
            final_active = int(header[10])
            final_carriers = int(header[11])

            assert ticks >= 10**40, f"{label}: expected huge horizon, got {ticks}"
            assert skipped >= 10**39, f"{label}: did not macro-skip huge horizon ({skipped})"
            assert readout == expected_bit, f"{label}: readout {readout} != {expected_bit}"
            assert final_active == 0, f"{label}: expected empty final active, got {final_active}"
            assert final_carriers >= 1, f"{label}: expected surviving carriers"
            if label.startswith("huge_quiet"):
                assert probes == 0, f"{label}: expected 0 probes, got {probes}"
            else:
                assert jumps >= 2, f"{label}: expected >=2 macro jumps, got {jumps}"
                if expected_bit == 1 or high == 1:
                    assert extractions >= 1, f"{label}: expected >=1 extraction, got {extractions}"
            huge_checked += 1

        else:
            raise AssertionError(f"Unknown line tag {tag!r}: {line}")

    assert saw_sentinel, "Did not see scheduler_checked sentinel from Lean"
    assert horizon_checked >= 4, f"Too few horizon checks: {horizon_checked}"
    assert runs_checked >= 10, f"Too few finite-horizon runs: {runs_checked}"
    assert huge_checked >= 4, f"Too few huge-horizon runs: {huge_checked}"
    print(
        f"Verified {horizon_checked} directional horizon checks, "
        f"{runs_checked} exact infinite-plane scheduled runs, and "
        f"{huge_checked} huge-horizon (10^50) scheduler runs."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
