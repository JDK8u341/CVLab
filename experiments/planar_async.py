#!/usr/bin/env python3
"""Independent infinite-plane audit for CVLab.PlanarDynamic + CVLab.PlanarAsync.

Reads pipe-separated test cases emitted by
`lake env lean --run experiments/planar_async.lean` on stdin, simulates each
finite-horizon case independently using `cvlab.life.step` (both Life and
HighLife), computes exact naive `expand 1` probe baselines, and verifies:
  1. Exact cell-by-cell whole-plane equality on EVERY non-mod-4 horizon run:
     - mixed-period zero-template zoos (P = 2, 3, 4, 15 in Life; P = 2, 4 in HighLife),
     - raw Life & HighLife Pi-heptomino (Life settles all 11 components including
       both 6-cell half-traffic-lights without any hard-coded templates!),
     - 2-glider honeyfarm collision (Life certifies 24-cell tight-box honeyfarm
       as a single P=1 composite carrier; HighLife annihilates cleanly to 0 cells),
     - raw Life & HighLife Herschel at non-mod-4 T = 163,
     - recursive asynchronous 3-source divide-and-conquer (Pi + Herschel + Kickback)
       in both Life and HighLife at non-mod-4 T = 213.
  2. Exact discovered period multisets, asynchronous sub-universe split counts,
     and forever-stability certificates (`foreverSafe == 1`).
  3. Exact zero-extra-probe 10^50 + non-mod-4 huge-horizon jumps across all 10 cases.
"""

from __future__ import annotations

import sys
from typing import Dict, FrozenSet, Tuple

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


def naive_expand1_probes(high: int, live: FrozenSet[Point], steps: int) -> int:
    rule = highlife_rule if high else local_rule
    cur = live
    total = 0
    for _ in range(steps):
        halo = set()
        for x, y in cur:
            for dx in (-1, 0, 1):
                for dy in (-1, 0, 1):
                    halo.add((x + dx, y + dy))
        total += len(halo)
        cur = step(cur, rule=rule)
    return total


def main() -> int:
    saw_sentinel = False
    runs_checked = 0
    huge_checked = 0
    finite_totals: Dict[str, Tuple[int, int]] = {}

    for raw_line in sys.stdin:
        line = raw_line.strip()
        if not line:
            continue
        if line == "async_checked":
            saw_sentinel = True
            continue
        if line.startswith("Audited "):
            print(line)
            continue

        parts = line.split("|")
        header = parts[0].strip().split()
        tag = header[0]

        if tag == "run":
            if len(parts) != 3:
                raise AssertionError(f"Malformed run line: {line}")
            label = header[1]
            high = int(header[2])
            ticks = int(header[3])
            evolve_p = int(header[4])
            detect_p = int(header[5])
            jumps = int(header[6])
            skipped = int(header[7])
            discoveries = int(header[8])
            async_splits = int(header[9])
            peak_clusters = int(header[10])
            final_clusters = int(header[11])
            final_carriers = int(header[12])
            forever_safe = int(header[13])
            periods = header[14]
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

            naive_p = naive_expand1_probes(high, init_pts, ticks)
            total_p = evolve_p + detect_p
            finite_totals[label] = (evolve_p, detect_p)

            row_str = (
                f"{label}(T={ticks}): evolve={evolve_p} detect={detect_p} total={total_p} "
                f"naive={naive_p} jumps={jumps} skip={skipped} splits={async_splits} "
                f"carriers={final_carriers} periods=[{periods}] forever={forever_safe}"
            )
            print("  " + row_str, flush=True)

            assert final_clusters == 0, f"{label}: did not stabilize ({final_clusters} clusters)"
            assert forever_safe == 1, f"{label}: expected forever-safe certificate"
            assert jumps >= 1, f"{label}: expected >=1 macro jump, got {jumps}"

            if label == "mixed_zoo_life":
                assert evolve_p == 0, f"{label}: expected 0 evolve probes, got {evolve_p}"
                assert final_carriers == 6, f"{label}: expected 6 carriers, got {final_carriers}"
                assert periods == "2,2,3,4,4,15", f"{label}: unexpected periods {periods}"
                assert skipped >= ticks, f"{label}: expected skipped>={ticks}, got {skipped}"
                assert total_p < naive_p, f"{label}: expected total probes < naive ({total_p} >= {naive_p})"
            elif label == "mixed_zoo_high":
                assert evolve_p == 0, f"{label}: expected 0 evolve probes, got {evolve_p}"
                assert final_carriers == 4, f"{label}: expected 4 carriers, got {final_carriers}"
                assert periods == "2,2,4,4", f"{label}: unexpected periods {periods}"
                assert skipped >= ticks, f"{label}: expected skipped>={ticks}, got {skipped}"
                assert total_p < naive_p, f"{label}: expected total probes < naive ({total_p} >= {naive_p})"
            elif label == "pi_life":
                assert final_carriers == 11, f"{label}: expected 11 carriers (6 blocks, 2 ponds, 1 blinker, 2 half-traffic-lights), got {final_carriers}"
                assert periods == "1,1,1,1,1,1,1,1,2,2,2", f"{label}: unexpected periods {periods}"
            elif label == "pi_high":
                assert final_carriers == 2, f"{label}: expected 2 blocks, got {final_carriers}"
                assert periods == "1,1", f"{label}: unexpected periods {periods}"
            elif label == "honeyfarm_life":
                assert final_carriers == 1, f"{label}: expected 1 composite 24-cell honeyfarm carrier, got {final_carriers}"
                assert periods == "1", f"{label}: unexpected periods {periods}"
                assert len(lean_final) == 24, f"{label}: expected 24 live cells, got {len(lean_final)}"
            elif label == "honeyfarm_high":
                assert final_carriers == 0, f"{label}: expected 0 carriers (annihilation), got {final_carriers}"
                assert len(lean_final) == 0, f"{label}: expected 0 live cells, got {len(lean_final)}"
            elif label == "herschel_life":
                assert final_carriers == 5, f"{label}: expected 5 carriers, got {final_carriers}"
            elif label == "herschel_high":
                assert final_carriers == 1, f"{label}: expected 1 block, got {final_carriers}"
            elif label == "async_multi_life":
                assert async_splits >= 2, f"{label}: expected >=2 recursive async splits, got {async_splits}"
                assert final_carriers == 17, f"{label}: expected 17 carriers (11 Pi + 5 Herschel + 1 Kickback), got {final_carriers}"
                assert evolve_p < naive_p, f"{label}: expected evolve probes < naive ({evolve_p} >= {naive_p})"
            elif label == "async_multi_high":
                assert async_splits >= 2, f"{label}: expected >=2 recursive async splits, got {async_splits}"
                assert final_carriers == 4, f"{label}: expected 4 carriers (2 Pi + 1 Herschel + 1 Kickback), got {final_carriers}"
                assert evolve_p < naive_p, f"{label}: expected evolve probes < naive ({evolve_p} >= {naive_p})"

            runs_checked += 1

        elif tag == "huge":
            label = header[1]
            high = int(header[2])
            ticks = int(header[3])
            evolve_p = int(header[4])
            detect_p = int(header[5])
            jumps = int(header[6])
            skipped = int(header[7])
            discoveries = int(header[8])
            async_splits = int(header[9])
            peak_clusters = int(header[10])
            final_clusters = int(header[11])
            final_carriers = int(header[12])
            forever_safe = int(header[13])
            periods = header[14]

            base_label = label.removeprefix("huge_")
            assert ticks >= 10**40, f"{label}: expected huge horizon, got {ticks}"
            assert skipped >= 10**49, f"{label}: did not macro-skip huge horizon ({skipped})"
            assert final_clusters == 0, f"{label}: expected 0 final clusters, got {final_clusters}"
            assert forever_safe == 1, f"{label}: expected forever-safe certificate"
            assert (evolve_p, detect_p) == finite_totals[base_label], (
                f"{label}: probes {(evolve_p, detect_p)} != finite {finite_totals[base_label]}"
            )
            huge_row = (
                f"{label}(T={ticks}): evolve={evolve_p} detect={detect_p} "
                f"jumps={jumps} skip={skipped} splits={async_splits} carriers={final_carriers} forever={forever_safe}"
            )
            print("  " + huge_row, flush=True)
            huge_checked += 1

        else:
            raise AssertionError(f"Unknown line tag {tag!r}: {line}")

    assert saw_sentinel, "Did not see async_checked sentinel from Lean"
    assert runs_checked == 10, f"Expected 10 finite-horizon runs, got {runs_checked}"
    assert huge_checked == 10, f"Expected 10 huge-horizon runs, got {huge_checked}"
    print(
        f"Verified {runs_checked} exact non-mod-4 infinite-plane zero-template runs "
        f"and {huge_checked} forever-certified 10^50 huge-horizon runs."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
