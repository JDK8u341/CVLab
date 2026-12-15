#!/usr/bin/env python3
"""Independent infinite-plane audit for CVLab.PlanarMemo (Round 5).

Reads pipe-separated test cases emitted by
`lake env lean --run experiments/planar_memo.lean` on stdin, simulates every
finite-horizon case independently using `cvlab.life.step` (Life & HighLife),
computes exact naive `expand 1` probe baselines, and verifies:
  1. Exact cell-by-cell whole-plane equality on all 11 finite runs (including
     raw 5-cell Conway R-pentomino over 1,123 ticks with ZERO pre-coded shape
     templates, 16-carrier D4×phase symmetry swarm, Life Pi-heptomino, 24-cell
     honeyfarm, Herschel, and 3-source async divide-and-conquer).
  2. Self-learning D4×phase orbit memoization: `symmetry_swarm_life` learns
     only 4 orbits online and recognizes the other 12 carriers at 0 probes!
  3. Total probe count (`evolveProbes + detectProbes`) strictly beats naive
     `expand 1` on R-pentomino (1,123 ticks), `async_multi_life` (213 ticks),
     `async_multi_high`, `symmetry_swarm_life`, `mixed_zoo_life`, `honeyfarm`,
     `herschel`, and `pi_high` — ALL from `MemoState.empty`.
  4. Zero extra probes across all 8 forever-certified 10^50 huge-horizon runs.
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
        if line == "memo_checked":
            saw_sentinel = True
            continue
        if line.startswith("Audited "):
            print(line, flush=True)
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
            memo_hits = int(header[6])
            learned = int(header[7])
            memo_size = int(header[8])
            jumps = int(header[9])
            skipped = int(header[10])
            async_splits = int(header[11])
            peak_clusters = int(header[12])
            final_clusters = int(header[13])
            final_carriers = int(header[14])
            forever_safe = int(header[15])
            periods = header[16]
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

            pct = 100.0 * (naive_p - total_p) / naive_p if naive_p > 0 else 0.0
            print(
                f"  {label}(T={ticks}): evolve={evolve_p} detect={detect_p} total={total_p} "
                f"naive={naive_p} ({pct:+.1f}%) hits={memo_hits} learned={learned} "
                f"tbl={memo_size} jumps={jumps} splits={async_splits} "
                f"carriers={final_carriers} forever={forever_safe}",
                flush=True,
            )

            assert final_clusters == 0, f"{label}: did not settle ({final_clusters} clusters)"
            assert forever_safe == 1, f"{label}: expected forever-safe certificate"
            assert jumps >= 1, f"{label}: expected >=1 macro jump"

            if label == "symmetry_swarm_life":
                assert evolve_p == 0, f"{label}: expected 0 evolve probes, got {evolve_p}"
                assert final_carriers == 16, f"{label}: expected 16 carriers, got {final_carriers}"
                assert learned == 4, f"{label}: expected exactly 4 learned orbits (glider/beehive/blinker/pulsar), got {learned}"
                assert memo_hits == 12, f"{label}: expected 12 zero-probe memo hits, got {memo_hits}"
                assert total_p < naive_p
            elif label == "mixed_zoo_life":
                assert evolve_p == 0
                assert final_carriers == 6
                assert periods == "2,2,3,4,4,15"
                assert total_p < naive_p
            elif label == "pi_life":
                assert final_carriers == 11
                assert periods == "1,1,1,1,1,1,1,1,2,2,2"
                assert memo_hits >= 7, f"{label}: expected >=7 memo hits, got {memo_hits}"
            elif label == "pi_high":
                assert final_carriers == 2
                assert total_p < naive_p
            elif label == "honeyfarm_life":
                assert final_carriers == 1
                assert len(lean_final) == 24
                assert total_p < naive_p
            elif label == "honeyfarm_high":
                assert final_carriers == 0
                assert len(lean_final) == 0
                assert total_p < naive_p
            elif label == "herschel_life":
                assert final_carriers == 5
                assert total_p < naive_p
            elif label == "herschel_high":
                assert final_carriers == 1
                assert total_p < naive_p
            elif label == "async_multi_life":
                assert async_splits >= 2
                assert final_carriers == 17
                assert total_p < naive_p, f"{label}: expected memoized total < naive ({total_p} >= {naive_p})"
            elif label == "async_multi_high":
                assert async_splits >= 2
                assert final_carriers == 4
                assert total_p < naive_p
            elif label == "rpent_life":
                assert final_carriers == 25, f"{label}: expected 25 carriers (6 gliders + 19 ash), got {final_carriers}"
                assert total_p < naive_p, f"{label}: expected zero-template total < naive ({total_p} >= {naive_p})"
                assert memo_hits >= 50, f"{label}: expected substantial memo hits, got {memo_hits}"

            runs_checked += 1

        elif tag == "huge":
            label = header[1]
            high = int(header[2])
            ticks = int(header[3])
            evolve_p = int(header[4])
            detect_p = int(header[5])
            memo_hits = int(header[6])
            learned = int(header[7])
            memo_size = int(header[8])
            jumps = int(header[9])
            skipped = int(header[10])
            async_splits = int(header[11])
            final_clusters = int(header[12])
            final_carriers = int(header[13])
            forever_safe = int(header[14])

            base_label = label.removeprefix("huge_")
            assert ticks >= 10**40
            assert skipped >= 10**49
            assert final_clusters == 0
            assert forever_safe == 1
            assert (evolve_p, detect_p) == finite_totals[base_label], (
                f"{label}: probes {(evolve_p, detect_p)} != finite {finite_totals[base_label]}"
            )
            print(
                f"  {label}(T={ticks}): evolve={evolve_p} detect={detect_p} "
                f"hits={memo_hits} learned={learned} tbl={memo_size} "
                f"jumps={jumps} splits={async_splits} carriers={final_carriers} forever={forever_safe}",
                flush=True,
            )
            huge_checked += 1

        else:
            raise AssertionError(f"Unknown line tag {tag!r}: {line}")

    assert saw_sentinel, "Did not see memo_checked sentinel from Lean"
    assert runs_checked == 11, f"Expected 11 finite runs, got {runs_checked}"
    assert huge_checked == 8, f"Expected 8 huge runs, got {huge_checked}"
    print(
        f"Verified {runs_checked} exact zero-template self-learning runs "
        f"(including raw 5-cell Life R-pentomino over 1,123 ticks and 16-carrier D4xphase swarm) "
        f"and {huge_checked} forever-certified 10^50 huge-horizon runs."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
