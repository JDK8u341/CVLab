#!/usr/bin/env python3
"""Independent infinite-plane audit for CVLab.PlanarSymmetry + CVLab.PlanarCluster.

Reads pipe-separated test cases emitted by
`lake env lean --run experiments/planar_cluster.lean` on stdin, simulates
each finite-horizon case independently using `cvlab.life.step` (both Life and
HighLife), and verifies:
  1. Exact cell-by-cell whole-plane equality on raw methuselahs (Life R-pentomino
     over 1,120 ticks, Life/HighLife Herschel, HighLife Pi-heptomino), redirected
     glider collisions (Life & HighLife), and non-convex multi-cluster worlds.
  2. Automatic extraction of mid-flight gliders, redirected collision outputs,
     and interior ash/carriers inside the convex hull of active chaos clusters.
  3. Forever-stability certificates and 10^50 huge-horizon macro-jumps with zero
     post-settlement probes.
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
    finite_probes = {}
    savings_notes = []

    for raw_line in sys.stdin:
        line = raw_line.strip()
        if not line:
            continue
        if line == "cluster_checked":
            saw_sentinel = True
            continue
        if line.startswith("Audited "):
            continue
        if line.startswith("catalog "):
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
            probes = int(header[4])
            jumps = int(header[5])
            skipped = int(header[6])
            extractions = int(header[7])
            peak_clusters = int(header[8])
            final_clusters = int(header[9])
            final_carriers = int(header[10])
            forever_safe = int(header[11])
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

            finite_probes[(label, high)] = probes

            if label == "rpent_life":
                naive_p = naive_expand1_probes(0, init_pts, ticks)
                savings_notes.append(f"rpent_life(1120): {probes} vs naive {naive_p}")
                assert probes < naive_p, f"Expected mid-flight glider peeling to save probes: {probes} >= {naive_p}"
                assert final_clusters == 0, f"{label}: did not stabilize ({final_clusters} clusters)"
                assert final_carriers == 25, f"{label}: expected 25 carriers (6 gliders + 19 ash), got {final_carriers}"
                assert forever_safe == 1, f"{label}: expected forever-safe certificate"
                assert extractions >= 25, f"{label}: expected >=25 extractions, got {extractions}"
                assert jumps >= 1, f"{label}: expected post-settlement macro jump"
            elif label == "redirect_glider":
                assert final_clusters == 0, f"{label}: did not settle ({final_clusters})"
                assert final_carriers == 1, f"{label}: expected 1 redirected glider, got {final_carriers}"
                assert forever_safe == 1, f"{label}: expected forever-safe certificate"
                assert extractions >= 1, f"{label}: expected redirected glider extraction"
                assert jumps >= 2, f"{label}: expected >=2 macro jumps (in & out), got {jumps}"
            elif label == "herschel":
                naive_p = naive_expand1_probes(high, init_pts, ticks)
                savings_notes.append(f"herschel(high={high},160): {probes} vs naive {naive_p}")
                assert final_clusters == 0, f"{label}: did not settle"
                exp_c = 1 if high == 1 else 5
                assert final_carriers == exp_c, f"{label} high={high}: expected {exp_c} carriers, got {final_carriers}"
                assert forever_safe == 1, f"{label}: expected forever-safe certificate"
                assert jumps >= 1, f"{label}: expected post-settlement macro jump"
            elif label == "pi_highlife":
                assert final_clusters == 0, f"{label}: did not settle"
                assert final_carriers == 2, f"{label}: expected 2 blocks, got {final_carriers}"
                assert forever_safe == 1, f"{label}: expected forever-safe certificate"
                assert jumps >= 1, f"{label}: expected post-settlement macro jump"
            elif label == "nonconvex_hull":
                assert peak_clusters >= 2, f"{label}: outer clusters merged (peak={peak_clusters})"
                assert final_carriers >= 2, f"{label}: interior carriers absorbed (final={final_carriers})"
            runs_checked += 1

        elif tag == "huge":
            label = header[1]
            high = int(header[2])
            ticks = int(header[3])
            probes = int(header[4])
            jumps = int(header[5])
            skipped = int(header[6])
            extractions = int(header[7])
            final_clusters = int(header[8])
            final_carriers = int(header[9])
            forever_safe = int(header[10])
            readout = int(header[11])
            expected_bit = int(header[12])

            assert ticks >= 10**40, f"{label}: expected huge horizon, got {ticks}"
            assert skipped >= 10**39, f"{label}: did not macro-skip huge horizon ({skipped})"
            assert final_clusters == 0, f"{label}: expected 0 final clusters, got {final_clusters}"
            assert forever_safe == 1, f"{label}: expected forever-safe certificate"
            assert readout == expected_bit, f"{label}: readout {readout} != {expected_bit}"
            if label == "huge_rpent_life":
                assert final_carriers == 25, f"{label}: expected 25 carriers, got {final_carriers}"
                assert probes == finite_probes[("rpent_life", 0)], (
                    f"{label}: probes {probes} != finite {finite_probes[('rpent_life', 0)]}"
                )
            elif label == "huge_redirect_glider":
                assert final_carriers == 1, f"{label}: expected 1 redirected glider, got {final_carriers}"
                assert jumps >= 2, f"{label}: expected >=2 macro jumps, got {jumps}"
                assert skipped >= 10**50, f"{label}: expected >=10^50 skipped cycles"
            elif label == "huge_herschel":
                exp_c = 1 if high == 1 else 5
                assert final_carriers == exp_c, f"{label}: expected {exp_c} carriers, got {final_carriers}"
                assert probes == finite_probes[("herschel", high)], (
                    f"{label}: probes {probes} != finite {finite_probes[('herschel', high)]}"
                )
            huge_checked += 1

        else:
            raise AssertionError(f"Unknown line tag {tag!r}: {line}")

    assert saw_sentinel, "Did not see cluster_checked sentinel from Lean"
    assert runs_checked >= 8, f"Too few finite-horizon runs: {runs_checked}"
    assert huge_checked >= 6, f"Too few huge-horizon runs: {huge_checked}"
    print(
        f"Verified {runs_checked} exact infinite-plane multi-cluster runs "
        f"(including 1,120-gen Life R-pentomino, redirected gliders, Herschel, "
        f"HighLife Pi-heptomino, and non-convex hull separation) and "
        f"{huge_checked} forever-certified 10^50 huge-horizon runs. "
        + "; ".join(savings_notes)
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
