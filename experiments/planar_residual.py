"""Independent infinite-plane audit for CVLab.PlanarResidual and PlanarIndexRepair.

Reads Lean-emitted collision repair, half-plane collar stitching, and sparse
superposition runs from stdin and verifies every final configuration cell-by-cell
against independent Life / HighLife infinite-plane evolution from `cvlab.life`.
"""

import sys
from cvlab.life import highlife_rule, local_rule, step


def parse_points(raw: str) -> set[tuple[int, int]]:
    raw = raw.strip()
    if not raw:
        return set()
    pts: set[tuple[int, int]] = set()
    for token in raw.split(";"):
        x_s, y_s = token.split(",")
        pts.add((int(x_s), int(y_s)))
    return pts


def evolve_plane(cells: set[tuple[int, int]], steps: int, high: bool) -> set[tuple[int, int]]:
    rule = highlife_rule if high else local_rule
    cur = frozenset(cells)
    for _ in range(steps):
        cur = step(cur, rule=rule)
    return set(cur)


def main() -> None:
    collision_rows = []
    stitch_rows = []
    compose_rows = []
    saw_end = False

    for line in sys.stdin:
        line = line.strip()
        if not line:
            continue
        if line == "residual_checked":
            saw_end = True
            continue
        if line.startswith("collision "):
            header, init_s, final_s = line.split("|")
            parts = header.strip().split()
            high = bool(int(parts[1]))
            on = bool(int(parts[2]))
            d0 = int(parts[3])
            probes = int(parts[4])
            peak = int(parts[5])
            final_diff = int(parts[6])
            init_pts = parse_points(init_s)
            lean_final = parse_points(final_s)
            ref_final = evolve_plane(init_pts, 26, high)
            assert lean_final == ref_final, (
                f"Collision repair mismatch high={high} on={on}: "
                f"symdiff={lean_final ^ ref_final}"
            )
            assert final_diff == 0
            assert ((0, 10) in ref_final) == on
            collision_rows.append((high, on, d0, probes, peak))
        elif line.startswith("stitch "):
            header, init_s, final_s = line.split("|")
            parts = header.strip().split()
            label = parts[1]
            high = bool(int(parts[2]))
            steps = int(parts[3])
            ports = int(parts[4])
            defs = int(parts[5])
            probes = int(parts[6])
            final_diff = int(parts[7])
            init_pts = parse_points(init_s)
            lean_final = parse_points(final_s)
            ref_final = evolve_plane(init_pts, steps, high)
            assert lean_final == ref_final, (
                f"Half-plane stitch mismatch {label} high={high}: "
                f"symdiff={lean_final ^ ref_final}"
            )
            if label == "quiet_seam":
                assert ports == 0 and defs == 0 and probes == 0 and final_diff == 0
            stitch_rows.append((label, high, steps, ports, defs, probes, final_diff))
        elif line.startswith("compose "):
            header, init_s, final_s = line.split("|")
            parts = header.strip().split()
            label = parts[1]
            high = bool(int(parts[2]))
            steps = int(parts[3])
            overlaps = int(parts[4])
            defs = int(parts[5])
            probes = int(parts[6])
            final_diff = int(parts[7])
            init_pts = parse_points(init_s)
            lean_final = parse_points(final_s)
            ref_final = evolve_plane(init_pts, steps, high)
            assert lean_final == ref_final, (
                f"Superposition mismatch {label} high={high}: "
                f"symdiff={lean_final ^ ref_final}"
            )
            if label == "quiet_superpose":
                assert overlaps == 0 and defs == 0 and probes == 0 and final_diff == 0
            compose_rows.append((label, high, steps, overlaps, defs, probes, final_diff))

    assert saw_end and len(collision_rows) == 4 and len(stitch_rows) == 4 and len(compose_rows) == 4
    print("PlanarResidual audit passed (all 12 infinite-plane runs exact):")
    for high, on, d0, probes, peak in collision_rows:
        rname = "HighLife" if high else "Life"
        print(f"  collision [{rname}, on={int(on)}]: initDefects={d0}, totalProbes={probes}, peakResidual={peak}, finalResidual=0")
    for label, high, steps, ports, defs, probes, fdiff in stitch_rows:
        rname = "HighLife" if high else "Life"
        print(f"  stitch [{label}, {rname}, steps={steps}]: ports={ports}, defects={defs}, probes={probes}, finalResidual={fdiff}")
    for label, high, steps, overlaps, defs, probes, fdiff in compose_rows:
        rname = "HighLife" if high else "Life"
        print(f"  compose [{label}, {rname}, steps={steps}]: overlap={overlaps}, defects={defs}, probes={probes}, finalResidual={fdiff}")


if __name__ == "__main__":
    main()
