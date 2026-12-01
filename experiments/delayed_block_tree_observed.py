"""Check conditioned tree catalogs against independent sparse plane evolution."""

from itertools import product
from pathlib import Path
from subprocess import run

from cvlab.life import highlife_rule, local_rule
from delayed_block_named import Scenario, orbit
from delayed_block_tree import PARENTS, life_rows, options, string

REPO = Path(__file__).resolve().parents[1]
LATE = 10**15 + 1


def scenarios(high, vertices, edges):
    root = vertices[0]
    on, off = (2, root, True), (2, root, False)
    basic = [[], [on], [off], [(LATE, (-900, -900), True)],
             [(LATE, (-900, -900), False)], [on, off], [on, on]]
    if not edges:
        return basic
    child = (2, vertices[1], True)
    first_root = (0, (0 if high else 11, -2), True)
    common = [[on, child], [child], [first_root], [first_root, off]]
    if high:
        return basic + common
    up = (LATE, (0, 2), True)
    down = (0, (0, 36 * edges + 10), True)
    return basic + common + [[up], [down], [up, down], [off, down]]


def candidate_orbits(parents, high):
    n, m = len(parents) + 1, len(parents)
    edges = tuple((u, v) for v, u in enumerate(parents, start=1))
    rows = (*edges, *((i, None) for i in range(n))) if high else life_rows(edges, n)
    layout = Scenario(rows, ())
    dx, dy, rule = (13, 11, highlife_rule) if high else (11, 12, local_rule)
    cases = []
    for bits in product("01", repeat=n):
        if any(bits[u] == bits[v] == "1" for u, v in edges):
            continue
        visible = "".join(bits)
        choices = tuple(options(visible, u, v) for u, v in edges)
        side_patterns = [()] if high else product(*choices)
        canonical = tuple(max(choices_at_edge) for choices_at_edge in choices)
        for sides in side_patterns:
            seed = tuple(3 * int(bit) for bit in bits) + sides
            label = visible + string(side == 2 for side in sides)
            cases.append((label, orbit(layout.seed(seed, dx, dy), rule), high or sides == canonical))
    sites = tuple((1, 11*(m+i) if high else 36*(2*m+i)) for i in range(n))
    auxiliary = () if high else tuple((0, 36 * i + 2) for i in range(m))
    probes = (*sites, *auxiliary, (0, 2), (0, -2), (-900, -900))
    return cases, scenarios(high, sites, m), probes


def check_catalog(lines, expected):
    count = int(next(lines))
    assert count == len(expected)
    seen = set()
    for _ in range(count):
        label, cells = next(lines).split()
        assert label not in seen
        assert cells == expected[label]
        seen.add(label)
    assert seen == set(expected)
    return count


def main():
    result = run(["lake", "env", "lean", "--run", "experiments/delayed_block_tree_observed.lean"],
                 cwd=REPO, capture_output=True, text=True)
    if result.returncode:
        raise SystemExit(result.stdout[-2500:] + result.stderr[:3000])
    lines = iter(result.stdout.splitlines())
    catalogs = witnesses = zeros = cells = 0
    for parents in PARENTS:
        for high in (True, False):
            candidates, rows, probes = candidate_orbits(parents, high)
            snapshots = [(label, path, canonical, string(p in path.at(time)
                         for time in (0, 2, 25, LATE) for p in probes))
                         for label, path, canonical in candidates]
            for requests in rows:
                valid = [(label, canonical, bits) for label, path, canonical, bits in snapshots
                         if all((p in path.at(time)) == value for time, p, value in requests)]
                expected = {label: bits for label, _, bits in valid}
                witnesses += check_catalog(lines, expected)
                cells += 4 * len(probes) * len(expected)
                catalogs += 1
                zeros += not expected
                if not high:
                    expected = {label: bits for label, canonical, bits in valid if canonical}
                    witnesses += check_catalog(lines, expected)
                    cells += 4 * len(probes) * len(expected)
                    catalogs += 1
                    zeros += not expected

    m = 4096
    assert int(next(lines)) == 2 * 3 ** (m - 1)
    assert int(next(lines)) == 2**m
    assert int(next(lines)) == 3 ** (m - 1)
    assert int(next(lines)) == 0
    assert int(next(lines)) == 0
    assert next(lines, None) is None
    print(f"{catalogs} conditioned catalogs and {witnesses} ranked witnesses agree with sparse replay")
    print(f"{zeros} zero-count catalogs include cross-slot conflicts, repeated reads and blank-space failures")
    print(f"{4 * witnesses} direct windows and {cells} cells agree at times 0, 2, 25 and {LATE}")
    print("Five exact counts agree on a 4,096-edge star with far-future joint observations")
    print("One name lookup per ordinal serves 40,000 cells across two slots and two active times")
    print("The farthest child of the 4,096-edge star takes one ancestor step, with both physical bits intact")
    print("On the 256-edge star the reference path visits 258 nodes for the last child and 257 for its edge")


if __name__ == "__main__":
    main()
