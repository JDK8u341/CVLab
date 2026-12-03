"""Check bag compilation and decoded windows on independently numbered input graphs."""

from itertools import product
from pathlib import Path
from subprocess import run

from cvlab.life import highlife_rule, local_rule
from delayed_block_named import Scenario, orbit
from delayed_block_tree import life_rows, options, string

REPO = Path(__file__).resolve().parents[1]
TIMES = (0, 2, 25, 10**15 + 1)
EDGES = ((2, 0), (0, 3), (3, 1), (1, 0), (3, 2), (0, 3))


def observations(high, sites):
    a, b, lone = (2, sites[3], True), (2, sites[0], True), (2, sites[4], True)
    common = [[], [a], [b], [a, b], [lone], [(TIMES[-1], (-900, -900), True)]]
    if high:
        return common
    up = (TIMES[-1], (0, 36 * 5 + 2), True)
    down = (0, (0, 36 * (6 + 5) + 10), True)
    other = (0, (0, 36 * (6 + 1) + 10), True)
    return common + [[up], [down], [up, down], [up, other], [up, other, lone]]


def reference(high):
    n, m = 5, len(EDGES)
    rows = (*EDGES, *((i, None) for i in range(n))) if high else life_rows(EDGES, n)
    layout = Scenario(rows, ())
    dx, dy, rule = (13, 11, highlife_rule) if high else (11, 12, local_rule)
    vertices = tuple((1, 11 * (m + i) if high else 36 * (2 * m + i)) for i in range(n))
    aux = () if high else tuple((0, 36 * i + 2) for i in range(m))
    mirrors = () if high else tuple((0, 36 * (m + i) + 10) for i in range(m))
    probes = (*vertices, *aux, *mirrors, (-900, -900))
    cases = {}
    for labels in map("".join, product("01", repeat=n)):
        if any(labels[u] == labels[v] == "1" for u, v in EDGES):
            continue
        tickets = [()] if high else product(*(options(labels, u, v) for u, v in EDGES))
        for payload in tickets:
            name = labels + string(glyph == 2 for glyph in payload)
            seed = tuple(3 * int(bit) for bit in labels) + payload
            history = orbit(layout.seed(seed, dx, dy), rule)
            cases[name] = (history, string(p in history.at(t) for t in TIMES for p in probes))
    return cases, observations(high, vertices), len(probes)


def main():
    result = run(["lake", "env", "lean", "--run", "experiments/delayed_block_input_graph.lean"],
                 cwd=REPO, capture_output=True, text=True)
    if result.returncode:
        raise SystemExit(result.stdout[-2200:] + result.stderr[:3000])
    rows = iter(result.stdout.splitlines())
    catalogs = empty = witnesses = cells = 0
    for high in (True, False):
        cases, selections, width = reference(high)
        assert len(cases) == (12 if high else 216)
        for requested in selections:
            expected = {label: bits for label, (history, bits) in cases.items()
                        if all((p in history.at(t)) == bit for t, p, bit in requested)}
            count = int(next(rows))
            assert count == len(expected)
            catalogs += 1
            empty += count == 0
            witnesses += count
            cells += count * len(TIMES) * width
            for _ in range(count):
                label, bits = next(rows).split()
                assert expected.pop(label) == bits
            assert not expected
    assert int(next(rows)) == 5**512 and int(next(rows)) == 0
    assert next(rows, None) is None
    assert "16384 candidate decompositions, 528 accepted by both compilers" in result.stderr
    assert "512 pages, depths 17 and 519" in result.stderr
    print("Rejected a merged isolated vertex, merged parallel edges, and wrong edge orientation")
    print("Both compilers rejected six malformed decompositions and agreed on ordinals for nested bags")
    print("16,384 candidates agree with an independent tree-path check, including 528 accepted")
    print("Swapping two hidden binders preserves capacity but exchanges the ordinal-one witness")
    print(f"{catalogs} direct-window catalogs ({empty} empty), {witnesses} witnesses, and {cells} cells agree")
    print("The balanced 512-page expression has depth 17, down from 519, with counts 5^512 and zero")
    print("The last legal ordinal answers 12,288 probes using two cached auxiliary names")


if __name__ == "__main__":
    main()
