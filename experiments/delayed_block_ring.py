"""Check rooted ring programs with independent sparse Life and HighLife evolution."""

from itertools import product
from pathlib import Path
from subprocess import run

from cvlab.life import highlife_rule, local_rule
from delayed_block_named import Scenario, orbit
from delayed_block_tree import life_rows, options, string

REPO = Path(__file__).resolve().parents[1]
LATE = 10**15 + 1
TIMES = (0, 2, 25, LATE)


def observation_sets(high, vertices):
    m = len(vertices)
    first, last = (2, vertices[0], True), (2, vertices[-1], True)
    common = [[], [first], [last], [first, last],
              [(LATE, (-900, -900), True)], [first, (2, vertices[0], False)]]
    if high:
        return common
    up = (LATE, (0, 36 * (m - 1) + 2), True)
    down = (0, (0, 36 * (m + m - 1) + 10), True)
    return common + [[up], [down], [up, down], [first, up]]


def ring_reference(m, high):
    edges = tuple((i, (i + 1) % m) for i in range(m))
    rows = (*edges, *((i, None) for i in range(m))) if high else life_rows(edges, m)
    layout = Scenario(rows, ())
    dx, dy, local = (13, 11, highlife_rule) if high else (11, 12, local_rule)
    vertices = tuple((1, 11 * (m + i) if high else 36 * (2 * m + i)) for i in range(m))
    aux = () if high else tuple((0, 36 * i + 2) for i in range(m))
    mirror = () if high else tuple((0, 36 * (m + i) + 10) for i in range(m))
    probes = (*vertices, *aux, *mirror, (-900, -900))
    candidates = {}
    for selected in map("".join, product("01", repeat=m)):
        if any(selected[u] == selected[v] == "1" for u, v in edges):
            continue
        payloads = [()] if high else product(*(options(selected, u, v) for u, v in edges))
        for payload in payloads:
            name = selected + string(glyph == 2 for glyph in payload)
            seed = tuple(3 * int(bit) for bit in selected) + payload
            path = orbit(layout.seed(seed, dx, dy), local)
            reads = string(pt in path.at(t) for t in TIMES for pt in probes)
            candidates[name] = (path, reads)
    return candidates, observation_sets(high, vertices), probes


def trace_recurrence(m, full):
    # For A = [[a,1],[1,0]], A² = aA + I.
    a = 2 if full else 1
    previous, current = 2, a
    for _ in range(m):
        previous, current = current, a * current + previous
    return previous


def main():
    result = run(["lake", "env", "lean", "--run", "experiments/delayed_block_ring.lean"],
                 cwd=REPO, capture_output=True, text=True)
    if result.returncode:
        raise SystemExit(result.stdout[-2000:] + result.stderr[:3500])
    lines = iter(result.stdout.splitlines())
    catalogs = zero = witnesses = cells = 0
    for m in range(1, 7):
        for high in (True, False):
            candidates, requests_list, probes = ring_reference(m, high)
            assert len(candidates) == trace_recurrence(m, full=not high)
            for requests in requests_list:
                expected = {label: reads for label, (path, reads) in candidates.items()
                            if all((pt in path.at(t)) == bit for t, pt, bit in requests)}
                count = int(next(lines))
                assert count == len(expected)
                catalogs += 1
                zero += count == 0
                witnesses += count
                cells += count * len(TIMES) * len(probes)
                for _ in range(count):
                    label, reads = next(lines).split()
                    assert expected.pop(label) == reads
                assert not expected
    high_large, life_large = (int(next(lines)) for _ in range(2))
    assert high_large == trace_recurrence(4096, full=False)
    assert life_large == trace_recurrence(4096, full=True)
    assert next(lines, None) is None
    print(f"{catalogs} ring catalogs, including {zero} empty ones")
    print(f"{witnesses} round-tripped programs and {cells} cells match independent sparse replay")
    print(f"4,096-edge counts agree with an independent recurrence, using "
          f"{high_large.bit_length()} and {life_large.bit_length()} bits")
    print("The last auxiliary choice on a 1,024-edge ring agrees after full unranking")


if __name__ == "__main__":
    main()
