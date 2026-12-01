"""Check shared-edge triangle programs with independent sparse Life and HighLife evolution."""

from itertools import product
from pathlib import Path
from subprocess import run

from cvlab.life import highlife_rule, local_rule
from delayed_block_named import Scenario, orbit
from delayed_block_tree import life_rows, options, string

REPO = Path(__file__).resolve().parents[1]
TIMES = (0, 2, 25, 10**15 + 1)


def reference(pages, copies, high):
    n = pages + 2
    arms = tuple(e for v in range(2, n) for e in ((0, v), (v, 1)))
    edges = arms + ((1, 0),) * copies
    m = len(edges)
    rows = (*edges, *((i, None) for i in range(n))) if high else life_rows(edges, n)
    layout = Scenario(rows, ())
    dx, dy, local = (13, 11, highlife_rule) if high else (11, 12, local_rule)
    vertices = tuple((1, 11 * (m + i) if high else 36 * (2 * m + i)) for i in range(n))
    aux = () if high else tuple((0, 36 * i + 2) for i in range(m))
    mirrors = () if high else tuple((0, 36 * (m + i) + 10) for i in range(m))
    probes = (*vertices, *aux, *mirrors, (-900, -900))
    expected = {}
    for selected in map("".join, product("01", repeat=n)):
        if any(selected[u] == selected[v] == "1" for u, v in edges):
            continue
        payloads = [()] if high else product(*(options(selected, u, v) for u, v in edges))
        for payload in payloads:
            label = selected + string(glyph == 2 for glyph in payload)
            seed = tuple(3 * int(bit) for bit in selected) + payload
            path = orbit(layout.seed(seed, dx, dy), local)
            expected[label] = string(pt in path.at(t) for t in TIMES for pt in probes)
    return expected, len(probes)


def repeated_count(pages, copies, full):
    def weight(s, t):
        return 0 if s and t else (2 if full and not (s or t) else 1)

    total = 0
    for s, t in product(range(2), repeat=2):
        current = 1
        for _ in range(pages):
            current = sum(weight(s, middle) * weight(middle, t) * current for middle in range(2))
        for _ in range(copies):
            current *= weight(t, s)
        total += current
    return total


def main():
    result = run(["lake", "env", "lean", "--run", "experiments/delayed_block_book.lean"],
                 cwd=REPO, capture_output=True, text=True)
    if result.returncode:
        raise SystemExit(result.stdout[-2000:] + result.stderr[:3000])
    lines = iter(result.stdout.splitlines())
    families = witnesses = cells = 0
    for pages, copies in product(range(4), range(3)):
        assert tuple(map(int, next(lines).split())) == (pages, copies)
        for high in (True, False):
            expected, width = reference(pages, copies, high)
            count = int(next(lines))
            assert len(expected) == count == repeated_count(pages, copies, full=not high)
            if pages == 2 and copies in (1, 2):
                assert count == (6 if high else (58 if copies == 1 else 108))
            families += 1
            witnesses += count
            cells += count * len(TIMES) * width
            actual = set()
            for _ in range(count):
                label, bits = next(lines).split()
                assert expected.pop(label) == bits
                actual.add(label[:2])
            assert not expected
            assert "10" in actual and "01" in actual
            assert ("11" in actual) == (copies == 0)

    high, life, parallel = (int(next(lines)) for _ in range(3))
    assert high == repeated_count(4096, 1, full=False)
    assert life == repeated_count(4096, 1, full=True)
    assert parallel == repeated_count(4096, 2, full=True)
    assert next(lines, None) is None
    print(f"{families} rule and layout cases, {witnesses} programs and {cells} physical cells agree")
    print("Two triangles have 6 HighLife and 58 Life programs with a shared edge")
    print("Adding a parallel edge leaves 6 HighLife programs and raises the Life count to 108")
    print(f"4,096-page counts match independent composition, with {high.bit_length()}, "
          f"{life.bit_length()} and {parallel.bit_length()} bits")


if __name__ == "__main__":
    main()
