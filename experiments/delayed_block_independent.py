"""Cross-check physical graph encodings and path ranks with Python references."""

from itertools import product
from pathlib import Path
from subprocess import run

from cvlab.life import highlife_rule
from delayed_block_named import GLYPHS, Scenario, orbit

REPO = Path(__file__).resolve().parents[1]
GRAPHS = (
    (0, ()), (4, ()), (5, ((0, 1), (1, 2), (2, 0))),
    (5, ((0, 1), (2, 0), (0, 3), (4, 0))),
    (4, ((1, 1), (0, 3), (3, 0), (0, 3))),
    (5, ((0, 1), (1, 2), (2, 3), (3, 4), (4, 0))),
)
TIMES = (0, 2, 23, 39, 10**15 + 1)


def bits(values) -> str:
    return "".join("1" if value else "0" for value in values)


def capacity(n: int) -> int:
    a, b = 1, 1
    for _ in range(n):
        a, b = a + b, a
    return a


def main() -> None:
    result = run(["lake", "env", "lean", "--run", "experiments/delayed_block_independent.lean"],
                 cwd=REPO, capture_output=True, text=True)
    if result.returncode:
        raise SystemExit(result.stdout + result.stderr)
    lines = iter(result.stdout.splitlines())
    checked = accepted = windows = cells = ranks = 0
    for n, edges in GRAPHS:
        rows = (*edges, *((i, None) for i in range(n)))
        scenario = Scenario(rows, ())
        sites = list(product(range(-5, 19), range(-5, len(rows) * 11 + 7)))
        reps = [(1, (len(edges) + i) * 11) for i in range(n)]
        for mask in range(2**n):
            reads = next(lines)
            chosen = tuple(bool(mask & (1 << i)) for i in range(n))
            compatible = all(not (chosen[a] and chosen[b]) for a, b in edges)
            checked += 1
            if not compatible:
                assert reads == "none", (n, edges, mask)
                continue
            accepted += 1
            replay = orbit(scenario.seed(tuple(3 * value for value in chosen), 13, 11), highlife_rule)
            at_two = replay.at(2)
            assert reads == bits(chosen) == bits(p in at_two for p in reps)
            for time in TIMES:
                state = replay.at(time)
                assert next(lines) == bits(p in state for p in sites), (n, edges, mask, time)
                windows += 1
                cells += len(sites)

    for n in range(11):
        words = ["".join(word) for word in product("01", repeat=n) if "11" not in "".join(word)]
        assert int(next(lines)) == len(words) == capacity(n)
        optimum = next(lines)
        assert optimum == ("10" * n)[:n]
        assert optimum.count("1") == max(w.count("1") for w in words) == (n + 1) // 2
        for rank, word in enumerate(words):
            assert next(lines) == f"{rank}:{word}", (n, rank, word)
            ranks += 1

    width = int(next(lines))
    assert width == (capacity(1000) - 1).bit_length()
    assert next(lines) == "00000000"
    assert next(lines) == "10101010"
    assert next(lines, None) is None
    print(f"{checked} graph assignments, {accepted} accepted, {windows} windows and {cells} cells agree")
    print(f"{ranks} path ranks agree exactly. The 1,000-name path needs {width} fixed bits.")


if __name__ == "__main__":
    main()
