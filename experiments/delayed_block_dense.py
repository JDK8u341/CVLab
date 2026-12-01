"""Validate the denser edge grammar against independent sparse plane evolution."""

from collections.abc import Iterable
from itertools import product
from pathlib import Path
from subprocess import run

from cvlab.life import Pattern, Rule, highlife_rule, local_rule, step

REPO = Path(__file__).resolve().parents[1]
LOW: Pattern = frozenset((x, -2) for x in range(3))
UP: Pattern = frozenset((x, 2) for x in range(4))
TILES = (frozenset(), LOW, UP, LOW | UP)
PATCHES = (
    ((3, 1, 2, 0), (2, 1, 3, 0), (1, 3, 2, 0)),
    ((3, 3),), ((2, 3),), ((3,), (1,)), (),
    ((3, 0, 3), (0, 3, 0)), ((3, 3),),
)
TIMES = 45


def translate(cells: Pattern, dx: int, dy: int) -> Pattern:
    return frozenset((x + dx, y + dy) for x, y in cells)


def bits(values: Iterable[bool]) -> str:
    return "".join("1" if bit else "0" for bit in values)


def frames(rule: Rule) -> list[tuple[Pattern, ...]]:
    history = [TILES]
    for _ in range(TIMES):
        history.append(tuple(step(tile, rule=rule) for tile in history[-1]))
    return history


def first_disagreement(
    rule: Rule, history: list[tuple[Pattern, ...]], tiles: list[tuple[int, int, int]],
) -> int | None:
    def independent(t: int) -> Pattern:
        return frozenset().union(*(translate(history[t][tile], x, y) for tile, x, y in tiles))

    total = independent(0)
    for t in range(1, TIMES):
        total = step(total, rule=rule)
        if total != independent(t):
            return t
    return None


def main() -> None:
    result = run(["lake", "env", "lean", "--run", "experiments/delayed_block_dense.lean"],
                 cwd=REPO, capture_output=True, text=True)
    if result.returncode:
        raise SystemExit(result.stdout + result.stderr)
    expected = []
    windows = 0
    reads = 0
    for rule, dx, dy in ((local_rule, 11, 12), (highlife_rule, 13, 11)):
        history = frames(rule)
        for sx, sy in ((dx, 0), (0, dy)):
            pairs = [first_disagreement(rule, history, [(a, 0, 0), (b, sx, sy)])
                     for a, b in product(range(4), repeat=2)]
            expected.append(bits(value is None for value in pairs))
        sites = list(product(range(-5, 3 * dx + 4), range(-5, 2 * dy + 7)))
        for patch in PATCHES:
            tiles = [(value, i * dx, j * dy)
                     for j, row in enumerate(patch) for i, value in enumerate(row)]
            accepted = first_disagreement(rule, history, tiles) is None
            expected.append("accepted" if accepted else "rejected")
            if accepted:
                state = frozenset().union(*(translate(TILES[tile], x, y) for tile, x, y in tiles))
                for _ in range(TIMES):
                    expected.append(bits(p in state for p in sites))
                    state = step(state, rule=rule)
                windows += TIMES
                reads += TIMES * len(sites)
    assert result.stdout.splitlines() == expected
    print(f"64 pair decisions, 14 admission decisions, {windows} windows and {reads} cell reads agree")


if __name__ == "__main__":
    main()
