"""Validate rectangular delayed-block layouts against sparse planar evolution."""

from itertools import product
from pathlib import Path
from subprocess import run

from cvlab.life import Pattern, Rule, highlife_rule, local_rule, step

REPO = Path(__file__).resolve().parents[1]
LOW: Pattern = frozenset((x, -2) for x in range(3))
UP: Pattern = frozenset((x, 2) for x in range(4))
TILES: tuple[Pattern, ...] = (frozenset(), LOW, UP, LOW | UP)
TIMES = 45


def translate(cells: Pattern, dx: int, dy: int) -> Pattern:
    return frozenset((x + dx, y + dy) for x, y in cells)


def finite_at(values: list[int], start: int, i: int) -> int:
    offset = i - start
    return values[offset] if 0 <= offset < len(values) else 0


def tile(layout: int, j: int, i: int) -> Pattern:
    if layout == 0:
        if j in (-2, 0):
            return TILES[finite_at([3, 1, 2, 0, 3], -2, i)]
        return TILES[finite_at([2, 3], 1, i)] if j == -1 else TILES[0]
    if layout == 1:
        return TILES[[2, 3, 1][i % 3]] if j == 1 else TILES[0]
    return TILES[[2, 3, 1][i % 3] if j % 2 == 0 else [1, 3][i % 2]]


def windows(rule: Rule, dx: int, dy: int) -> list[str]:
    x0, x1 = -2 * dx - 3, 2 * dx + 4
    y0, y1 = -2 * dy - 5, 2 * dy + 6
    sites = list(product(range(x0, x1), range(y0, y1)))
    # Keep every tile that can meet a backward cone of one of these sites.
    columns = range((x0 - TIMES - 3) // dx, (x1 + TIMES) // dx + 1)
    rows = range((y0 - TIMES - 2) // dy, (y1 + TIMES + 2) // dy + 1)
    outputs = []
    for layout in range(3):
        state = frozenset().union(*(translate(tile(layout, j, i), i * dx, j * dy)
                                    for j, i in product(rows, columns)))
        for _ in range(TIMES):
            outputs.append("".join("1" if p in state else "0" for p in sites))
            state = step(state, rule=rule)
    return outputs


def first_crossing(rule: Rule, distance: int) -> int | None:
    first = None
    for a, upper in product(TILES, repeat=2):
        b = translate(upper, 0, distance)
        together = a | b
        for t in range(TIMES):
            if a | b != together:
                first = t if first is None else min(first, t)
                break
            a = step(a, rule=rule)
            b = step(b, rule=rule)
            together = step(together, rule=rule)
    return first


def main() -> None:
    process = run(["lake", "env", "lean", "--run", "experiments/delayed_block_grid.lean"],
                  cwd=REPO, capture_output=True, text=True)
    if process.returncode:
        raise SystemExit(process.stdout + process.stderr)
    bounds = ((local_rule, 12, 13, [1, 1, 1, 2, 1, 1, 2, 2, 10, 18, 20, 26]),
              (highlife_rule, 14, 11, [1, 1, 1, 2, 1, 1, 2, 2, 10, 15]))
    expected = []
    for rule, dx, dy, crossings in bounds:
        expected.extend(windows(rule, dx, dy))
        assert [first_crossing(rule, d) for d in range(1, dy)] == crossings
        assert first_crossing(rule, dy) is None
    joint = TILES[-1]
    for _ in range(22):
        joint = step(joint, rule=highlife_rule)
    assert {(-1, 5), (-1, -4)} <= joint
    assert process.stdout.splitlines() == expected
    print(f"{len(expected)} windows and {sum(map(len, expected))} cell reads agree")
    print("Reproduced 22 smaller vertical spacings and the shared HighLife stencil")


if __name__ == "__main__":
    main()
