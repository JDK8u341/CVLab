"""Verify all seam windows of Bell's period-three grammar on the Life plane."""

from collections import deque
from itertools import product

from cvlab.hickerson import COMPONENTS, ENDS, STARTS, TRANSITIONS, advance, assemble
from cvlab.life import matches_translation, step, translate


def successors_table() -> dict[str, set[str]]:
    successors: dict[str, set[str]] = {symbol: set() for symbol in COMPONENTS}
    for upper, lower in sorted(TRANSITIONS):
        assert (advance(upper), advance(lower)) in TRANSITIONS
        successors[upper].add(lower)
    return successors


def phase_shifts(successors: dict[str, set[str]]) -> dict[str, int]:
    # The first cap's anchor moves left on phase 1 -> 2. At a seam, the
    # movement of the lower anchor also includes the change in the upper span.
    shifts = {symbol: -(symbol[1] == "1") for symbol in STARTS}
    todo = deque(sorted(STARTS))
    while todo:
        symbol = todo.popleft()
        assert advance(symbol, 3) == symbol
        current, following = COMPONENTS[symbol], COMPONENTS[advance(symbol)]
        assert current.height == following.height
        seam_shift = shifts[symbol] + following.exit_x - current.exit_x
        for lower in sorted(successors[symbol]):
            if lower in shifts:
                assert shifts[lower] == seam_shift, (symbol, lower)
            else:
                shifts[lower] = seam_shift
                todo.append(lower)
    assert set(shifts) == set(COMPONENTS)
    return shifts


def check_grammar() -> int:
    successors = successors_table()
    predecessors = {symbol: set() for symbol in COMPONENTS}
    for upper, lower in TRANSITIONS:
        predecessors[lower].add(upper)
    shifts = phase_shifts(successors)

    windows = 0
    for symbol, middle in COMPONENTS.items():
        above = sorted(predecessors[symbol]) if symbol not in STARTS else [None]
        below = sorted(successors[symbol]) if symbol not in ENDS else [None]
        for upper, lower in product(above, below):
            cells = middle.cells
            if upper is not None:
                preceding = COMPONENTS[upper]
                cells |= translate(preceding.cells, (-preceding.exit_x, -preceding.height))
            if lower is not None:
                cells |= translate(COMPONENTS[lower].cells, (middle.exit_x, middle.height))

            # Include the first exterior row at either cap, so no escaped
            # births are missed. Rows further outside have no living inputs.
            lo = -1 if upper is None else 0
            hi = middle.height + (lower is None)
            result = frozenset((x, y) for x, y in step(cells) if lo <= y < hi)
            expected = translate(COMPONENTS[advance(symbol)].cells, (shifts[symbol], 0))
            assert result == expected, (upper, symbol, lower, result ^ expected)
            windows += 1
    return windows


if __name__ == "__main__":
    print(f"{len(COMPONENTS)} oriented symbols, {len(TRANSITIONS)} edges, {check_grammar()} seam windows.")
    for word in (("A0", "E0", "B0-"), ("C0", "J0", "C0-")):
        cells = assemble(word)
        assert matches_translation(cells, period=3, displacement=(-1, 0))
        print(f"{' '.join(word)}: {len(cells)} initial live cells, displacement (-1, 0) after 3 steps.")
