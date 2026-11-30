"""Compare whole-plane simulation with the symbolic glider-grid clock."""

from collections.abc import Iterable
from itertools import product

from cvlab.life import Cell, Pattern, Rule, highlife_rule, local_rule, step, translate

GLIDER = frozenset({(1, 0), (2, 1), (0, 2), (1, 2), (2, 2)})
LANES = range(-3, 4)
ROWS = range(-3, 4)
TICKS = 96


def alignment(lane: int) -> int:
    return lane * lane - 2 * lane


def decode(phase: Pattern, slots: Iterable[tuple[int, int]], periods: int) -> Pattern:
    cells: set[Cell] = set()
    for lane, row in slots:
        along = alignment(lane) + 4 * row + periods
        cells.update(translate(phase, (7 * lane + along, along)))
    return frozenset(cells)


def check_symbolic_grid(rule: Rule, slots: set[tuple[int, int]]) -> None:
    phases = [GLIDER]
    for _ in range(3):
        phases.append(step(phases[-1], rule=rule))
    actual = decode(GLIDER, slots, 0)
    for time in range(TICKS + 1):
        periods, phase = divmod(time, 4)
        assert actual == decode(phases[phase], slots, periods), (rule.__name__, time)
        if phase == 0:
            for lane, row in product(LANES, ROWS):
                along = alignment(lane) + 4 * row + periods
                marker = (7 * lane + along + 1, along)
                assert (marker in actual) == ((lane, row) in slots)
        if time < TICKS:
            actual = step(actual, rule=rule)
    print(f"{rule.__name__}: {len(slots)} active slots, all {TICKS + 1} configurations agree")


def main() -> None:
    all_slots = set(product(LANES, ROWS))
    chosen = {(lane, row) for lane, row in all_slots if (lane * row + lane - row) % 5 < 3}
    for rule in (local_rule, highlife_rule):
        check_symbolic_grid(rule, all_slots)
        check_symbolic_grid(rule, chosen)
        for offset, contact in (((2, -4), (2, -1)), ((3, 3), (3, 2))):
            other = translate(GLIDER, offset)
            together = step(GLIDER | other, rule=rule)
            apart = step(GLIDER, rule=rule) | step(other, rule=rule)
            assert together - apart == {contact}
            print(f"{rule.__name__}: spacing witness {offset}, mixed birth {contact}")


if __name__ == "__main__":
    main()
