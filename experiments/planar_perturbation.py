"""Compare finite corrections against whole-plane evolution after a glider arrives."""

from itertools import product

from cvlab.life import Cell, MOORE_OFFSETS, Pattern, Rule, highlife_rule, local_rule, step, translate
from diagonal_eater_grid import EATER, GLIDER


def halo(patch: Pattern, radius: int) -> set[Cell]:
    return {(x + dx, y + dy) for x, y in patch
            for dx, dy in product(range(-radius, radius + 1), repeat=2)}


def correction(background: Pattern, patch: Pattern, rule: Rule) -> tuple[Pattern, int]:
    initial = background ^ patch
    candidates = halo(patch, 1)
    changed = set()
    for x, y in candidates:
        count = sum((x + dx, y + dy) in initial for dx, dy in MOORE_OFFSETS)
        if rule((x, y) in initial, count) != ((x, y) in background):
            changed.add((x, y))
    assert len(candidates) <= 9 * len(patch)
    assert len(halo(patch, 2)) <= 25 * len(patch)
    return frozenset(changed), len(candidates)


def verify(offset: Cell, ticks: int, rule: Rule) -> Pattern:
    assert step(EATER, rule=rule) == EATER
    patch = translate(GLIDER, offset)
    actual = EATER ^ patch
    sizes = [len(patch)]
    checks = 0
    for _ in range(ticks):
        patch, inspected = correction(EATER, patch, rule)
        actual = step(actual, rule=rule)
        assert actual == EATER ^ patch
        checks += inspected
        sizes.append(len(patch))
    print(f"{rule.__name__} offset {offset}: {checks} candidate updates, correction sizes {sizes}")
    return actual


def main() -> None:
    for rule in (local_rule, highlife_rule):
        assert verify((-1, -1), 8, rule) == EATER
        assert verify((-2, -1), 12, rule) == frozenset()
    first = verify((-1, -2), 15, local_rule)
    second = verify((-1, -2), 15, highlife_rule)
    assert second - first == {(3, 5)} and not first - second


if __name__ == "__main__":
    main()
