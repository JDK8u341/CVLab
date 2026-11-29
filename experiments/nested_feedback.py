"""Find a replacement that is safe with one neighbor and fails after adding another."""

from collections.abc import Iterator
from itertools import combinations

from controlled_boundary import bits_to_cells
from cvlab.life import Pattern, Rule, highlife_rule, local_rule, step


def translated(word: int, width: int, height: int, offset: int) -> Pattern:
    return frozenset((x + offset, y) for x, y in bits_to_cells(word, width, height))


def observation(cells: Pattern, columns: tuple[int, ...], height: int) -> tuple[int, ...]:
    return tuple(sum((x, z) in cells for z in range(y - 1, y + 2))
                 for x in columns for y in range(height))


def first_difference(a: Pattern, b: Pattern, width: int, height: int,
                     columns: tuple[int, ...], rule: Rule) -> int | None:
    seen = set()
    while (a, b) not in seen:
        if observation(a, columns, height) != observation(b, columns, height):
            return len(seen)
        if a == b:
            return None
        seen.add((a, b))
        a = step(a, shape=(width, height), rule=rule)
        b = step(b, shape=(width, height), rule=rule)
    return None


def shapes(area: int) -> Iterator[tuple[int, int, int, int]]:
    for height in range(1, area // 3 + 1):
        if area % height:
            continue
        width = area // height
        for left in range(1, width - 1):
            for neighbor in range(1, width - left):
                yield left, neighbor, width - left - neighbor, height


def counterexample(left: int, neighbor: int, added: int, height: int,
                   rule: Rule) -> tuple[int, int, int, int, int] | None:
    cut = left - 1
    for first, second in combinations(range(1 << (left * height)), 2):
        a = translated(first, left, height, 0)
        b = translated(second, left, height, 0)
        if observation(a, (cut,), height) != observation(b, (cut,), height):
            continue
        for fixed in range(1 << (neighbor * height)):
            middle = translated(fixed, neighbor, height, left)
            if first_difference(a | middle, b | middle, left + neighbor, height, (cut, left), rule) is not None:
                continue
            for outer in range(1 << (added * height)):
                outside = translated(outer, added, height, left + neighbor)
                difference = first_difference(a | middle | outside, b | middle | outside,
                                              left + neighbor + added, height, (cut,), rule)
                if difference is not None:
                    return first, second, fixed, outer, difference
    return None


def smallest_counterexample(rule: Rule, max_area: int, min_height: int) -> tuple[tuple[int, ...], tuple[int, ...]] | None:
    for area in range(3, max_area + 1):
        for shape in shapes(area):
            if shape[-1] < min_height:
                continue
            result = counterexample(*shape, rule)
            if result is not None:
                return shape, result
    return None


if __name__ == "__main__":
    for name, rule in (("Life", local_rule), ("HighLife", highlife_rule)):
        for min_height in (1, 2):
            found = smallest_counterexample(rule, 10, min_height)
            print(f"{name}, height >= {min_height}: (left width, neighbor width, added width, height), "
                  f"(first state, second state, neighbor state, added state, first difference) = {found}")
            assert found is not None
