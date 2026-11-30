"""Find two-tick planar swap guards in the two local exit cones."""

from itertools import combinations, product

from cvlab.life import Cell, MOORE_OFFSETS, Rule, highlife_rule, local_rule, step

WEST, EAST = (0, 0), (1, 0)
WEST_EXIT, EAST_EXIT = (-1, 0), (2, 0)
FIRST_GUARDS = {(0, -1), (1, -1), (0, 1)}
RULES = (local_rule, highlife_rule)
INPUTS = tuple(product((False, True), repeat=2))


def square(center: Cell, radius: int) -> set[Cell]:
    x, y = center
    return set(product(range(x - radius, x + radius + 1), range(y - radius, y + radius + 1)))


def neighbors(cell: Cell) -> set[Cell]:
    x, y = cell
    return {(x + dx, y + dy) for dx, dy in MOORE_OFFSETS}


def evolve_cell(cells: set[Cell], site: Cell, rule: Rule) -> bool:
    return rule(site in cells, len(cells & neighbors(site)))


def seed(guards: set[Cell], inputs: tuple[bool, bool]) -> set[Cell]:
    return guards | {cell for cell, bit in zip((WEST, EAST), inputs) if bit}


def works(guards: set[Cell], exit_cell: Cell, west: bool, independent_relay: bool) -> bool:
    exit_neighbors = neighbors(exit_cell)
    relay = WEST if west else EAST
    for inputs in INPUTS:
        initial = seed(guards, inputs)
        target = inputs[1] if west else inputs[0]
        for rule in RULES:
            first = {point for point in exit_neighbors | {exit_cell} if evolve_cell(initial, point, rule)}
            if rule(exit_cell in first, len(first & exit_neighbors)) != target:
                return False
            if independent_relay:
                other_count = len((first & exit_neighbors) - {relay})
                if any(rule(exit_cell in first, other_count + read) == read for read in (False, True)):
                    return False
    return True


def subsets(sites: set[Cell], budget: int):
    points = sorted(sites)
    for count in range(min(budget, len(points)) + 1):
        for choice in combinations(points, count):
            yield set(choice)


def minimum_guards(independent_relay: bool) -> set[Cell] | None:
    # With the shared first-layer variables fixed, the two remaining
    # radius-two cone problems are independent, including their costs.
    fixed = square(WEST, 1) | square(EAST, 1)
    left = square(WEST_EXIT, 2) - fixed
    right = square(EAST_EXIT, 2) - fixed
    shared = left & right
    best = None
    for common in subsets(shared, len(shared)):
        limit = len(left | right) if best is None else len(best) - 1
        remaining = limit - len(common)
        if remaining < 0:
            break
        current = FIRST_GUARDS | common
        left_choice = next((s for s in subsets(left - shared, remaining)
                            if works(current | s, WEST_EXIT, True, independent_relay)), None)
        if left_choice is None:
            continue
        right_choice = next((s for s in subsets(right - shared, remaining - len(left_choice))
                             if works(current | s, EAST_EXIT, False, independent_relay)), None)
        if right_choice is not None:
            best = common | left_choice | right_choice
    return None if best is None else FIRST_GUARDS | best


def main() -> None:
    for independent_relay in (False, True):
        guards = minimum_guards(independent_relay)
        assert guards is not None
        for inputs in INPUTS:
            for rule in RULES:
                first = step(seed(guards, inputs), rule=rule)
                assert (WEST in first, EAST in first) == (not inputs[1], not inputs[0])
                second = step(first, rule=rule)
                assert (WEST_EXIT in second, EAST_EXIT in second) == inputs[::-1]
        print(f"independent relay={independent_relay}, guards={len(guards)}, {sorted(guards)}")


if __name__ == "__main__":
    main()
