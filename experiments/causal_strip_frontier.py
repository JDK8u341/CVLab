"""Measure physical interfaces for a rectangular final-time observation."""

from collections import Counter
from itertools import product
from random import Random

from cvlab.life import MOORE_OFFSETS


Site = tuple[int, int, int]


def rectangular_actions(span: int, height: int, horizon: int) -> list[tuple[Site, set[Site]]]:
    actions: list[tuple[tuple[int, int, int], set[Site]]] = []
    neighborhood = ((0, 0), *MOORE_OFFSETS)
    for time in range(horizon):
        radius = horizon - time - 1
        for x, y in product(range(-radius, span + radius), range(-radius, height + radius)):
            reads = {(time, x + dx, y + dy) for dx, dy in neighborhood}
            actions.append(((x, time, y), reads | {(time + 1, x, y)}))
    for x, y in product(range(span), range(height)):
        actions.append(((x, horizon, y), {(horizon, x, y)}))
    return actions


def scan_cuts(span: int, height: int, horizon: int) -> tuple[int, set[Site]]:
    actions = sorted(rectangular_actions(span, height, horizon), key=lambda action: action[0])

    future = Counter(site for _, scope in actions for site in scope)
    frontier: set[Site] = set()
    widest = 0
    marked = set()
    if height >= 2:
        cut = (1, horizon - 1, height - 2)
    else:
        cut = (1, 0, 0) if horizon == 1 else (1, horizon - 2, -1)
    for key, scope in actions:
        for site in scope:
            future[site] -= 1
            if future[site]:
                frontier.add(site)
            else:
                frontier.discard(site)
        widest = max(widest, len(frontier))
        if key == cut:
            marked = frontier.copy()
    assert not frontier
    return widest, marked


def expected_cut(height: int, horizon: int) -> set[Site]:
    if height == 1:
        if horizon == 1:
            return {(0, x, y) for x, y in product((1, 2), range(-1, 2))} | {(1, 1, 0)}
        split = horizon - 2
        return (
            {
                (time, x, y)
                for time, x in product(range(split), (1, 2))
                for y in range(time - horizon, horizon - time + 1)
            }
            | {(split, 0, y) for y in range(-1, 3)}
            | {(split, 1, y) for y in range(-2, 3)}
            | {(split, 2, y) for y in range(-2, 1)}
            | {(horizon - 1, x, y) for x, y in product((0, 1), range(-1, 2))}
        )
    earlier = {
        (time, x, y)
        for time, x in product(range(horizon - 1), (1, 2))
        for y in range(-(horizon - time), height + horizon - time)
    }
    last = (
        {(horizon - 1, 1, y) for y in range(-1, height + 1)}
        | {(horizon - 1, 2, y) for y in range(-1, height)}
        | {(horizon - 1, 0, y) for y in range(height - 2, height + 1)}
    )
    return earlier | last | {(horizon, 1, y) for y in range(height - 1)}


def first_full_column(actions: list[tuple[Site, set[Site]]], span: int, height: int, horizon: int, layers: int) -> int:
    halo = horizon - layers
    capacity = layers * (height + 2 * halo)
    seen = [0] * span
    for index, ((x, time, y), _) in enumerate(actions, 1):
        if 0 <= x < span and time < layers and -halo <= y < height + halo:
            seen[x] += 1
            if seen[x] == capacity:
                return index
    raise AssertionError("an entire column of the inner spacetime box must occur")


def verify_other_orders() -> int:
    rng = Random(54)
    checked = 0
    for span, height, horizon in product((1, 4, 12, 40), (1, 3, 5), (1, 2, 5)):
        actions = rectangular_actions(span, height, horizon)
        column_order = sorted(actions, key=lambda action: action[0])
        time_order = sorted(actions, key=lambda action: (action[0][1], action[0][0], action[0][2]))
        row_order = sorted(actions, key=lambda action: (action[0][2], action[0][0], action[0][1]))
        rng.shuffle(actions)
        for order in (column_order, list(reversed(column_order)), time_order, row_order, actions):
            for layers in range(1, horizon + 1):
                split = first_full_column(order, span, height, horizon, layers)
                prefix = {site for _, scope in order[:split] for site in scope}
                suffix = {site for _, scope in order[split:] for site in scope}
                bound = min(span - 1, layers * (height + 2 * (horizon - layers)))
                assert len(prefix & suffix) >= bound
                checked += 1
    return checked


if __name__ == "__main__":
    for height in (1, 2, 3, 5):
        widths = []
        for horizon in range(1, 9):
            width, cut = scan_cuts(30, height, horizon)
            per_column = (horizon + 1) * (height + horizon)
            expected = 7 if (height, horizon) == (1, 1) else 2 * per_column - height + 1
            assert width == expected
            assert cut == expected_cut(height, horizon)
            assert len(cut) == width
            for span in (3, 8):
                other_width, other = scan_cuts(span, height, horizon)
                assert other_width == width
                assert other == cut
            widths.append(width)
        print(f"height {height}: {widths}")
    print("maxima and exact sites of 96 attaining cuts agree with the proven widths")
    for span in (1, 2):
        for height, horizon in product(range(1, 6), range(1, 7)):
            measured, _ = scan_cuts(span, height, horizon)
            wide_formula = 2 * (horizon + 1) * (height + horizon) - height + 1
            if span == 1:
                if horizon == 1:
                    candidate = 1 if height == 1 else height + 5
                else:
                    candidate = wide_formula - max(1, height - 1)
            elif horizon == 1:
                candidate = wide_formula - 1
            else:
                candidate = wide_formula
            assert measured == candidate, (span, height, horizon, measured, candidate)
    print("60 narrow rectangles agree with candidate formulas for spans one and two")
    print(f"{verify_other_orders()} first-completed-column cuts met the ordering-independent lower bound")
