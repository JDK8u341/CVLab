"""Measure physical interfaces for a rectangular final-time observation."""

from collections import Counter
from itertools import product

from cvlab.life import MOORE_OFFSETS


def widest_cut(span: int, height: int, horizon: int) -> int:
    actions: list[tuple[tuple[int, int, int], set[tuple[int, int, int]]]] = []
    neighborhood = ((0, 0), *MOORE_OFFSETS)
    for time in range(horizon):
        radius = horizon - time - 1
        for x, y in product(range(-radius, span + radius), range(-radius, height + radius)):
            reads = {(time, x + dx, y + dy) for dx, dy in neighborhood}
            actions.append(((x, time, y), reads | {(time + 1, x, y)}))
    for x, y in product(range(span), range(height)):
        actions.append(((x, horizon, y), {(horizon, x, y)}))
    actions.sort(key=lambda action: action[0])

    future = Counter(site for _, scope in actions for site in scope)
    frontier: set[tuple[int, int, int]] = set()
    widest = 0
    for _, scope in actions:
        for site in scope:
            future[site] -= 1
            if future[site]:
                frontier.add(site)
            else:
                frontier.discard(site)
        widest = max(widest, len(frontier))
    assert not frontier
    return widest


if __name__ == "__main__":
    for height in (1, 2, 3, 5):
        widths = []
        for horizon in range(1, 9):
            width = widest_cut(30, height, horizon)
            per_column = (horizon + 1) * (height + horizon)
            expected = 7 if (height, horizon) == (1, 1) else 2 * per_column - height + 1
            assert width == expected
            widths.append(width)
        print(f"height {height}: {widths}")
