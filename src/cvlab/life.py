"""Sparse B3/S23 on the plane or on a finite rectangle."""

import json
from collections import Counter
from collections.abc import Callable, Iterable

type Cell = tuple[int, int]
type Pattern = frozenset[Cell]
type Rule = Callable[[bool, int], bool]

MOORE_OFFSETS: tuple[Cell, ...] = tuple(
    (dx, dy)
    for dy in (-1, 0, 1)
    for dx in (-1, 0, 1)
    if (dx, dy) != (0, 0)
)


def local_rule(alive: bool, neighbors: int) -> bool:
    return neighbors == 3 or (alive and neighbors == 2)


def highlife_rule(alive: bool, neighbors: int) -> bool:
    return local_rule(alive, neighbors) or (not alive and neighbors == 6)


def step(
    cells: Iterable[Cell], *, shape: Cell | None = None, wrap: bool = False,
    rule: Rule = local_rule,
) -> Pattern:
    """Evolve once, using a dead exterior or wrapping if a shape is given.

    The rectangle is [0, width) × [0, height). On a torus all eight offsets
    count individually, including offsets that coincide on a small torus.
    """
    if rule(False, 0):
        raise ValueError("sparse evolution requires a quiescent dead background")
    live = frozenset(cells)
    if shape is not None:
        width, height = shape
        if width < 1 or height < 1:
            raise ValueError("width and height must be positive")
        if any(not (0 <= x < width and 0 <= y < height) for x, y in live):
            raise ValueError("live cell outside the rectangle")
    elif wrap:
        raise ValueError("wrapping requires a finite rectangle")

    counts = Counter((x + dx, y + dy) for x, y in live for dx, dy in MOORE_OFFSETS)
    if wrap:
        wrapped_counts: Counter[Cell] = Counter()
        for (x, y), count in counts.items():
            wrapped_counts[x % width, y % height] += count
        counts = wrapped_counts

    # A rule with S0 must also evaluate isolated living cells.
    for cell in live:
        counts.setdefault(cell, 0)
    return frozenset(
        (x, y)
        for (x, y), count in counts.items()
        if (shape is None or 0 <= x < width and 0 <= y < height)
        and rule((x, y) in live, count)
    )


def translate(cells: Iterable[Cell], displacement: Cell) -> Pattern:
    dx, dy = displacement
    return frozenset((x + dx, y + dy) for x, y in cells)


def matches_translation(
    cells: Iterable[Cell],
    *,
    period: int,
    displacement: Cell = (0, 0),
    shape: Cell | None = None,
    wrap: bool = False,
    rule: Rule = local_rule,
) -> bool:
    """Check a specified return time and displacement without testing minimality."""
    if period < 1:
        raise ValueError("period must be positive")
    start = frozenset(cells)
    current = start
    for _ in range(period):
        current = step(current, shape=shape, wrap=wrap, rule=rule)

    target = translate(start, displacement)
    if wrap and shape is not None:
        width, height = shape
        target = frozenset((x % width, y % height) for x, y in target)
    return current == target


def dumps_pattern(cells: Iterable[Cell]) -> str:
    """Encode absolute live-cell coordinates as a sorted JSON array."""
    return json.dumps(sorted(set(cells)), separators=(",", ":"))


def loads_pattern(data: str) -> Pattern:
    """Decode a JSON array of integer [x, y] pairs."""
    coordinates = json.loads(data)
    if not isinstance(coordinates, list) or any(
        not isinstance(cell, list) or len(cell) != 2
        or any(type(coordinate) is not int for coordinate in cell)
        for cell in coordinates
    ):
        raise ValueError("expected a JSON array of integer [x, y] pairs")
    return frozenset((x, y) for x, y in coordinates)
