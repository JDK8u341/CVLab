"""Exact path enumeration for finite-width periodic strips on the Life plane."""

from collections.abc import Iterator
from functools import cache
from itertools import product

from cvlab.life import Pattern, Rule, local_rule

type Column = tuple[int, ...]


def _live_rows(mask: int, height: int, displacement: int = 0) -> frozenset[int]:
    return frozenset(y + displacement for y in range(height) if mask & (1 << y))


def patterns(
    width: int, height: int, *, period: int, dy: int = 0, rule: Rule = local_rule
) -> Iterator[Pattern]:
    """Enumerate initial patterns whose first `period` phases fit the given box.

    Return times may be multiples of a smaller period. The empty pattern is
    included. `dy` is the vertical displacement in the unbounded plane.
    """
    if min(width, height, period) < 1:
        raise ValueError("width, height, and period must be positive")
    if rule(False, 0):
        raise ValueError("strip enumeration requires a quiescent dead background")
    symbols = tuple(product(range(1 << height), repeat=period))
    zero = (0,) * period

    @cache
    def output(left: int, center: int, right: int) -> frozenset[int]:
        shifted = (left << 1, center << 1, right << 1)
        live_rows = set()
        for y in range(-1, height + 1):
            # Bit zero represents row -1 in `shifted`.
            neighborhood = 3 if y == -1 else 7 << y
            alive = bool(shifted[1] & (1 << (y + 1)))
            count = sum((column & neighborhood).bit_count() for column in shifted) - alive
            if rule(alive, count):
                live_rows.add(y)
        return frozenset(live_rows)

    def legal(left: Column, middle: Column, right: Column) -> bool:
        for t in range(period):
            target = _live_rows(middle[t + 1], height) if t + 1 < period else _live_rows(middle[0], height, dy)
            if output(left[t], middle[t], right[t]) != target:
                return False
        return True

    def paths(left: Column, middle: Column, remaining: int) -> Iterator[tuple[Column, ...]]:
        if remaining == 0:
            if legal(left, middle, zero) and legal(middle, zero, zero):
                yield ()
            return
        for right in symbols:
            if legal(left, middle, right):
                for tail in paths(middle, right, remaining - 1):
                    yield (right,) + tail

    for trace in paths(zero, zero, width):
        yield frozenset((x, y) for x, column in enumerate(trace) for y in _live_rows(column[0], height))
