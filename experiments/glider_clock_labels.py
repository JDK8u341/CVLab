"""Small physical enumeration for joint payload/clock labels of synchronized gliders.

Run from the repository root with PYTHONPATH=src python experiments/glider_clock_labels.py.
"""

from collections import deque
from itertools import product

from cvlab.life import Pattern, highlife_rule, local_rule, step


PHASES = (
    ((1, 0), (2, 1), (0, 2), (1, 2), (2, 2)),
    ((0, 1), (1, 2), (1, 3), (2, 1), (2, 2)),
    ((0, 2), (1, 3), (2, 1), (2, 2), (2, 3)),
    ((1, 1), (1, 3), (2, 2), (2, 3), (3, 2)),
)
MAX_HORIZON = 49


def plane(lanes: int, rows: int, payload: int, tick: int) -> Pattern:
    """Absolute support. Bit row*lanes+lane selects one slot of the finite matrix."""
    drift, phase = divmod(tick, 4)
    return frozenset(
        (7 * lane + 4 * row + drift + x, 4 * row + drift + y)
        for row, lane in product(range(rows), range(lanes))
        if payload & (1 << (row * lanes + lane))
        for x, y in PHASES[phase]
    )


def conjectured_count(lanes: int, rows: int, horizon: int) -> int:
    if horizon == 0:
        return 0
    words = 1 << (lanes * rows)
    without_last_row = 1 << (lanes * max(0, rows - 1))
    return 1 + min(16, horizon) * (words - 1) + max(0, horizon - 16) * (words - without_last_row)


def check_sparse_evolution(lanes: int, rows: int) -> int:
    checked = 0
    for word in range(1 << (lanes * rows)):
        seed = plane(lanes, rows, word, 0)
        for rule in (local_rule, highlife_rule):
            live = seed
            for tick in range(1, 17):
                live = step(live, rule=rule)
                assert live == plane(lanes, rows, word, tick), (lanes, rows, word, rule, tick)
                checked += 1
    return checked


def check_layout(lanes: int, rows: int) -> list[int]:
    words = 1 << (lanes * rows)
    seen: set[Pattern] = set()
    # The oldest saved slice is the actual coordinate lookup at tick-16.
    past: deque[dict[Pattern, int]] = deque(maxlen=16)
    counts = [len(seen)]
    for tick in range(MAX_HORIZON):
        current = {plane(lanes, rows, word, tick): word for word in range(words)}
        assert len(current) == words, ("same-clock collision", lanes, rows, tick)
        for cells, word in current.items():
            if tick >= 16:
                shifted = word << lanes
                expected_prior = shifted if shifted < words else None
                assert past[0].get(cells) == expected_prior, ("16-step reindexing", lanes, rows, tick, word)
                assert (cells in seen) == (expected_prior is not None), ("earlier collision", lanes, rows, tick, word)
            else:
                assert (cells in seen) == (word == 0 and tick > 0), ("early collision", lanes, rows, tick, word)
        seen.update(current)
        past.append(current)
        counts.append(len(seen))
    for horizon, actual in enumerate(counts):
        assert actual == conjectured_count(lanes, rows, horizon), (lanes, rows, horizon, actual)
    return counts


def main() -> None:
    layouts = [(l, r) for l, r in product(range(4), repeat=2) if l * r <= 7] + [(1, 7), (7, 1)]
    checks = 0
    sample_counts = []
    for lanes, rows in layouts:
        counts = check_layout(lanes, rows)
        checks += check_sparse_evolution(lanes, rows)
        if (lanes, rows) == (2, 3):
            sample_counts = counts
    horizons = (0, 1, 4, 15, 16, 17, 32, 33, 48, 49)
    print(f"{len(layouts)} layouts × {MAX_HORIZON + 1} horizons agree; {checks} sparse B3/S23 or B36/S23 steps verified")
    print("2 lanes × 3 rows, H → distinct planes:", ", ".join(f"{h} → {sample_counts[h]}" for h in horizons))
    # At tick 16 the lower slot can be represented at tick 0 by using the
    # next row. Starting in the top row has no such earlier representative.
    initial = {plane(1, 2, word, 0): word for word in range(4)}
    assert initial[plane(1, 2, 0b01, 16)] == 0b10
    assert plane(1, 2, 0b10, 16) not in initial
    print("1 lane × 2 rows: row 0 at tick 16 equals row 1 at tick 0; row 1 at tick 16 is new")


if __name__ == "__main__":
    main()
