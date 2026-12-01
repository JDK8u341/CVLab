"""Compare the interval forecasts with an independent sparse-plane simulation."""

from collections.abc import Iterable
from functools import cache
from itertools import groupby
from random import Random

from cvlab.life import Rule, highlife_rule, local_rule, step


def live_runs(column: list[bool], origin: int) -> Iterable[tuple[int, int]]:
    offset = origin
    for alive, run in groupby(column):
        width = sum(1 for _ in run)
        if alive:
            yield offset, offset + width - 1
        offset += width


def forecast(time: int, lo: int, hi: int, row: int, offset: int) -> bool:
    if time == 0:
        return offset == 1 and lo <= row <= hi
    lo, hi = lo + 1, hi - 1
    if lo > hi:
        return False
    time -= 1
    jumps = min(time // 4, (hi - lo + 1) // 8)
    lo, hi = lo + 4 * jumps, hi - 4 * jumps
    time -= 4 * jumps
    if time >= 8:
        assert hi - lo + 1 < 8
        return False

    @cache
    def sample(remaining: int, column: int, y: int) -> bool:
        if remaining == 0:
            return lo <= y <= hi
        previous = remaining - 1
        if column == 1:
            return all(sample(previous, 1, y + dy) for dy in (-1, 0, 1))
        center = sample(previous, 1, y)
        count = sum(sample(previous, 0, y + dy) for dy in (-1, 0, 1))
        count += sample(previous, 1, y - 1) + sample(previous, 1, y + 1)
        return count == 3 or (center and count == 2)

    return sample(time, offset, row)


def check_trajectory(rule: Rule, column: list[bool], origin: int, cut: int,
                     west_background: set[tuple[int, int]], limit: int) -> int:
    runs = list(live_runs(column, origin))
    state = {(cut + 1, origin + i) for i, live in enumerate(column) if live} | west_background
    checked = 0
    for time in range(limit + 1):
        physical = {(x, y) for x, y in state if x >= cut + time}
        expected = {
            (cut + time + offset, row)
            for lo, hi in runs
            for row in range(lo, hi + 1)
            for offset in (0, 1)
            if forecast(time, lo, hi, row, offset)
        }
        assert physical == expected, (rule, time, runs, expected ^ physical)
        state = step(state, rule=rule)
        checked += 1
    return checked


def verify(rule: Rule) -> int:
    checked = 0
    for length in range(37):
        checked += check_trajectory(rule, [True] * length, -7, 0, set(), max(8, length // 2 + 5))
    rng = Random(10037)
    for _ in range(48):
        origin, cut = rng.randrange(-20, 21), rng.randrange(-8, 9)
        column = [rng.random() < 0.8 for _ in range(rng.randrange(1, 61))]
        background = {(cut - 1 - rng.randrange(5), origin + rng.randrange(-5, len(column) + 5))
                      for _ in range(30)}
        checked += check_trajectory(rule, column, origin, cut, background, rng.randrange(1, 18))

    for repeats in (0, 1, 2, 3, 5):
        time, length, center = 4 * repeats + 5, 8 * repeats + 7, 4 * repeats + 3
        interval = {(1, y) for y in range(length)}
        left_half = {(1, y) for y in range(4 * time + 1)}
        right_half = {(1, y) for y in range(-4 * time, length)}
        for _ in range(time):
            interval = step(interval, rule=rule)
            left_half = step(left_half, rule=rule)
            right_half = step(right_half, rule=rule)
        assert (time, center) in interval and (time, center) not in left_half | right_half
    return checked


if __name__ == "__main__":
    for rule in (local_rule, highlife_rule):
        print(f"{rule.__name__}: {verify(rule)} physical snapshots and five endpoint contacts checked")
    assert forecast(4_000_005, 0, 8_000_006, 4_000_003, 0)
    print("One million four-step blocks evaluated with the interval formula")
