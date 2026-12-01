"""Cross-check shared-input schedules against independent sparse-plane replay."""

from collections.abc import Sequence
from functools import cache
from random import Random

from cvlab.life import Rule, highlife_rule, local_rule, step
from one_column_run_frames import forecast

type Schedule = list[list[tuple[int, int]]]
type Run = tuple[int, int]


def allowed(mask: int, front: bool, outer: bool) -> bool:
    return bool(mask >> (int(front) + 2 * int(outer)) & 1)


def bounds(schedule: Schedule) -> tuple[int, int]:
    times = [time for row in schedule for time, _ in row]
    return (min(times), max(times)) if times else (0, 0)


def accepts(schedule: Schedule, runs: Sequence[Run]) -> bool:
    for y, row in enumerate(schedule):
        for time, mask in row:
            front = any(lo <= y <= hi and forecast(time, lo, hi, y, 0) for lo, hi in runs)
            outer = any(lo <= y <= hi and forecast(time, lo, hi, y, 1) for lo, hi in runs)
            if not allowed(mask, front, outer):
                return False
    return True


def solve_padded(schedule: Schedule) -> list[Run] | None:
    _, upper = bounds(schedule)
    padded = [[]] * upper + schedule + [[]] * upper
    width = len(padded)

    @cache
    def outcome(t: int, length: int, y: int, offset: int) -> bool:
        return forecast(t, 0, length - 1, y, offset)

    def dry(row: list[tuple[int, int]]) -> bool:
        return all(mask & 1 for _, mask in row)

    next_run: list[int | None] = [None] * width + [0]
    for first in range(width - 1, -1, -1):
        if dry(padded[first]) and next_run[first + 1] is not None:
            next_run[first] = 0
            continue
        for last in range(first + 1, width + 1):
            if last < width and (not dry(padded[last]) or next_run[last + 1] is None):
                continue
            length = last - first
            if all(allowed(mask, outcome(t, length, row - first, 0), outcome(t, length, row - first, 1))
                   for row in range(first, last) for t, mask in padded[row]):
                next_run[first] = length
                break

    if next_run[0] is None:
        return None
    runs = []
    pos = 0
    while pos < width:
        length = next_run[pos]
        assert length is not None
        if length:
            runs.append((pos - upper, pos + length - upper - 1))
        pos += length + 1
    return runs


def solve(schedule: Schedule) -> list[Run] | None:
    lower, upper = bounds(schedule)
    height = len(schedule)
    extent = height + 2 * (upper - lower)
    if 2 * lower <= extent + 5:
        return solve_padded(schedule)
    if accepts(schedule, []):
        return []
    for left in range(extent + 4):
        for right in range(extent + 4 - left):
            candidate = [(-upper + left, height + upper - 1 - right)]
            if accepts(schedule, candidate):
                return candidate
    return None


def states_at(rule: Rule, runs: Sequence[Run], times: set[int], cut: int, origin: int
              ) -> dict[int, set[tuple[int, int]]]:
    if not times:
        return {}
    plane = {(cut + 1, origin + y) for lo, hi in runs for y in range(lo, hi + 1)}
    snapshots = {}
    for time in range(max(times) + 1):
        if time in times:
            snapshots[time] = plane
        if time < max(times):
            plane = step(plane, rule=rule)
    return snapshots


def replay(rule: Rule, schedule: Schedule, runs: Sequence[Run], cut: int, origin: int) -> bool:
    times = {time for row in schedule for time, _ in row}
    states = states_at(rule, runs, times, cut, origin)
    return all(allowed(mask, (cut + time, origin + y) in states[time],
                       (cut + time + 1, origin + y) in states[time])
               for y, row in enumerate(schedule) for time, mask in row)


def verify(rule: Rule) -> tuple[int, int]:
    random = Random(1197)
    witnesses = 0
    for lower, spread in ((0, 0), (0, 6), (3, 4), (9, 9), (19, 2), (24, 4)):
        for _ in range(10):
            height = random.randrange(1, 11)
            upper = lower + spread
            cut, origin = random.randrange(-5, 6), random.randrange(-7, 8)
            hidden = [(-upper, height + upper - 1)] if lower >= 19 else [
                (first, first + random.randrange(1, 4)) for first in range(-upper, height + upper, 6)]
            times = set(range(lower, upper + 1))
            states = states_at(rule, hidden, times, cut, origin)
            schedule = []
            for y in range(height):
                row = []
                for time in random.choices(sorted(times), k=random.randrange(1, 4)):
                    pair = int((cut + time, origin + y) in states[time])
                    pair += 2 * int((cut + time + 1, origin + y) in states[time])
                    row.append((time, (1 << pair) | random.randrange(16)))
                schedule.append(row)
            found = solve(schedule)
            assert found is not None and replay(rule, schedule, found, cut, origin)
            witnesses += 1

    comparisons = 0
    for _ in range(80):
        lower = random.randrange(3, 33)
        schedule = [[(lower + random.randrange(4), random.randrange(16)) for _ in range(random.randrange(4))]
                    for _ in range(random.randrange(1, 6))]
        fitted = solve(schedule)
        assert (fitted is None) == (solve_padded(schedule) is None)
        if fitted is not None:
            assert replay(rule, schedule, fitted, -4, 12)
        shifted = [[(time + 4, mask) for time, mask in row] for row in schedule]
        assert (solve(shifted) is None) == (fitted is None)
        comparisons += 1
    return witnesses, comparisons


def verify_survival(rule: Rule) -> int:
    checks = 0
    for time in range(1, 29):
        blocks, phase = divmod(time - 1, 4)
        minimum_long = 8 * blocks + (3, 4, 5, 7)[phase]
        for length in range(max(0, minimum_long - 6), minimum_long + 3):
            wave = states_at(rule, [(0, length - 1)], {time}, 0, 0)[time]
            visible = any(x in (time, time + 1) for x, _ in wave)
            exceptional = phase == 0 and blocks > 0 and length == 8 * blocks - 1
            assert visible == (length >= minimum_long or exceptional)
            checks += 1
    return checks


if __name__ == "__main__":
    for rule in (local_rule, highlife_rule):
        witnesses, comparisons = verify(rule)
        print(f"{rule.__name__}: {witnesses} jointly replayed schedules, {comparisons} differential checks, "
              f"{verify_survival(rule)} run-survival checks")
    for base in (0, 4_000_000):
        schedule = [[(base + 3, 12), (base + 4, 10), (base + 5, 5)]]
        assert solve(schedule) is None
        assert all(solve([schedule[0][:i] + schedule[0][i + 1:]]) is not None for i in range(3))
    print("Three-time conflict and all pair witnesses checked above four million generations")
