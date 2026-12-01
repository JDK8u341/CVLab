"""Check the arbitrary-time run solver against sparse simulation and two exact baselines."""

from functools import cache
from random import Random

from column_profile_codes import legal
from cvlab.life import Rule, highlife_rule, local_rule, step
from one_column_run_frames import forecast
from one_column_two_step import partition
from shared_east_two_step import solve as solve_two_step


def pair_index(front: bool, outer: bool) -> int:
    return int(front) + 2 * int(outer)


def requests_pair(mask: int, front: bool, outer: bool) -> bool:
    return bool(mask >> pair_index(front, outer) & 1)


def solve(time: int, requests: list[int]) -> list[bool] | None:
    """Cache one transition per suffix and expand the selected runs only once."""
    padded = [15] * time + requests + [15] * time
    width = len(padded)
    answer: list[int | None] = [None] * width + [0]

    @cache
    def run_read(count: int, row: int) -> int:
        return pair_index(forecast(time, 0, count - 1, row, 0), forecast(time, 0, count - 1, row, 1))

    for first in range(width - 1, -1, -1):
        if padded[first] & 1 and answer[first + 1] is not None:
            answer[first] = 0
            continue
        for last in range(first + 1, width + 1):
            if last < width and (not padded[last] & 1 or answer[last + 1] is None):
                continue
            if all((padded[row] == 15 or padded[row] >> run_read(last - first, row - first) & 1)
                   for row in range(first, last)):
                answer[first] = last - first
                break

    if answer[0] is None:
        return None
    seed = []
    while len(seed) < width:
        count = answer[len(seed)]
        assert count is not None
        seed.extend([True] * count)
        if len(seed) < width:
            seed.append(False)
    return seed


def read(rule: Rule, seed: list[bool], seed_origin: int, time: int,
         origin: int, height: int, cut: int) -> list[tuple[bool, bool]]:
    state = {(cut + 1, seed_origin + i) for i, value in enumerate(seed) if value}
    for _ in range(time):
        state = step(state, rule=rule)
    return [((cut + time, row) in state, (cut + time + 1, row) in state)
            for row in range(origin, origin + height)]


def verify(rule: Rule) -> tuple[int, int, int]:
    random = Random(181204)
    local_labels, local_values = partition(rule)
    responses = [local_values[tag] for tag in local_labels]

    reconstructed = 0
    for time in (0, 1, 2, 3, 5, 11, 23):
        for _ in range(15):
            height = random.randrange(1, 23)
            origin, cut = random.randrange(-9, 10), random.randrange(-5, 6)
            east = [random.random() < 0.85 for _ in range(height + 2 * time)]
            values = read(rule, east, origin - time, time, origin, height, cut)
            requests = [(1 << pair_index(*pair)) | random.randrange(16) for pair in values]
            seed = solve(time, requests)
            assert seed is not None
            returned = read(rule, seed, origin - time, time, origin, height, cut)
            assert all(requests_pair(mask, *pair) for mask, pair in zip(requests, returned))
            reconstructed += 1

    old_comparisons = 0
    for _ in range(90):
        height = random.randrange(1, 18)
        front = [random.randrange(4) for _ in range(height)]
        allowed = [b | (b << 2) for b in front]
        prior = solve_two_step(responses, [False] * (height + 4), front)
        assert (solve(2, allowed) is None) == (prior is None)
        old_comparisons += 1

    erosion_comparisons = 0
    for time in (0, 1, 2, 5, 8, 14):
        for _ in range(20):
            observed = tuple(bool(random.getrandbits(1)) for _ in range(random.randrange(1, 20)))
            requests = [12 if value else 3 for value in observed]
            assert (solve(time, requests) is not None) == legal(observed, time)
            erosion_comparisons += 1
    return reconstructed, old_comparisons, erosion_comparisons


if __name__ == "__main__":
    for rule in (local_rule, highlife_rule):
        cases, previous, erosion = verify(rule)
        print(f"{rule.__name__}: {cases} physical witnesses, {previous} two-step checks, {erosion} erosion checks")
