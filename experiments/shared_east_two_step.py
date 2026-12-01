"""Replay shared one-column requests on the actual sparse plane."""

from random import Random

from cvlab.life import Rule, highlife_rule, local_rule, step
from one_column_two_step import partition


def outputs(rule: Rule, west: list[bool], east: list[bool]) -> list[bool]:
    seed = {(x, y - 2) for x, column in enumerate((west, east))
            for y, value in enumerate(column) if value}
    result = step(step(seed, rule=rule), rule=rule)
    return [(2, row) in result for row in range(len(west) - 4)]


def five_bits(column: list[bool], row: int) -> int:
    return sum(value << j for j, value in enumerate(column[row:row + 5]))


def solve(responses: list[int], west: list[bool], requests: list[int]) -> list[bool] | None:
    """Record a predecessor for each reached four-bit tail."""
    candidate = {tail: -1 for tail in range(16)}
    layers = []
    for row, allowed in enumerate(requests):
        answer = responses[five_bits(west, row)]
        next_tails = {}
        for previous in candidate:
            for added in (0, 1):
                window = previous + 16 * added
                if allowed >> (answer >> window & 1) & 1:
                    next_tails[window >> 1] = window
        if not next_tails:
            return None
        layers.append(next_tails)
        candidate = next_tails
    tail = next(iter(candidate))
    fresh = []
    for layer in reversed(layers):
        window = layer[tail]
        fresh.append(bool(window >> 4))
        tail = window & 15
    return [bool(tail >> j & 1) for j in range(4)] + fresh[::-1]


def verify(rule: Rule) -> tuple[int, int]:
    labels, distinct = partition(rule)
    responses = [distinct[tag] for tag in labels]
    random = Random(32896)
    solved = 0
    for height in (0, 1, 3, 10, 50, 200):
        for _ in range(20):
            west = [bool(random.getrandbits(1)) for _ in range(height + 4)]
            hidden = [bool(random.getrandbits(1)) for _ in west]
            wanted = outputs(rule, west, hidden)
            requests = [random.choice((1 << bit, 3)) for bit in wanted]
            east = solve(responses, west, requests)
            assert east is not None
            assert all(allowed >> bit & 1 for bit, allowed in zip(outputs(rule, west, east), requests))
            solved += 1

    rejected = 0
    for repeats in (0, 1, 2, 10, 50):
        forbidden = [True, True] + repeats * [False, False, False, True] * 2 + [True]
        blank = [False] * (len(forbidden) + 4)
        assert solve(responses, blank, [1 << bit for bit in forbidden]) is None
        rejected += 1
        for proper in (forbidden[1:], forbidden[:-1]):
            blank = [False] * (len(proper) + 4)
            east = solve(responses, blank, [1 << bit for bit in proper])
            assert east is not None
            assert outputs(rule, blank, east) == proper
            solved += 1
    return solved, rejected


if __name__ == "__main__":
    for rule in (local_rule, highlife_rule):
        solved, rejected = verify(rule)
        print(f"{rule.__name__}: {solved} reconstructed witnesses replayed, {rejected} obstructions rejected")
