"""Find and verify fixed three-column exterior certificates at any length."""

import argparse
from collections import deque
from itertools import product
from random import Random
from typing import Callable

from cvlab.life import highlife_rule, local_rule, step


def quiet_moves(rule: Callable, width: int) -> list[list[tuple[int, int, int]]]:
    side = 1 << width

    def updated(a: int, b: int, c: int, x: int, incoming: int = 0) -> bool:
        count = ((a >> x) & 1) + ((c >> x) & 1) + incoming
        for j in (x - 1, x + 1):
            if 0 <= j < width:
                count += sum((row >> j) & 1 for row in (a, b, c))
        return rule(bool(b >> x & 1), count)

    moves = [[] for _ in range(side * side)]
    for a, b, c in product(range(side), repeat=3):
        if all(not updated(a, b, c, x) for x in range(1, width + 1)):
            response = sum(1 << n for n in range(4) if updated(a, b, c, 0, n))
            moves[a * side + b].append((b * side + c, response, c))
    return moves


def indices(mask: int):
    while mask:
        head = mask & -mask
        yield head.bit_length() - 1
        mask ^= head


def close(moves: list[list[tuple[int, int, int]]]) -> tuple[list[list[int]], int]:
    next_masks = [[sum(1 << end for end, hits, _ in row if hits >> c & 1) for row in moves]
                  for c in range(4)]
    full = (1 << len(moves)) - 1
    seeds = [(start, full) for start in range(4)]
    pending = deque(seeds)
    reached = [set([full]) for _ in range(4)]
    while pending:
        pair, mask = pending.popleft()
        for choice in (0, 1):
            target = pair // 2 + 2 * choice
            option = next_masks[pair.bit_count() + choice]
            new = 0
            for j in indices(mask):
                new |= option[j]
            if new not in reached[target]:
                reached[target].add(new)
                pending.append((target, new))
    bases = [sorted(mask for mask in group if not any(other != mask and mask & other == other for other in group))
             for group in reached]
    return bases, sum(map(len, reached))


def check_meets(width: int, bases: list[list[int]], moves: list[list[tuple[int, int, int]]]) -> bool:
    side = 1 << width
    for pair, third in product(range(4), range(2)):
        keep = pair.bit_count() + third
        reversed_pair = 2 * (pair >> 1) + third
        for reject, left, right in product(range(4), bases[pair], bases[reversed_pair]):
            if reject == keep:
                continue
            if not any(
                right >> ((target % side) * side + target // side) & 1
                and hits >> keep & 1 and not hits >> reject & 1
                for state in indices(left) for target, hits, _ in moves[state]
            ):
                return False
    return True


def distinguish(moves, source: list[int], difference: int, rejected: int) -> list[int]:
    """Follow one predecessor per reached state and recover the three-column word."""
    reached = set(range(64))
    paths = []
    for i, count in enumerate(source):
        previous = {}
        for state in sorted(reached):
            for target, accepted, _ in moves[state]:
                if accepted >> count & 1 and (i != difference or not (accepted >> rejected & 1)):
                    previous.setdefault(target, state)
        paths.append(previous)
        reached = previous.keys()
    state = min(reached)
    rows = []
    for previous in reversed(paths):
        rows.append(state % 8)
        state = previous[state]
    return [state // 8, state % 8, *reversed(rows)]


def check_planar(rule: Callable) -> None:
    """Exercise both edge cases and long randomized readouts without packed simulation."""
    rng = Random(258)
    moves = quiet_moves(rule, 3)
    for time in (1, 2, 3, 6, 7, 12, 24, 48, 96):
        size = 2 * time + 1
        words = [
            (0, (1 << size) - 1),
            ((1 << size) - 1, 0),
            (1, 1 << (size - 1)),
            (rng.getrandbits(size), rng.getrandbits(size)),
        ]
        for a, b in words:
            counts_a = [((a >> i) & 7).bit_count() for i in range(size - 2)]
            counts_b = [((b >> i) & 7).bit_count() for i in range(size - 2)]
            differing = [i for i, (l, r) in enumerate(zip(counts_a, counts_b)) if l != r]
            if not differing:
                b ^= 1
                counts_b[0] = (b & 7).bit_count()
                differing = [0]
            at = rng.choice(differing)
            rows = distinguish(moves, counts_a, at, counts_b[at])
            exterior = {(x + 1, y - time) for x in range(3) for y, row in enumerate(rows)
                        if row >> x & 1}
            for port, expected in ((a, True), (b, False)):
                cells = exterior | {(0, y - time) for y in range(size) if port >> y & 1}
                cells = step(cells, rule=rule)
                assert all(x < 2 or abs(y) >= time for x, y in cells)
                for _ in range(1, time):
                    cells = step(cells, rule=rule)
                assert ((time, 0) in cells) == expected
    print(f"{rule.__name__}: 36 physical separating probes through generation 96")


def check_two_step_width(rule: Callable) -> None:
    tests = (0, 1, 2, 3, 4, 6, 7, 15, 30, 63, 12, 61)

    def response(port: int, exterior: int) -> bool:
        cells = {(0, y - 2) for y in range(5) if port >> y & 1}
        cells.update((x + 1, y - 2) for x in range(2) for y in range(5)
                     if exterior >> (5 * x + y) & 1)
        return (2, 0) in step(step(cells, rule=rule), rule=rule)

    assert all(response(1, word) == response(3, word) for word in range(32))
    by_response = {}
    for port in range(32):
        counts = tuple(((port >> y) & 7).bit_count() for y in range(3))
        fingerprint = tuple(response(port, word) for word in tests)
        assert by_response.setdefault(fingerprint, counts) == counts
    assert len(by_response) == 24
    print(f"{rule.__name__}: one-column collision and 24 two-column signatures verified")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-data", action="store_true", help="print the two arrays stored in QuietSeamCertificate.lean")
    args = parser.parse_args()
    if args.lean_data:
        for rule in (highlife_rule, local_rule):
            print(close(quiet_moves(rule, 3))[0])
        return
    for rule in (local_rule, highlife_rule):
        check_two_step_width(rule)
        for width in (2, 3):
            moves = quiet_moves(rule, width)
            bases, reached = close(moves)
            succeeds = check_meets(width, bases, moves)
            print(f"{rule.__name__} {width}: {reached} reachable subsets, minimal groups {list(map(len, bases))}, meets {succeeds}")
            if width == 3:
                assert succeeds
        check_planar(rule)


if __name__ == "__main__":
    main()
