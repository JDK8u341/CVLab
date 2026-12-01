"""Replay certified two-step probes and search longer horizons in a local cone."""

import argparse
from itertools import product
from random import Random

from cvlab.life import highlife_rule, local_rule, step

from contiguous_seam_codes import signature


TWO_STEP = {
    False: (
        ((405, 3032, 790), (205, 244, 33852), (213, 1507, 109)),
        ((14, 13, 7), (14, 12, 8), (14, 2, 7)),
    ),
    True: (
        ((478, 509, 477), (4238, 1019, 34876), (463, 983, 471)),
        ((1, 2, 4), (1, 13, 8), (1, 2, 4)),
    ),
}


def verify_two_steps(height: int, high: bool) -> None:
    rule = highlife_rule if high else local_rule
    probes, expected = TWO_STEP[high]
    for word in range(1 << (height + 4)):
        seam = {(0, y - 2) for y in range(height + 4) if word >> y & 1}
        counts = signature(height + 2, word)
        for row, relative, test in product(range(height), range(3), range(3)):
            mask = probes[relative][test]
            exterior = {
                (side * (idx // 5 + 1), row + idx % 5 - 2)
                for side in (-1, 1)
                for idx in range(20)
                if mask >> idx & 1
            }
            result = step(step(seam | exterior, rule=rule), rule=rule)
            output = (expected[relative][test] >> counts[row + relative]) & 1
            assert ((-2, row) in result) == output
            assert ((2, row) in result) == output


def seam_lanes(side: int) -> tuple[int, ...]:
    """Each integer packs a seam coordinate over all local seam assignments."""
    words = range(1 << side)
    return tuple(sum(1 << word for word in words if word >> i & 1) for i in range(side))


def update(center: int, neighbors: tuple[int, ...], high: bool) -> int:
    ones = twos = fours = eights = 0
    for cell in neighbors:
        carry = ones & cell
        ones ^= cell
        next_carry = twos & carry
        twos ^= carry
        eights |= fours & next_carry
        fours ^= next_carry
    count_three = ones & twos & ~fours
    count_two = ~ones & twos & ~fours
    count_six = ~ones & twos & fours
    return ~eights & (count_three | (count_two & center) | (count_six & ~center if high else 0))


NEIGHBORS = tuple((x, y) for x, y in product(range(3), repeat=2) if (x, y) != (1, 1))


def sample_output(time: int, high: bool, lanes: tuple[int, ...], exterior: int, column: int = 0) -> int:
    side = 2 * time + 1
    full = (1 << (1 << side)) - 1
    grid = [
        list(lanes) if x == column else
        [full if exterior >> ((x - (x > column)) * side + y) & 1 else 0 for y in range(side)]
        for x in range(side)
    ]
    for width in range(side - 2, 0, -2):
        grid = [
            [
                update(grid[x + 1][y + 1], tuple(grid[x + dx][y + dy] for dx, dy in NEIGHBORS), high)
                for y in range(width)
            ]
            for x in range(width)
        ]
    return grid[0][0]


def search(time: int, high: bool, samples: int) -> tuple[int, int, list[tuple[int, int]]]:
    side = 2 * time + 1
    words = 1 << side
    counts = [signature(side - 2, word) for word in range(words)]
    classes = len(set(counts))
    lanes = seam_lanes(side)
    rng = Random(258)
    fingerprints = [0] * words
    probes = []
    observed = 1
    for _ in range(samples):
        exterior = rng.getrandbits(side * (side - 1))
        outputs = sample_output(time, high, lanes, exterior)
        refined = [2 * current + (outputs >> word & 1) for word, current in enumerate(fingerprints)]
        partition = len(set(refined))
        if partition > observed:
            # Direct plane replay checks packed evolution on deterministic samples.
            rule = highlife_rule if high else local_rule
            live = {
                (x, y)
                for x in range(1, side)
                for y in range(side)
                if exterior >> ((x - 1) * side + y) & 1
            }
            for word in (0, words - 1, rng.randrange(words)):
                state = live | {(0, y) for y in range(side) if word >> y & 1}
                for _ in range(time):
                    state = step(state, rule=rule)
                assert ((time, time) in state) == (outputs >> word & 1)
            fingerprints = refined
            observed = partition
            probes.append((exterior, outputs))
        if observed == classes:
            break
    assert len(set(zip(counts, fingerprints))) == classes
    return observed, classes, probes


def isolated_count_search(time: int, high: bool, samples: int) -> list[int]:
    side = 2 * time + 1
    counts = [signature(side - 2, word) for word in range(1 << side)]
    expected = {}
    found = [set() for _ in range(side - 2)]
    for row in range(side - 2):
        masks = [sum(1 << word for word, c in enumerate(counts) if c[row] == k) for k in range(4)]
        for truth_table in range(1, 15):
            outputs = sum(masks[k] for k in range(4) if truth_table >> k & 1)
            expected.setdefault(outputs, []).append((row, truth_table))

    rng = Random(802)
    lanes = seam_lanes(side)
    cells = side * (side - 1)
    for trial in range(samples):
        exterior = rng.getrandbits(cells)
        if trial % 4 == 0:
            exterior &= rng.getrandbits(cells)
        if trial % 4 == 1:
            exterior |= rng.getrandbits(cells)
        for row, truth_table in expected.get(sample_output(time, high, lanes, exterior), ()):
            found[row].add(truth_table)
    return [len({tuple(table >> k & 1 for table in tables) for k in range(4)}) for tables in found]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, choices=range(2, 7), default=5)
    parser.add_argument("--samples", type=int, default=300)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--three-step-data", action="store_true", help="print the masks and responses for the Lean certificate")
    mode.add_argument("--isolated-counts", action="store_true", help="search for outputs depending on a single triple count")
    args = parser.parse_args()
    if args.samples < 1:
        parser.error("--samples must be positive")
    if args.three_step_data:
        for high in (False, True):
            observed, classes, probes = search(3, high, args.samples)
            if observed != classes:
                parser.error(f"Found only {observed}/{classes} classes")
            print(probes)
        return
    if args.isolated_counts:
        for high in (False, True):
            print("HighLife" if high else "Life")
            for time in range(2, args.through + 1):
                print(f"  generation {time}: {isolated_count_search(time, high, args.samples)}")
        return
    for high in (False, True):
        for height in range(1, 4):
            verify_two_steps(height, high)
        print(f"{'HighLife' if high else 'Life'}: two-step probes verified on both banks at heights 1–3")
        for time in range(3, args.through + 1):
            observed, classes, probes = search(time, high, args.samples)
            print(f"  generation {time}: {observed}/{classes} classes separated by {len(probes)} exteriors")


if __name__ == "__main__":
    main()
