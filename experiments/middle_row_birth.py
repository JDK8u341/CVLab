"""Reproduce the middle-row automaton and check its planar witnesses."""

import argparse
from collections import deque
from itertools import product

from cvlab.life import Pattern, Rule, highlife_rule, local_rule, step
from spatial_cut_conflicts import binary_rank

type Pair = tuple[int, int]
ZERO = (0, 0)


def successors(pair: Pair, bit: bool, isolated: bool):
    first, second = pair
    for third in range(4 if isolated else 3):
        if isolated:
            quiet = first & second & third == 0
            total = first.bit_count() + second.bit_count() + third.bit_count()
        else:
            total = first + second + third
            quiet = total != 6
        if quiet and (total == 3) == bit:
            yield second, third


def advance(pool: frozenset[Pair], bit: bool, isolated: bool) -> frozenset[Pair]:
    return frozenset(target for pair in pool for target in successors(pair, bit, isolated))


def guarded_pools(isolated: bool = False) -> list[int]:
    alphabet = 4 if isolated else 3
    initial = advance(advance(frozenset([ZERO]), False, isolated), False, isolated)
    pending = deque([initial])
    seen = {initial}
    while pending:
        pool = pending.popleft()
        if ZERO not in advance(advance(pool, False, isolated), False, isolated):
            raise AssertionError("a prefix cannot be followed by both output guards")
        for bit in (False, True):
            target = advance(pool, bit, isolated)
            if target not in seen:
                seen.add(target)
                pending.append(target)
    return sorted(sum(1 << (first * alphabet + second) for first, second in pool) for pool in seen)


def synthesize(word: tuple[bool, ...], isolated: bool = False) -> Pattern:
    current = {ZERO}
    predecessors = []
    for bit in (False, False, *word, False, False):
        earlier = {}
        for pair in sorted(current):
            for target in successors(pair, bit, isolated):
                earlier.setdefault(target, pair)
        current = set(earlier)
        predecessors.append(earlier)
    pair = ZERO
    heights = []
    for earlier in reversed(predecessors):
        heights.append(pair[1])
        pair = earlier[pair]
    heights.extend((0, 0))
    if isolated:
        return frozenset((column, row) for column, state in enumerate(reversed(heights), start=-3)
                         for i, row in enumerate((0, 2)) if state >> i & 1)
    return frozenset((column, row) for column, height in enumerate(reversed(heights), start=-3)
                     for row in (0, 2)[:height])


def verify_word(word: tuple[bool, ...], isolated: bool = False) -> None:
    initial = synthesize(word, isolated)
    assert all(-1 <= x <= len(word) and y in (0, 2) for x, y in initial)
    expected = frozenset((i, 1) for i, bit in enumerate(word) if bit)
    for rule in (local_rule, highlife_rule):
        after = step(initial, rule=rule)
        if isolated:
            assert after == expected
        else:
            assert frozenset(cell for cell in after if cell[1] == 1) == expected


def isolated_output_count(width: int) -> int:
    length = max(0, width - 2)
    expected = {word for word in product("01", repeat=length)
                if not any(gap in "".join(word) for gap in ("101", "1001"))}
    for rule in (local_rule, highlife_rule):
        actual = set()
        for seed in product((False, True), repeat=width):
            after = step({(i, 1) for i, bit in enumerate(seed) if bit}, rule=rule)
            actual.add(tuple("1" if (x, 0) in after else "0" for x in range(1, length + 1)))
        assert actual == expected
    return len(expected)


def verify_parallel_feedback(copies: int) -> None:
    lower = {(4 * i + offset, 0) for i in range(copies) for offset in range(3)}
    for rule in (local_rule, highlife_rule):
        public = frozenset(cell for cell in step(lower, rule=rule) if cell[1] in (0, 2))
        for mask in range(1 << copies):
            initial = lower | {(4 * i, 2) for i in range(copies) if mask >> i & 1}
            first = step(initial, rule=rule)
            assert frozenset(cell for cell in first if cell[1] in (0, 2)) == public
            second = step(first, rule=rule)
            read = sum(int((4 * i + 2, 0) in second) << i for i in range(copies))
            assert read == ((1 << copies) - 1) ^ mask ^ (mask >> 1)


def shared_row_rank(width: int, rule: Rule) -> int:
    middles = [frozenset((x, 1) for x in range(width) if mask >> x & 1)
               for mask in range(1 << width)]
    rows = []
    for x in range(-2, width + 2):
        sites = ((x - 1, 0), (x, 0), (x + 1, 0))
        for values in product((False, True), repeat=3):
            lower = frozenset(p for p, bit in zip(sites, values) if bit)
            rows.append(sum(int((x, 0) in step(lower | hidden, rule=rule)) << mask
                            for mask, hidden in enumerate(middles)))
    return binary_rank(rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify-up-to", type=int, default=8)
    parser.add_argument("--word", help="binary target word")
    parser.add_argument("--feedback-copies", type=int)
    parser.add_argument("--rank-through", type=int)
    parser.add_argument("--isolated", action="store_true")
    args = parser.parse_args()
    print("Pool masks =", guarded_pools())
    trials = 0
    for width in range(args.verify_up_to + 1):
        for word in product((False, True), repeat=width):
            verify_word(word)
            if args.isolated:
                verify_word(word, isolated=True)
            trials += 1
    print(f"Planar witnesses checked for {trials} words in both rules")
    if args.isolated:
        print("Isolated pool masks =", guarded_pools(isolated=True))
        print(f"Fully isolated witnesses checked for {trials} words in both rules")
        print("Isolated output class counts by width =",
              [isolated_output_count(width) for width in range(args.verify_up_to + 1)])
    if args.feedback_copies is not None:
        verify_parallel_feedback(args.feedback_copies)
        print(f"Verified all {1 << args.feedback_copies} initial states of the feedback family in both rules")
    if args.rank_through is not None:
        for name, rule in (("Life", local_rule), ("HighLife", highlife_rule)):
            ranks = [shared_row_rank(width, rule) for width in range(args.rank_through + 1)]
            print(f"{name} shared-row ranks from width zero = {ranks}")
    if args.word is not None:
        if set(args.word) - {"0", "1"}:
            parser.error("--word must be binary")
        word = tuple(bit == "1" for bit in args.word)
        verify_word(word, isolated=args.isolated)
        print("Input live sites =", sorted(synthesize(word, isolated=args.isolated)))
