"""Reproduce the middle-row automaton and check its planar witnesses."""

import argparse
from collections import deque
from functools import cache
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


def gap_free_words(length: int) -> list[tuple[str, ...]]:
    return [word for word in product("01", repeat=length)
            if not any(gap in "".join(word) for gap in ("101", "1001"))]


def isolated_output_count(width: int) -> int:
    length = max(0, width - 2)
    expected = set(gap_free_words(length))
    for rule in (local_rule, highlife_rule):
        actual = set()
        for seed in product((False, True), repeat=width):
            after = step({(i, 1) for i, bit in enumerate(seed) if bit}, rule=rule)
            actual.add(tuple("1" if (x, 0) in after else "0" for x in range(1, length + 1)))
        assert actual == expected
    return len(expected)


def quiet_future_ranks(width: int, steps: int, rule: Rule) -> list[int]:
    words = gap_free_words(max(0, width - 2))
    states = [frozenset((x, y) for x, value in enumerate(word, 1) if value == "1" for y in range(3))
              for word in words]
    observations = []
    ranks = []
    for tick in range(steps + 1):
        columns = {x for board in states for x, y in board if y == 0}
        observations.extend(sum(int((x, 0) in board) << i for i, board in enumerate(states))
                            for x in sorted(columns))
        ranks.append(binary_rank(observations))
        if tick < steps:
            states = [step(board, rule=rule) for board in states]
    return ranks


def fifth_generation_terms(rule: Rule) -> list[tuple[int, ...]]:
    """Expand the fifth-generation readout on the allowed seven-column words."""
    masks = [sum(int(bit) << i for i, bit in enumerate(word)) for word in gap_free_words(7)]
    coefficients = []
    for mask in sorted(masks, key=lambda value: (value.bit_count(), value)):
        board = frozenset((i - 3, y) for i in range(7) if mask >> i & 1 for y in range(3))
        for _ in range(3):
            board = step(board, rule=rule)
        previous = sum((term & mask) == term for term in coefficients) % 2
        if ((0, 0) in board) != bool(previous):
            coefficients.append(mask)
    return [tuple(i - 3 for i in range(7) if term >> i & 1) for term in coefficients]


def verify_diagonal_gaps(gaps: int, word: tuple[bool, ...]) -> None:
    pair = synthesize(word, isolated=True)
    source = frozenset((x, 2 * i) for i in range(gaps + 1) for x, y in pair if y == 2 * (i % 2))
    target = frozenset((x, 2 * i + 1) for i in range(gaps) for x, bit in enumerate(word) if bit)
    for rule in (local_rule, highlife_rule):
        assert step(source, rule=rule) == target


def verify_quiet_rule_separation() -> None:
    source = synthesize((True,) * 9, isolated=True)
    common = frozenset((x, y) for x in range(1, 8) for y in range(3))
    for rule, expected in ((local_rule, False), (highlife_rule, True)):
        second = step(step(source, rule=rule), rule=rule)
        assert second == common
        after = second
        for _ in range(4):
            after = step(after, rule=rule)
        assert ((4, 0) in after) == expected


def joint_prefix_levels(through: int) -> list[tuple[int, int, tuple[int, ...] | None]]:
    """Check joint outputs of three parent slots on all words through a finite length."""
    table = [[0] * 4 for _ in range(64)]
    for first, second, third in product(range(8), repeat=3):
        if first & second & third:
            continue
        start = first, second, third
        lower = sum((column & 3).bit_count() for column in start) == 3
        upper = sum((column >> 1).bit_count() for column in start) == 3
        table[8 * first + second][lower + 2 * upper] |= 1 << (8 * second + third)

    @cache
    def move(pool: int, label: int) -> int:
        target = 0
        while pool:
            first = pool & -pool
            target |= table[first.bit_length() - 1][label]
            pool ^= first
        return target

    frontier = {move(move(1, 0), 0): ()}
    levels = []
    for length in range(through + 1):
        excluded = next((word for pool, word in frontier.items() if not move(move(pool, 0), 0) & 1), None)
        levels.append((length, len(frontier), excluded))
        if excluded is not None or length == through:
            break
        frontier = {move(pool, label): word + (label,) for pool, word in frontier.items() for label in range(4)}
    return levels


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
    parser.add_argument("--future-width", type=int)
    parser.add_argument("--future-steps", type=int, default=10)
    parser.add_argument("--fifth-polynomial", action="store_true")
    parser.add_argument("--diagonal-gaps", type=int)
    parser.add_argument("--joint-through", type=int)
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
        verify_quiet_rule_separation()
        print("Verified the common second-generation state and the sixth-generation rule separation")
    if args.feedback_copies is not None:
        verify_parallel_feedback(args.feedback_copies)
        print(f"Verified all {1 << args.feedback_copies} initial states of the feedback family in both rules")
    if args.rank_through is not None:
        for name, rule in (("Life", local_rule), ("HighLife", highlife_rule)):
            ranks = [shared_row_rank(width, rule) for width in range(args.rank_through + 1)]
            print(f"{name} shared-row ranks from width zero = {ranks}")
    if args.future_width is not None:
        for name, rule in (("Life", local_rule), ("HighLife", highlife_rule)):
            ranks = quiet_future_ranks(args.future_width, args.future_steps, rule)
            print(f"{name} quiet-family cumulative ranks from generation two = {ranks}")
    if args.fifth_polynomial:
        for name, rule in (("Life", local_rule), ("HighLife", highlife_rule)):
            print(f"{name} fifth-generation monomial supports = {fifth_generation_terms(rule)}")
    if args.joint_through is not None:
        print("Joint prefixes (length, distinct pools, excluded representative) =",
              joint_prefix_levels(args.joint_through))
    if args.word is not None:
        if set(args.word) - {"0", "1"}:
            parser.error("--word must be binary")
        word = tuple(bit == "1" for bit in args.word)
        verify_word(word, isolated=args.isolated)
        print("Input live sites =", sorted(synthesize(word, isolated=args.isolated)))
        if args.diagonal_gaps is not None:
            verify_diagonal_gaps(args.diagonal_gaps, word)
            print(f"Verified {args.diagonal_gaps} simultaneously isolated copies of the requested word")
