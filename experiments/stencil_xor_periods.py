"""Find XOR periods by local projections of an accepted strip language."""

from argparse import ArgumentParser
from collections.abc import Iterable
from functools import cache
from itertools import product

from cvlab.life import Rule, highlife_rule, local_rule
from stencil_interfaces import update_stencil_row

ROWS = range(32)
SEAMS = frozenset(range(1024))
BLOCK = (2, 2, 0)


def allowed_triples(rule: Rule) -> list[list[int]]:
    by_output = [[] for _ in range(8)]
    for a, b, c in product(ROWS, repeat=3):
        by_output[update_stencil_row(rule, a, b, c)].append(a | (b << 5) | (c << 10))
    return by_output


def extendable_triples(allowed: list[list[int]], word: tuple[int, ...]) -> list[frozenset[int]]:
    before = [SEAMS]
    for output in word:
        before.append(frozenset(t >> 5 for t in allowed[output] if t & 1023 in before[-1]))
    after = SEAMS
    projections = []
    for i in reversed(range(len(word))):
        projection = frozenset(t for t in allowed[word[i]] if t & 1023 in before[i] and t >> 5 in after)
        projections.append(projection)
        after = frozenset(t & 1023 for t in projection)
    return projections[::-1]


@cache
def translations(projection: frozenset[int]) -> tuple[int, ...]:
    if not projection:
        return tuple(range(32768))
    if len(projection) % 2:
        return (0,)
    first = min(projection)
    candidates = {first ^ t for t in projection}
    for triple in sorted(projection):
        candidates = {delta for delta in candidates if triple ^ delta in projection}
        if len(candidates) == 1:
            break
    return tuple(sorted(candidates))


def period_count(projections: list[frozenset[int]]) -> int:
    counts = dict.fromkeys(SEAMS, 1)
    for projection in projections:
        after: dict[int, int] = {}
        for delta in translations(projection):
            prior = counts.get(delta & 1023, 0)
            if prior:
                following = delta >> 5
                after[following] = after.get(following, 0) + prior
        counts = after
    return sum(counts.values())


def advance_seams(triples: Iterable[int], states: frozenset[int], *, backward: bool) -> frozenset[int]:
    if backward:
        return frozenset(t & 1023 for t in triples if t >> 5 in states)
    return frozenset(t >> 5 for t in triples if t & 1023 in states)


def advance_block(allowed: list[list[int]], states: frozenset[int], *, backward: bool) -> frozenset[int]:
    for output in reversed(BLOCK) if backward else BLOCK:
        states = advance_seams(allowed[output], states, backward=backward)
    return states


def stabilization(allowed: list[list[int]], *, backward: bool) -> int:
    states = SEAMS
    for depth in range(len(SEAMS) + 1):
        next_states = advance_block(allowed, states, backward=backward)
        assert next_states <= states
        if next_states == states:
            return depth
        states = next_states
    raise AssertionError("the decreasing sequence of seam sets must stabilize")


def check_all_lengths(allowed: list[list[int]]) -> tuple[int, int, int]:
    left = stabilization(allowed, backward=False)
    right = stabilization(allowed, backward=True)
    bound = left + 1 + right
    # A local triple sees its block phase, the reachable seam from the
    # preceding blocks, and the co-reachable seam from the following blocks.
    # Truncating the block counts at their fixed points preserves these sets.
    # Each resulting profile therefore occurs at a length up to bound.
    profiles = {
        projection
        for windows in range(1, bound + 1)
        for projection in extendable_triples(allowed, BLOCK * windows)
    }
    for projection in profiles:
        assert translations(projection) == (0,)
        # A period flipping this bit would exchange the zero and one
        # slices bijectively. A single unequal count rules out that bit.
        assert all(2 * sum(bool(triple & (1 << bit)) for triple in projection) != len(projection)
                   for bit in range(15))
    return left, right, bound


def check_mixed_gaps(allowed: list[list[int]], left: int, right: int) -> None:
    # At a block boundary with a free row, both directions recover the
    # full seam. Hence mixed gaps use the same profiles as pure runs of
    # gap three. At gaps four and five the constrained triples still
    # cover every input row.
    all_triples = range(32768)
    for backward, depth in ((False, left), (True, right)):
        states = SEAMS
        for _ in range(depth + 1):
            states = advance_block(allowed, states, backward=backward)
            assert advance_seams(all_triples, states, backward=backward) == SEAMS

    wildcard = len(allowed)
    extended = [*allowed, list(all_triples)]
    word = BLOCK
    for gap in (4, 3, 5, 4, 5, 3):
        word += (wildcard,) * (gap - 3) + BLOCK
    assert period_count(extendable_triples(extended, word)) == 1


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--windows", type=int, default=12)
    last = parser.parse_args().windows
    for rule in (local_rule, highlife_rule):
        allowed = allowed_triples(rule)
        left, right, bound = check_all_lengths(allowed)
        print(f"{rule.__name__}: stabilization at {left} forward and {right} backward blocks")
        print(f"  tested all local profiles using lengths 1 through {bound}")
        print("  every local profile has unequal zero and one counts at all 15 bits")
        check_mixed_gaps(allowed, left, right)
        print("  free rows reset both seam scans for mixed gaps of length 3, 4 and 5")
        observed = []
        for n in range(1, last + 1):
            projections = extendable_triples(allowed, BLOCK * n)
            count = period_count(projections)
            observed.append(count)
        print(f"  XOR period counts for one to {last} windows: {observed}")


if __name__ == "__main__":
    main()
