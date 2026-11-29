"""Cross-check integer seam signatures and an interacting four-slot Life frame."""

from collections.abc import Iterator
from itertools import pairwise, product

from cvlab.life import Rule, highlife_rule, local_rule, step, translate


def column_counts(bits: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(a + b + c for a, b, c in zip(bits, bits[1:], bits[2:]))


def matching_columns(counts: tuple[int, ...]) -> Iterator[tuple[int, ...]]:
    for a, b in product(range(2), repeat=2):
        column = [a, b]
        for count in counts:
            new_bit = count - column[-1] - column[-2]
            if not 0 <= new_bit <= 1:
                break
            column.append(new_bit)
        else:
            yield tuple(column)


def compare_counts(maximum: int = 8) -> None:
    pairs = {column_counts(bits) for bits in product(range(2), repeat=4)}
    for length in range(1, maximum + 1):
        known = {column_counts(bits) for bits in product(range(2), repeat=length + 2)}
        residue_sizes = [len(range(residue, length + 2, 3)) for residue in range(3)]
        expected = 2 ** (length + 2) - sum(2 ** size for size in residue_sizes) + 2
        assert len(known) == expected
        pair_answers = independent_answers = 0
        for word in product(range(4), repeat=length):
            actual = tuple(matching_columns(word))
            assert bool(actual) == (word in known)
            assert all(column_counts(witness) == word for witness in actual)
            if all(pair in pairs for pair in pairwise(word)):
                pair_answers += 1
                independent_answers += not actual
        print(f"{length} counts: {len(known)} realizable, {pair_answers} pass the adjacent-pair test, "
              f"{independent_answers} false positives.")


def seam_probe_outputs(bits: tuple[int, ...], rule: Rule) -> tuple[tuple[bool, bool], ...]:
    outside = frozenset((-1, y - 1) for y, alive in enumerate(bits) if alive)
    outputs = []
    for y in range(len(bits) - 2):
        target = (0, y)
        one_cell = outside | {target}
        outputs.append((target in step(one_cell, rule=rule),
                        target in step(one_cell | {(1, y)}, rule=rule)))
    return tuple(outputs)


def compare_contextual_seam(maximum: int = 6) -> None:
    for name, rule in (("Life", local_rule), ("HighLife", highlife_rule)):
        sizes = []
        for length in range(1, maximum + 1):
            pairs = {(column_counts(bits), seam_probe_outputs(bits, rule))
                     for bits in product(range(2), repeat=length + 2)}
            assert all(outputs == tuple((bool(count & 2), bool((count >> 1) ^ (count & 1)))
                                        for count in counts) for counts, outputs in pairs)
            signatures = {counts for counts, _ in pairs}
            observations = {outputs for _, outputs in pairs}
            assert len(pairs) == len(signatures) == len(observations)
            sizes.append(len(observations))
        print(f"{name} one-step contextual classes at lengths 1–{maximum}: {sizes}.")


def compare_glider() -> None:
    seed = translate({(1, 0), (2, 1), (0, 2), (1, 2), (2, 2)}, (-4, -4))
    block = {(0, 0), (1, 0), (0, 1), (1, 1)}
    sites = tuple(product((-20, 20), (-6, 6)))
    for chosen in product((False, True), repeat=len(sites)):
        still = frozenset().union(*(translate(block, p) for p, used in zip(sites, chosen) if used))
        joint, crossing = seed | still, seed
        for t in range(41):
            assert joint == crossing | still
            if t == 8:
                assert len({(x < 0, y < 0) for x, y in crossing}) == 4
            joint = step(joint)
            crossing = step(crossing)
    print("Life glider and independently selected quadrant blocks: 16 choices × 41 phases agree.")


if __name__ == "__main__":
    compare_counts()
    compare_contextual_seam()
    compare_glider()
