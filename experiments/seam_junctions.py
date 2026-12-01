"""Compare nested branch messages with explicit two-bit state assignments."""

from itertools import product
from random import Random

from cvlab.life import highlife_rule, local_rule, step

from contiguous_seam_codes import probe
from seam_count_transfer import brute, segment


def message(allowed, branches, tables):
    result = allowed
    for rows, child_allowed, children in branches:
        child = message(child_allowed, children, tables)
        table = tables(rows)
        result &= sum(1 << root for root in range(4) if table[root] & child)
    return result


def explicit(allowed, branches, tables):
    def unfold(root, children):
        constraints = []
        for rows, child_allowed, subbranches in children:
            index = len(nodes)
            nodes.append(child_allowed)
            constraints.append((root, index, tables(rows)))
            constraints.extend(unfold(index, subbranches))
        return constraints

    nodes = [allowed]
    constraints = unfold(0, branches)
    result = 0
    for values in product(range(4), repeat=len(nodes)):
        if all(mask >> pair & 1 for mask, pair in zip(nodes, values)) and all(
            table[values[parent]] >> values[child] & 1 for parent, child, table in constraints
        ):
            result |= 1 << values[0]
    return result


def physical_table(rule, allowed):
    states = [0] * 4
    height = len(allowed)
    for word in range(1 << (height + 2)):
        port = {(0, i - 1) for i in range(height + 2) if word >> i & 1}
        if all(
            any(
                (1, row) in step(port | probe(1, row, count), rule=rule)
                for count in range(4) if mask >> count & 1
            )
            for row, mask in enumerate(allowed)
        ):
            states[word & 3] |= 1 << (word >> height)
    return tuple(states)


def main() -> None:
    rng = Random(258)
    for rule in (local_rule, highlife_rule):
        tables = lambda rows: physical_table(rule, rows)
        for _ in range(24):
            rows = lambda: [rng.randrange(16) for _ in range(rng.randrange(1, 4))]
            root_allowed = rng.randrange(16)
            branches = [(rows(), rng.randrange(16), [(rows(), rng.randrange(16), [])]),
                        (rows(), rng.randrange(16), [])]
            assert message(root_allowed, branches, segment) == explicit(root_allowed, branches, tables)
        exclusions = [([5], 15 ^ (1 << p), []) for p in range(4)]
        assert message(15, exclusions, segment) == explicit(15, exclusions, tables) == 0
        for i in range(4):
            remaining = exclusions[:i] + exclusions[i + 1:]
            actual = explicit(15, remaining, tables)
            assert actual.bit_count() == 1
        for size in range(1, 4):
            counts = [rng.randrange(16) for _ in range(size)]
            assert tables(counts) == brute(counts)
        print(f"{rule.__name__}: 24 nested trees and all deletions of a four-branch conflict")


if __name__ == "__main__":
    main()
