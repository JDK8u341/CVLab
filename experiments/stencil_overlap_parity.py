"""Compute the parity recurrence of overlapping vertical preimage windows."""

from collections.abc import Callable
from itertools import product

from cvlab.life import Rule, highlife_rule, local_rule, step
from stencil_interfaces import read, row_preimage_tables, update_stencil_row

STATE_COUNT = 1024
BLOCK = (2, 2, 0)


def transitions(rule: Rule, want: int) -> tuple[int, ...]:
    outputs = [0] * STATE_COUNT
    for a, b, c in product(range(32), repeat=3):
        if update_stencil_row(rule, a, b, c) == want:
            outputs[32 * a + b] |= 1 << (32 * b + c)
    return tuple(outputs)


def transfer(table: tuple[int, ...], vector: int) -> int:
    output = 0
    while vector:
        low = vector & -vector
        output ^= table[low.bit_length() - 1]
        vector ^= low
    return output


def recurrence(advance: Callable[[int], int], start: int) -> tuple[list[int], list[int]]:
    basis: dict[int, tuple[int, int]] = {}
    states = []
    state = start
    for age in range(STATE_COUNT + 1):
        reduced, combination = state, 1 << age
        while reduced:
            highest = reduced.bit_length() - 1
            prior = basis.get(highest)
            if prior is None:
                basis[highest] = (reduced, combination)
                break
            reduced ^= prior[0]
            combination ^= prior[1]
        if not reduced:
            terms = [index for index in range(age) if combination & (1 << index)]
            regenerated = 0
            for index in terms:
                regenerated ^= states[index]
            assert regenerated == state
            return states, terms
        states.append(state)
        state = advance(state)
    raise AssertionError("the sequence must have a dependency in its ambient dimension")


def verify_gap_construction(rule: Rule) -> None:
    seam = (0, 6)
    bases = ((8, 0, 0, 6), (7, 0, 6))
    empty = (0, 6)

    def output_rows(appended: tuple[int, ...]) -> tuple[int, ...]:
        rows = seam + appended
        assert rows[-2:] == seam
        return tuple(update_stencil_row(rule, *rows[i:i + 3]) for i in range(len(appended)))

    assert output_rows(bases[0]) == (2, 2, 0, 0)
    assert output_rows(bases[1]) == BLOCK
    assert output_rows(empty) == (0, 0)
    gaps = (3, 4, 17, 32, 5, 3)
    rows = seam
    anchors = []
    next_center = 2
    for gap in gaps:
        short = bases[gap % 2]
        rows += short + empty * ((gap - len(short)) // 2)
        anchors.append((0, next_center))
        next_center += gap
    seed = {(x - 2, y) for y, row in enumerate(rows) for x in range(5) if row & (1 << x)}
    successor = step(seed, rule=rule)
    assert all(read(successor, anchor) == 258 for anchor in anchors)


def check(rule: Rule) -> None:
    first = transitions(rule, 2)
    last = transitions(rule, 0)

    def advance(vector: int) -> int:
        return transfer(last, transfer(first, transfer(first, vector)))

    start = (1 << STATE_COUNT) - 1
    prefix, terms = recurrence(advance, start)
    order = len(prefix)
    parity = [value.bit_count() & 1 for value in prefix]
    for index in range(order, order + 36):
        parity.append(sum(parity[index - order + shift] for shift in terms) & 1)
    actual = start
    for want in parity:
        assert actual.bit_count() & 1 == want
        actual = advance(actual)

    counts = [sum(map(sum, row_preimage_tables(rule, BLOCK * windows)[-1])) for windows in (1, 2, 3)]
    assert [count & 1 for count in counts] == parity[1:4] == [1, 1, 1]
    verify_gap_construction(rule)
    print(f"{rule.__name__}: row-pair recurrence order {order}, shifts {terms}")
    print(f"  overlap of two rows, exact counts for one to three windows: {counts}")
    print("  first twelve parities:", parity[1:13])
    print("  one common seam permits independently chosen gaps of at least three")


if __name__ == "__main__":
    check(local_rule)
    check(highlife_rule)
