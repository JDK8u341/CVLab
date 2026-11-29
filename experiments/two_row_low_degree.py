"""Extend the two-row filtration experiment using bit-packed Möbius transforms."""

import argparse
from collections.abc import Iterable
from itertools import product

from cvlab.life import local_rule
from two_row_lift import basis_of, degree_ranks, insert, orbit_rows


def pack_indices(size: int, indices: Iterable[int]) -> int:
    row = bytearray((size + 7) // 8)
    for index in indices:
        row[index >> 3] |= 1 << (index & 7)
    return int.from_bytes(row, "little")


def ternary_step(counts: tuple[int, ...]) -> tuple[int, ...]:
    padded = (0, *counts, 0)
    return tuple(2 if total == 3 else count if total == 4 else 0
                 for count, total in zip(counts, map(sum, zip(padded, padded[1:], padded[2:]))))


def packed_step(width: int, word: int) -> int:
    columns = [(word >> (2 * i)) & 3 for i in range(width)]
    counts = [0, *(column.bit_count() for column in columns), 0]
    return sum((3 if total == 3 else column if total == 4 else 0) << (2 * i)
               for i, (column, total) in enumerate(zip(columns, map(sum, zip(counts, counts[1:], counts[2:])))))


def spectrum(width: int) -> tuple[int, list[int]]:
    size = 1 << (2 * width)
    transitions = [packed_step(width, word) for word in range(size)]
    states = list(range(size))
    orbit: dict[int, tuple[int, int]] = {}
    horizon = 0
    while True:
        previous = len(orbit)
        for bit in range(2 * width):
            row = pack_indices(size, (s for s, state in enumerate(states) if state & (1 << bit)))
            insert(orbit, row, 0)
        if len(orbit) == previous:
            break
        states = [transitions[state] for state in states]
        horizon += 1
    masks = [pack_indices(size, (i for i in range(size) if i & (1 << bit) == 0))
             for bit in range(2 * width)]
    polynomial_rows = []
    for row, _ in orbit.values():
        for bit, mask in enumerate(masks):
            row ^= (row & mask) << (1 << bit)
        polynomial_rows.append(row)
    degrees = [sum(bool(i & (3 << (2 * column))) for column in range(width)) for i in range(size)]
    image_ranks = [len(orbit)]
    for cutoff in range(width):
        high = pack_indices(size, (i for i, degree in enumerate(degrees) if degree > cutoff))
        image_ranks.append(len(basis_of([row & high for row in polynomial_rows])))
    image_ranks.append(0)
    return horizon, [a - b for a, b in zip(image_ranks, image_ranks[1:])]


def pair_features(counts: tuple[int, ...]) -> int:
    width = len(counts)
    adjacent = sum(1 << i for i in range(width - 1) if counts[i] + counts[i + 1] >= 3)
    gap = sum(1 << (width - 1 + i) for i in range(width - 2) if counts[i] + counts[i + 2] == 3)
    return adjacent | gap


def check_collision_templates(width: int) -> int:
    dimension = 2 * width - 3
    repeated = [(offset, (0, 1, 2, 0), (1, 1, 1, 1), offset + 1) for offset in range(width - 3)]
    repeated.extend((offset, (1, 0, 2), (1, 1, 1), width - 1 + offset) for offset in range(width - 2))
    for offset, left, right, bit in repeated:
        pad = (0,) * (width - offset - len(left))
        u, v = (0,) * offset + left + pad, (0,) * offset + right + pad
        assert ternary_step(u) == ternary_step(v)
        assert pair_features(u) ^ pair_features(v) == 1 << bit
    return dimension - len(repeated)


def check_against_reference(width: int, layers: list[int]) -> None:
    levels, rank = orbit_rows(width, local_rule)
    rows = [row for level in levels[:-1] for row in level]
    columns = [(1 << i) | (1 << (width + i)) for i in range(width)]
    assert degree_ranks(rows, width, columns, rank) == layers


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-width", type=int, default=9)
    args = parser.parse_args()
    for width in range(3, args.max_width + 1):
        horizon, layers = spectrum(width)
        assert layers[:3] == [0, 2 * width, 2]
        if width <= 6:
            check_against_reference(width, layers)
        candidates = check_collision_templates(width)
        print(f"Width {width}: plateau at {horizon}, degree layers {layers}, "
              f"pair features remaining after template constraints {candidates}.", flush=True)
