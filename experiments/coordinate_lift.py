"""Compute coordinate-observable closure over GF(2) for fixed 3 × 3 boards."""

from collections.abc import Iterator

from cvlab.life import step

SHAPE = (3, 3)
CELLS = tuple((x, y) for y in range(SHAPE[1]) for x in range(SHAPE[0]))
CELL_BITS = {cell: 1 << i for i, cell in enumerate(CELLS)}
STATE_COUNT = 1 << len(CELLS)


def coordinate_rows(*, wrap: bool) -> Iterator[list[int]]:
    successors = []
    for mask in range(STATE_COUNT):
        live = {cell for cell, bit in CELL_BITS.items() if mask & bit}
        successors.append(sum(CELL_BITS[cell] for cell in step(live, shape=SHAPE, wrap=wrap)))

    states = list(range(STATE_COUNT))
    while True:
        yield [sum(1 << i for i, state in enumerate(states) if state & bit)
               for bit in CELL_BITS.values()]
        states = [successors[state] for state in states]


def rank_by_time(*, wrap: bool) -> list[int]:
    basis: dict[int, int] = {}
    ranks: list[int] = []
    for observations in coordinate_rows(wrap=wrap):
        previous_rank = len(basis)
        for row in observations:
            while row:
                pivot = row.bit_length() - 1
                if pivot not in basis:
                    basis[pivot] = row
                    break
                row ^= basis[pivot]
        ranks.append(len(basis))
        if len(basis) == previous_rank:
            return ranks
    raise AssertionError("coordinate rows should continue until the span stabilizes")


if __name__ == "__main__":
    for boundary, wrap in (("dead", False), ("torus", True)):
        print(f"3 × 3 {boundary}, {STATE_COUNT} initial states: ranks {rank_by_time(wrap=wrap)}")
