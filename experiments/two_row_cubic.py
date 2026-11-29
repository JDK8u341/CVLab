"""Compare the cubic orbit with all cubic functions of the next board."""

import argparse
from itertools import combinations
from math import comb

from two_row_lift import insert
from two_row_low_degree import packed_step, spectrum


def cubic_pullback_dimension(width: int) -> tuple[int, int, int]:
    """Return the count of sparse images, constraint rank, and remaining rank."""
    successors = [packed_step(width, state) for state in range(1 << (2 * width))]
    degree = min(3, width)
    sparse_images = {
        target for state, target in enumerate(successors)
        if sum(bool(state & (3 << (2 * column))) for column in range(width)) <= degree
    } - {0}
    labels = {target: 1 << i for i, target in enumerate(sorted(sparse_images))}

    # Expand each anchored Möbius component of order at most three. Restricting
    # to k columns occurs once for each retained component containing those k.
    masks = [sum(3 << (2 * column) for column in subset)
             for k in range(degree + 1)
             if sum(comb(width - k, j) for j in range(degree - k + 1)) % 2
             for subset in combinations(range(width), k)]
    first: dict[int, int] = {}
    equations: dict[int, tuple[int, int]] = {}
    for state, target in enumerate(successors):
        value = 0
        for mask in masks:
            image = successors[state & mask]
            if image:
                value ^= labels[image]
        # Equal successors must produce equal reconstructed readouts.
        insert(equations, value ^ first.setdefault(target, value), 0)
    return len(labels), len(equations), len(labels) - len(equations)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-width", type=int, default=8)
    args = parser.parse_args()
    for width in range(3, args.max_width + 1):
        _, layers = spectrum(width)
        positive_cubic = sum(layers[2:4])
        sparse, constraints, pullback = cubic_pullback_dimension(width)
        assert positive_cubic <= pullback
        print(f"Width {width}: {sparse} sparse images, {constraints} constraints, "
              f"pullback dimension {pullback}, orbit dimension {positive_cubic}.", flush=True)
