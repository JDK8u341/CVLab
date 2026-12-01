"""Compare four-state column transfers with direct finite column assignments."""

from itertools import product
from random import Random


def segment(allowed: list[int]) -> tuple[int, ...]:
    # Row identity is the bit mask of reachable right endpoint states.
    states = [1 << i for i in range(4)]
    for mask in allowed:
        following = [0] * 4
        for start, reached in enumerate(states):
            for old, bit in product(range(4), range(2)):
                if reached >> old & 1 and mask >> (old.bit_count() + bit) & 1:
                    following[start] |= 1 << ((old >> 1) | (bit << 1))
        states = following
    return tuple(states)


def brute(allowed: list[int]) -> tuple[int, ...]:
    states = [0] * 4
    width = len(allowed) + 2
    for word in range(1 << width):
        if all(mask >> ((word >> j) & 7).bit_count() & 1 for j, mask in enumerate(allowed)):
            states[word & 3] |= 1 << (word >> (width - 2))
    return tuple(states)


def join(left: tuple[int, ...], right: tuple[int, ...]) -> tuple[int, ...]:
    rows = []
    for middles in left:
        union = 0
        for i in range(4):
            if middles >> i & 1:
                union |= right[i]
        rows.append(union)
    return tuple(rows)


def main() -> None:
    rng = Random(258)
    for height in range(8):
        for _ in range(64):
            constraints = [rng.randrange(16) for _ in range(height)]
            expected = brute(constraints)
            assert segment(constraints) == expected
            for cut in range(height + 1):
                assert join(segment(constraints[:cut]), segment(constraints[cut:])) == expected
    print("Verified 512 transfer tables and all of their splits against physical columns")

    for height in range(1, 65):
        parity = [5] * height
        assert segment(parity)[0] & 0b1110 == 0
        for index in range(height):
            allowed = parity[:index] + [15] + parity[index + 1:]
            assert segment(allowed)[0] & 0b1110
    print("Every single-row deletion resolves the endpoint conflict through height 64")


if __name__ == "__main__":
    main()
