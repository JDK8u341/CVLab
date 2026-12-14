"""Cross-check the second-front dimer clock against full planar updates.

The leading row is solid only on the backward cone. Random deeper rows
and live cells in the exterior just outside the allowed cone are legal.
"""

from itertools import product
from random import Random

from cvlab.life import highlife_rule, local_rule, step


def clock(bits: tuple[bool, ...]) -> bool:
    """Distance to a *site* in an equal pair, not to a pair midpoint."""
    t = len(bits) // 2
    delay = min(
        (abs(i - t) for j, (a, b) in enumerate(zip(bits, bits[1:]))
         if a == b for i in (j, j + 1)),
        default=t,
    )
    return bits[t] ^ bool((t - delay) % 2)


def check(bits, rule, rng, deep):
    t = len(bits) // 2
    x, origin = rng.randint(-9, 9), rng.randint(-9, 9)
    left, right = x - t, x + t
    cells = {(i, origin) for i in range(left, right + 1)}
    cells.update((left + j, origin + 1) for j, b in enumerate(bits) if b)
    if deep:
        # These are deliberately NOT restricted to two rows or a
        # globally blank half-plane.
        for i in range(left - 2, right + 3):
            for y in range(origin - 2*t - 1, origin + 9):
                if left <= i <= right and origin + 1 - 2*t <= y <= origin + 1:
                    continue
                if rng.randrange(4) == 0:
                    cells.add((i, y))
        cells.update(((left - 1, origin - 1), (x, origin - 2*t), (x, origin + 2)))
    for _ in range(t):
        cells = step(cells, rule=rule)
    got = (x, origin - t + 1) in cells
    assert got == clock(bits), (rule.__name__, bits, origin, x, deep, got)
    return got


def main():
    for rule in (local_rule, highlife_rule):
        rng = Random(73199)
        exhaustive = random = endpoints = 0
        for t in range(5):
            for bits in product((False, True), repeat=2*t + 1):
                check(bits, rule, rng, False)
                exhaustive += 1
        for t in (*range(9), 11, 13, 17, 21):
            for _ in range(4):
                bits = tuple(bool(rng.getrandbits(1)) for _ in range(2*t + 1))
                check(bits, rule, rng, True)
                random += 1
            if t:
                stripe = tuple((i-t) % 2 == 0 for i in range(2*t+1))
                assert check(stripe, rule, rng, True)
                assert not check((*stripe[:-1], not stripe[-1]), rule, rng, True)
                assert not check((not stripe[0], *stripe[1:]), rule, rng, True)
                endpoints += 3
        print(f"{rule.__name__}: {exhaustive} exhaustive, {random} random planar, "
              f"{endpoints} edge controls")


if __name__ == "__main__":
    main()
