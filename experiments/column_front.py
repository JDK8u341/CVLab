"""Compare the conditional advancing column with ordinary planar replay."""

from itertools import product
from random import Random

from cvlab.life import highlife_rule, local_rule, step


def frontier_buffer(rule, context, line, time: int, origin: int, height: int) -> list[bool]:
    first = origin - time
    current = [y in line for y in range(first, origin + height + time)]
    reference = context
    for age in range(time):
        first += 1
        x = age + 1
        current = [
            rule(
                (x, first + i) in reference,
                sum(current[i:i + 3])
                + sum(
                    (x + dx, first + i + dy) in reference
                    for dx, dy in ((0, -1), (0, 1), (1, -1), (1, 0), (1, 1))
                ),
            )
            for i in range(len(current) - 2)
        ]
        reference = step(reference, rule=rule)
    return current


def evolve(rule, seed, time: int):
    for _ in range(time):
        seed = step(seed, rule=rule)
    return seed


def main() -> None:
    rng = Random(258)
    for rule in (local_rule, highlife_rule):
        for time, height in product(range(1, 13), (1, 3, 9)):
            line = {y for y in range(-18, 19) if rng.randrange(3)}
            exterior = {
                (x, y)
                for x, y in product(range(-2, 2 * time + 1), range(-time - 3, height + time))
                if x != 0 and rng.randrange(4) == 0
            }
            plan = frontier_buffer(rule, exterior, line, time, -2, height)
            actual = evolve(rule, exterior | {(0, y) for y in line}, time)
            assert plan == [((time, y) in actual) for y in range(-2, -2 + height)]

            line = set(range(-time, 0)) | set(range(1, height + time + 1))
            blank = evolve(rule, {(0, y) for y in line}, time)
            expected = [
                all(y + offset in line for offset in range(-time, time + 1))
                for y in range(-2, height)
            ]
            assert expected == [((time, y) in blank) for y in range(-2, height)]
        print(f"{rule.__name__}: reference-driven and blank fronts agree through generation 12")


if __name__ == "__main__":
    main()
