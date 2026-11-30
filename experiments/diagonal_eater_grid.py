"""Replay periodic glider arrivals on lanes with and without absorbers."""

from itertools import product

from cvlab.life import Pattern, Rule, highlife_rule, local_rule, step, translate
from diagonal_glider_grid import GLIDER, alignment

EATER = frozenset({(3, 4), (3, 5), (4, 4), (4, 6), (5, 6), (6, 6), (6, 7)})
LANES = range(-3, 4)
EQUIPPED = {-3, -2, 0, 2}
ROWS = range(-8, 5)
TICKS = 160


def offset(lane: int, distance: int = 0) -> tuple[int, int]:
    base = alignment(lane) + distance
    return 7 * lane + base, base


def symbolic(
    time: int, payload: set[tuple[int, int]], gliders: list[Pattern], collisions: list[Pattern],
) -> Pattern:
    clock, phase = divmod(time, 4)
    active_contact = {lane for lane, row in payload if 4 * row + clock == 0}
    live = {point for lane in EQUIPPED
            for point in translate(collisions[phase] if lane in active_contact else EATER, offset(lane))}
    for lane, row in payload:
        distance = 4 * row + clock
        if lane not in EQUIPPED or distance < 0:
            live.update(translate(gliders[phase], offset(lane, distance)))
    return frozenset(live)


def check(rule: Rule, payload: set[tuple[int, int]]) -> None:
    gliders = [GLIDER]
    collisions = [GLIDER | EATER]
    for _ in range(3):
        gliders.append(step(gliders[-1], rule=rule))
        collisions.append(step(collisions[-1], rule=rule))
    assert step(collisions[-1], rule=rule) == EATER == step(EATER, rule=rule)
    initial = frozenset().union(*(translate(EATER, offset(lane)) for lane in EQUIPPED), *(
        translate(GLIDER, offset(lane, 4 * row)) for lane, row in payload
        if lane not in EQUIPPED or row <= 0
    ))
    actual = initial
    contacts = 0
    for time in range(TICKS + 1):
        assert actual == symbolic(time, payload, gliders, collisions), (rule.__name__, time)
        if time % 16 == 1:
            row = -(time // 16)
            for lane in LANES:
                sensor = next(iter(translate({(3, 3)}, offset(lane))))
                expected = lane in EQUIPPED and (lane, row) in payload
                assert (sensor in actual) == expected
                contacts += expected
        if time < TICKS:
            actual = step(actual, rule=rule)
    print(f"{rule.__name__}: {TICKS + 1} whole-plane configurations agree, {contacts} contact births")


def main() -> None:
    dense = set(product(LANES, ROWS))
    intermittent = {(i, j) for i, j in dense if (i * j + i - 2 * j) % 7 < 4}
    for rule in (local_rule, highlife_rule):
        check(rule, dense)
        check(rule, intermittent)


if __name__ == "__main__":
    main()
