"""Compare a periodic-track contact schedule with direct planar evolution."""

from itertools import product

from cvlab.life import Cell, Pattern, Rule, step, translate
from stopped_relay_network import INCOMING, OPTION_AT_CUT, RULES, frames


def axis_window(radius: int, origin: int, velocity: int) -> tuple[int, int | None]:
    if velocity < 0:
        origin, velocity = -origin, -velocity
    if velocity == 0:
        return (0, None) if abs(origin) <= radius else (1, 0)
    return -((radius + origin) // velocity), (radius - origin) // velocity


def first_pair(relative: Cell, velocity: Cell) -> int | None:
    candidates = []
    for rx, ry in ((1, 2), (2, 1)):
        x = axis_window(rx, relative[0], velocity[0])
        y = axis_window(ry, relative[1], velocity[1])
        first = max(0, x[0], y[0])
        if all(upper is None or first <= upper for upper in (x[1], y[1])):
            candidates.append(first)
    return min(candidates, default=None)


def stencil_possible(dx: int, dy: int) -> bool:
    return max(abs(dx), abs(dy)) <= 2 and min(abs(dx), abs(dy)) <= 1


def check_intervals() -> None:
    count = 0
    for dx, dy in product(range(-12, 13), repeat=2):
        for vx, vy in product(range(-3, 4), repeat=2):
            brute = next((k for k in range(16) if stencil_possible(dx + k * vx, dy + k * vy)), None)
            assert first_pair((dx, dy), (vx, vy)) == brute, (dx, dy, vx, vy)
            count += 1
    assert first_pair((-10**12, -10**12), (2, 2)) == 5 * 10**11
    assert first_pair((-10, -2), (1, 1)) is None
    print(f"{count} signed position/velocity pairs matched direct checks")


def scheduled(left: list[Pattern], right: list[Pattern]) -> int | None:
    clocks = []
    for phase, (a, b) in enumerate(zip(left, right)):
        for (x, y), (u, v) in product(a, b):
            cycle = first_pair((x - u, y - v), (2, 2))
            if cycle is not None:
                clocks.append(4 * cycle + phase)
    return min(clocks, default=None)


def check_contacts(rule: Rule) -> None:
    for delta, contact, mixed in (((0, -5), 55, 57), ((0, -10), 52, 53)):
        a, b = INCOMING, translate(OPTION_AT_CUT, delta)
        assert scheduled(frames(a, rule, 3), frames(b, rule, 3)) == contact
        joint = a | b
        for time in range(mixed + 1):
            assert (joint == a | b) == (time < mixed)
            if time < mixed:
                a, b, joint = step(a, rule=rule), step(b, rule=rule), step(joint, rule=rule)
        if delta == (0, -10):
            after = frames(joint, rule, 8)[4:]
            assert len(after[0]) == 5 and after[4] == translate(after[0], (1, 1))
    print(f"{rule.__name__}: contact bounds, first mixed updates, and re-emission reproduced")


def check_triple_contact(rule: Rule) -> None:
    seeds = (
        frozenset({(-1, 2), (-1, 3), (0, 1), (0, 2), (1, 3)}),
        frozenset({(1, -2), (1, -1), (2, -3), (2, -2), (3, -1)}),
        frozenset({(-3, -1), (-2, -3), (-2, -2), (-1, -2), (-1, -1)}),
    )
    for seed, drift in zip(seeds, ((-1, -1), (-1, -1), (1, -1))):
        assert frames(seed, rule, 4)[4] == translate(seed, drift)
    separate = [step(seed, rule=rule) for seed in seeds]
    for first, second in ((0, 1), (0, 2), (1, 2)):
        assert step(seeds[first] | seeds[second], rule=rule) == separate[first] | separate[second]
    expected = frozenset().union(*separate)
    assert (0, 0) not in expected
    assert step(frozenset().union(*seeds), rule=rule) == expected | {(0, 0)}
    print(f"{rule.__name__}: three pair tests passed, with one extra birth in the joint update")


if __name__ == "__main__":
    check_intervals()
    for rule in RULES:
        check_contacts(rule)
        check_triple_contact(rule)
