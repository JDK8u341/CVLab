"""Compare the clocked stopped network with whole-plane simulation."""

from itertools import product

from cvlab.life import Cell, Pattern, Rule, step, translate
from unbounded_glider_chain import (
    BITS, CONTACT, EXIT_SHIFT, INCOMING, OPTION_AT_CUT, RETURN_EATER, RULES,
    original_source, relay_seeds, return_devices,
)

STOP = translate(RETURN_EATER, (-32, -32))
NEXT_STOP = translate(STOP, EXIT_SHIFT)


def frames(seed: Pattern, rule: Rule, last: int) -> list[Pattern]:
    layers = [seed]
    for _ in range(last):
        layers.append(step(layers[-1], rule=rule))
    return layers


def orbit(phases: list[Pattern], clock: int, drift: int, anchor: Cell) -> Pattern:
    cycles, phase = divmod(clock, 4)
    return translate(phases[phase], tuple(coordinate + drift * cycles for coordinate in anchor))


def station_plan(gaps: tuple[int, ...], start: int, anchor: Cell) -> list[tuple[int, Cell, int]]:
    x, y = anchor
    plan = []
    for gap in gaps:
        plan.append((start, (x, y), gap))
        start += CONTACT + 4 * gap
        x, y = x + gap + EXIT_SHIFT[0], y + gap + EXIT_SHIFT[1]
    return plan


def station_trace(plan: list[tuple[int, Cell, int]], bits: tuple[bool, ...], clock: int,
                  backward: list[Pattern], absorbed: list[Pattern]) -> Pattern:
    parts = []
    for (start, anchor, gap), present in zip(plan, bits):
        local = clock - start - 8 * gap
        if not present or local >= 136:
            parts.append(translate(STOP, anchor))
        elif local < 0:
            parts.append(translate(STOP, anchor) | orbit(backward, local, -1, anchor))
        else:
            parts.append(translate(absorbed[local], anchor))
    return frozenset().union(*parts)


def query_zero_wait(plan: list[tuple[int, Cell, int]], bits: tuple[bool, ...], payload: bool, time: int,
                    start: int, anchor: Cell, forward: list[Pattern], backward: list[Pattern],
                    absorbed: list[Pattern], contacts: tuple[list[Pattern], list[Pattern]]) -> Pattern:
    stops = frozenset()
    while bits and payload and bits[0] and time > CONTACT:
        stops |= translate(STOP, anchor)
        anchor = (anchor[0] + EXIT_SHIFT[0], anchor[1] + EXIT_SHIFT[1])
        time -= CONTACT
        start += CONTACT
        bits = bits[1:]
        plan = plan[1:]
    if not bits:
        return stops | (orbit(forward, time, 1, anchor) if payload else frozenset())
    if not payload:
        return stops | station_trace(plan, bits, start + time, backward, absorbed)
    if not bits[0]:
        return (stops | translate(STOP, anchor) | orbit(forward, time, 1, anchor)
                | station_trace(plan[1:], bits[1:], start + time, backward, absorbed))
    has_next = len(bits) > 1
    local = translate(contacts[has_next][time], anchor)
    if has_next and bits[1]:
        local |= orbit(backward, time - CONTACT, -1, plan[1][1])
    return stops | local | station_trace(plan[2:], bits[2:], start + time, backward, absorbed)


def check_queries(rule: Rule) -> None:
    anchor, start = (7, -5), -31
    forward = frames(INCOMING, rule, 3)
    backward = frames(OPTION_AT_CUT, rule, 3)
    absorbed = frames(STOP | OPTION_AT_CUT, rule, 136)
    contacts = (frames(STOP | INCOMING | OPTION_AT_CUT, rule, CONTACT),
                frames(STOP | NEXT_STOP | INCOMING | OPTION_AT_CUT, rule, CONTACT))
    assert absorbed[134] != STOP and absorbed[135] == absorbed[136] == STOP

    gaps = (2, 0, 1, 3)
    plan = station_plan(gaps, start, anchor)
    origin = start - 19
    end = start + CONTACT * len(gaps) + 4 * sum(gaps) + 4 * max(gaps) + 64
    for bits in product((False, True), repeat=len(gaps)):
        world = station_trace(plan, bits, origin, backward, absorbed)
        for clock in range(origin, end + 2):
            assert station_trace(plan, bits, clock, backward, absorbed) == world, (rule, bits, clock)
            world = step(world, rule=rule)
        assert world == frozenset().union(*(translate(STOP, a) for _, a, _ in plan))

    depth = 5
    plan = station_plan((0,) * depth, start, anchor)
    for payload, *values in product((False, True), repeat=depth + 1):
        bits = tuple(values)
        world = station_trace(plan, bits, start, backward, absorbed)
        if payload:
            world |= translate(INCOMING, anchor)
        for t in range(CONTACT * depth + 80):
            assert query_zero_wait(plan, bits, payload, t, start, anchor, forward, backward, absorbed,
                                   contacts) == world, (rule, payload, bits, t)
            world = step(world, rule=rule)


def check_closer_lane(rule: Rule) -> None:
    for shift in ((15, 21), (16, 21)):
        first, second = STOP | OPTION_AT_CUT, translate(STOP, shift)
        world = first | second
        for _ in range(65):
            assert world == first | second
            first, second = step(first, rule=rule), step(second, rule=rule)
            world = step(world, rule=rule)
        if shift == (15, 21):
            assert world == first | second
        else:
            assert world == first | second | {(2, 13)} and (2, 13) not in first | second


def check_source_prefix(rule: Rule) -> None:
    distance = 128
    handoff = 49 + 4 * distance
    gaps = (0, 1, 2, 0)
    options, _, _ = relay_seeds(rule, gaps, handoff, (distance, distance))
    all_receivers = return_devices(distance, gaps, 32).union(*options)
    for bits, fourth, fifth in product(BITS, (False, True), (False, True)):
        source = original_source(distance, bits, fourth, fifth)
        separate = all_receivers
        world = source | separate
        for t in range(handoff + 1):
            assert world == source | separate, (rule, bits, fourth, fifth, t)
            source, separate = step(source, rule=rule), step(separate, rule=rule)
            world = step(world, rule=rule)


def main() -> None:
    for rule in RULES:
        check_queries(rule)
        print(f"{rule.__name__}: complete plane states matched for 16 signed-clock and 64 zero-wait inputs")
        check_closer_lane(rule)
        print(f"{rule.__name__}: transverse stride five first mixed at (2, 13) in generation 65")
        check_source_prefix(rule)
        print(f"{rule.__name__}: all 32 original source inputs matched through the mixed-wait handoff")


if __name__ == "__main__":
    main()
