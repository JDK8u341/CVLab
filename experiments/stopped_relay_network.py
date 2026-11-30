"""Compare the clocked stopped network with whole-plane simulation."""

from itertools import product

from cvlab.life import Cell, Pattern, Rule, step, translate
from unbounded_glider_chain import (
    BITS, CONTACT, EXIT_SHIFT, INCOMING, OPTION_AT_CUT, RETURN_EATER, RULES,
    check_terminal, original_source, relay_seeds, return_devices,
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


def query_slots(plan: list[tuple[int, Cell, int]], bits: tuple[bool, ...], payload: bool, time: int,
                start: int, anchor: Cell, forward: list[Pattern], backward: list[Pattern],
                absorbed: list[Pattern], contacts: dict[tuple[bool, bool], list[Pattern]]) -> Pattern:
    stops = frozenset()
    while bits and payload and bits[0] and time > 4 * plan[0][2] + CONTACT:
        gap = plan[0][2]
        stops |= translate(STOP, anchor)
        anchor = (anchor[0] + gap + EXIT_SHIFT[0], anchor[1] + gap + EXIT_SHIFT[1])
        time -= 4 * gap + CONTACT
        start += 4 * gap + CONTACT
        bits = bits[1:]
        plan = plan[1:]
    if not bits:
        return stops | (orbit(forward, time, 1, anchor) if payload else frozenset())
    if not payload:
        return stops | station_trace(plan, bits, start + time, backward, absorbed)
    if not bits[0]:
        return (stops | translate(STOP, anchor) | orbit(forward, time, 1, anchor)
                | station_trace(plan[1:], bits[1:], start + time, backward, absorbed))
    gap = plan[0][2]
    if time <= 4 * gap:
        return stops | orbit(forward, time, 1, anchor) | station_trace(plan, bits, start + time, backward, absorbed)
    has_next = len(bits) > 1
    contact = (anchor[0] + gap, anchor[1] + gap)
    local = translate(contacts[gap == 0, has_next][time - 4 * gap], contact)
    if gap:
        local |= translate(STOP, anchor)
    if has_next and bits[1]:
        second_clock, second_anchor, second_gap = plan[1]
        local |= orbit(backward, start + time - second_clock - 8 * second_gap, -1, second_anchor)
    return stops | local | station_trace(plan[2:], bits[2:], start + time, backward, absorbed)


def check_queries(rule: Rule) -> None:
    anchor, start = (7, -5), -31
    forward = frames(INCOMING, rule, 3)
    backward = frames(OPTION_AT_CUT, rule, 3)
    absorbed = frames(STOP | OPTION_AT_CUT, rule, 136)
    contacts = {(own, next_): frames(INCOMING | OPTION_AT_CUT | (STOP if own else frozenset())
                                     | (NEXT_STOP if next_ else frozenset()), rule, CONTACT)
                for own, next_ in product((False, True), repeat=2)}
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

    for gaps in ((0, 0, 0, 0, 0), (2, 0, 3, 0, 1)):
        plan = station_plan(gaps, start, anchor)
        for payload, *values in product((False, True), repeat=len(gaps) + 1):
            bits = tuple(values)
            world = station_trace(plan, bits, start, backward, absorbed)
            if payload:
                world |= translate(INCOMING, anchor)
            for t in range(CONTACT * len(gaps) + 4 * sum(gaps) + 80):
                assert query_slots(plan, bits, payload, t, start, anchor, forward, backward, absorbed,
                                   contacts) == world, (rule, gaps, payload, bits, t)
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


def check_original_outputs(rule: Rule) -> None:
    distance = 128
    gaps = (1, 4, 0, 2)
    start = 49 + 4 * distance
    options, finish, tip = relay_seeds(rule, gaps, start, (distance, distance))
    devices = return_devices(distance, gaps, 32)
    for bits, fourth, fifth in product(BITS, (False, True), (False, True)):
        source = original_source(distance, bits, fourth, fifth) | devices
        for missing in (None, 0, 2, 3):
            seed = source.union(*(cells for i, cells in enumerate(options) if i != missing))
            wanted = all(bits) and fourth and fifth and missing is None
            check_terminal(rule, seed, finish, tip, wanted, 16)
            if missing is None:
                late = 1800
                late_tip = (tip[0] + late // 4, tip[1] + late // 4)
                check_terminal(rule, seed, finish + late, late_tip, wanted, 16)


def planted_chain(rule: Rule, distance: int, bits: tuple[bool, bool, bool], fourth: bool,
                  gaps: tuple[int, ...]) -> tuple[Pattern, int, Cell]:
    start = 49 + 4 * distance
    receivers, finish, tip = relay_seeds(rule, gaps, start, (distance, distance))
    seed = original_source(distance, bits, fourth, True) | return_devices(distance, gaps, 32)
    return seed.union(*receivers), finish, tip


def check_parallel_chains(rule: Rule) -> None:
    high = rule is RULES[1]
    stride = 27 if high else 90
    mixed_waits = (0, 1, 5, 0, 2, 0, 3, 0, 0, 1)
    spacing = max(stride, 6 * len(mixed_waits) + (14 if high else 43))
    layouts = (
        (163, (False, True, True), True, (0, 3), (0, 0)),
        (128, (True, True, True), True, mixed_waits, (spacing + 30, 30)),
        (129, (True, True, True), False, (), (spacing + stride + 38, 38)),
    )
    isolated = []
    for distance, bits, fourth, gaps, anchor in layouts:
        seed, _, _ = planted_chain(rule, distance, bits, fourth, gaps)
        isolated.append(translate(seed, anchor))
    joint = frozenset().union(*isolated)
    for time in range(1901):
        assert joint == frozenset().union(*isolated), (rule, time)
        joint = step(joint, rule=rule)
        isolated = [step(chain, rule=rule) for chain in isolated]


def check_depth_spacing_failure(rule: Rule) -> None:
    if rule is RULES[1]:
        left = original_source(512, (False, False, False), True, False)
        depth, offset, tick, extra = 3, (675, 644), 770, {(836, 828)}
    else:
        left = original_source(163, (False, True, True), True, True)
        depth, offset, tick, extra = 10, (-289, -391), 1433, {(18, -18), (19, -18)}
    right, _, _ = planted_chain(rule, 128, (True, True, True), True, (0,) * depth)
    right = translate(right, offset)
    together = left | right
    for time in range(tick + 1):
        isolated = left | right
        if time < tick:
            assert together == isolated, (rule, time)
        else:
            assert together == isolated | extra and not isolated & extra
        together, left, right = step(together, rule=rule), step(left, rule=rule), step(right, rule=rule)
    print(f"{rule.__name__}: depth {depth} first mixed at stride {offset[0] - offset[1]}, tick {tick}")


def check_depth_family(rule: Rule) -> None:
    high = rule is RULES[1]
    first_depth = 3 if high else 8
    depths = (*range(first_depth, first_depth + 8), 24)
    for depth in depths:
        right, finish, tip = planted_chain(rule, 128, (True, True, True), True, (0,) * depth)
        if high:
            # Pair the last contact at age 66 with the incoming fourth carrier.
            distance = 512 + 71 * depth
            clock = finish - CONTACT + 66
            incoming = 2 * distance - 6 - clock // 4
            dx, dy = (8, -11) if depth % 4 == 0 else (7, -12)
            offset = (incoming + dx - (tip[0] - EXIT_SHIFT[0]), incoming + dy - (tip[1] - EXIT_SHIFT[1]))
            left = original_source(distance, (False, False, False), True, False)
            assert offset[0] - offset[1] == 6 * depth + 13
        else:
            # Pair normalized return age 239 with the terminal carrier.
            distance = 128 + 9 * depth
            clock = 8 * distance + 128
            cycles = (clock - finish) // 4
            offset = (29 - tip[0] - cycles, -13 - tip[1] - cycles)
            left = original_source(distance, (False, True, True), True, True)
            assert offset[0] - offset[1] == 6 * depth + 42
        right = translate(right, offset)
        joint = left | right
        for time in range(clock + 2):
            isolated = left | right
            if time <= clock:
                assert joint == isolated, (rule, depth, time)
            else:
                assert joint - isolated, (rule, depth, time)
            left, right, joint = step(left, rule=rule), step(right, rule=rule), step(joint, rule=rule)
    print(f"{rule.__name__}: a birth one layer below the spacing bound at all {len(depths)} tested depths")


def check_disabled_depth_family(rule: Rule) -> None:
    if rule is RULES[1]:
        left_seed = original_source(128, (False, False, False), True, False)
        right_seed = original_source(128, (False, False, True), False, False)
        offset, first_birth, end_depth, site = (263, 237), 17, 3, (256, 249)
    else:
        left_seed = original_source(163, (False, True, True), True, True)
        right_seed = original_source(128, (False, True, True), True, True)
        offset, first_birth, end_depth, site = (56, -33), 1434, 8, (18, -18)
    for depth in range(end_depth):
        left = left_seed
        right = translate(right_seed | return_devices(128, (0,) * depth, 32), offset)
        joint = left | right
        for time in range(first_birth):
            assert joint == left | right, (rule, depth, time)
            left, right, joint = step(left, rule=rule), step(right, rule=rule), step(joint, rule=rule)
        assert site in joint - (left | right), (rule, depth)
    print(f"{rule.__name__}: the same spacing failure persists with 0 through {end_depth - 1} disabled slots")


def main() -> None:
    for rule in RULES:
        check_queries(rule)
        print(f"{rule.__name__}: complete plane states matched for 16 signed-clock inputs and two full 64-input tables")
        check_closer_lane(rule)
        print(f"{rule.__name__}: transverse stride five first mixed at (2, 13) in generation 65")
        check_source_prefix(rule)
        print(f"{rule.__name__}: all 32 original source inputs matched through the mixed-wait handoff")
        check_original_outputs(rule)
        print(f"{rule.__name__}: 128 original source and receiver assignments matched at distance 128")
        check_parallel_chains(rule)
        print(f"{rule.__name__}: complete plane states matched for three parallel chains through tick 1900")
        check_depth_spacing_failure(rule)
        check_depth_family(rule)
        check_disabled_depth_family(rule)


if __name__ == "__main__":
    main()
