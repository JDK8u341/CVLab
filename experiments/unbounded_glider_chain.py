"""Replay arbitrary-depth relay layouts and their five-input source."""

from itertools import combinations, product

from cvlab.life import Cell, Pattern, Rule, step, translate
from diagonal_eater_grid import EATER
from five_input_glider_certificate import SEED as FIFTH_SEED
from glider_routing import evolve
from repeated_glider_chain import INCOMING, OPTION_AT_CUT, RULES
from return_glider_relay import BITS, initial as guarded_initial, initial_receiver, shift_for_cut

CONTACT = 71
EXIT_SHIFT = (15, 21)
CENTERS = ((-10, -7), (-10, -7), (-9, -7), (-9, -7))
RETURN_EATER = translate(frozenset((-y, -x) for x, y in EATER), (21, 28))


def relay_seeds(rule: Rule, gaps: tuple[int, ...], time: int, anchor: Cell) -> tuple[list[Pattern], int, Cell]:
    x, y = anchor
    options = []
    for gap in gaps:
        time += 4 * gap
        x, y = x + gap, y + gap
        cycles, phase = divmod(-time, 4)
        options.append(translate(evolve(OPTION_AT_CUT, rule, phase), (x - cycles, y - cycles)))
        time += CONTACT
        x, y = x + EXIT_SHIFT[0], y + EXIT_SHIFT[1]
    return options, time, (x, y)


def check_terminal(rule: Rule, seed: Pattern, time: int, anchor: Cell, expected: bool, samples: int) -> None:
    x, y = anchor
    world = evolve(seed, rule, time)
    for later in range(samples):
        cycles, phase = divmod(later, 4)
        cx, cy = CENTERS[phase]
        offset = (x + cycles, y + cycles)
        window = frozenset(product(range(cx - 1, cx + 2), range(cy - 1, cy + 2)))
        wanted = evolve(INCOMING, rule, phase) if expected else frozenset()
        assert world & translate(window, offset) == translate(wanted, offset), (rule, time, seed, later)
        world = step(world, rule=rule)


def check(rule: Rule, gaps: tuple[int, ...], flags: tuple[bool, ...]) -> None:
    options, time, anchor = relay_seeds(rule, gaps, 0, (0, 0))
    seed = (INCOMING if flags[0] else frozenset()).union(
        *(cells for cells, present in zip(options, flags[1:]) if present))
    check_terminal(rule, seed, time, anchor, all(flags), 16)


def original_source(distance: int, flags: tuple[bool, bool, bool], fourth: bool, fifth: bool) -> Pattern:
    seed = guarded_initial(flags)
    if fourth:
        seed |= translate(initial_receiver(), (shift_for_cut(distance),) * 2)
    if fifth:
        seed |= FIFTH_SEED
    return seed


def check_earlier_source(rule: Rule, distance: int, gaps: tuple[int, ...], late: int = 0) -> None:
    options, time, anchor = relay_seeds(rule, gaps, 49 + 4 * distance, (distance, distance))
    first_five = ((flags, fourth, fifth, None) for flags, fourth, fifth in product(BITS, (False, True), (False, True)))
    one_missing = (((True, True, True), True, True, i) for i in (0, len(gaps) // 2, len(gaps) - 1))
    for flags, fourth, fifth, missing in (*first_five, *one_missing):
        seed = original_source(distance, flags, fourth, fifth)
        seed = seed.union(*(cells for i, cells in enumerate(options) if i != missing))
        expected = all(flags) and fourth and fifth and missing is None
        check_terminal(rule, seed, time, anchor, expected, 16 if late else 96)
        if late:
            assert late % 4 == 0
            late_anchor = (anchor[0] + late // 4, anchor[1] + late // 4)
            check_terminal(rule, seed, time + late, late_anchor, expected, 16)


def check_first_return_collision(rule: Rule, distance: int, gaps: tuple[int, ...]) -> None:
    options, _, _ = relay_seeds(rule, gaps, 49 + 4 * distance, (distance, distance))
    source = guarded_initial((False, True, False))
    receivers = frozenset().union(*options)
    world = source | receivers
    for tick in range(2945):
        assert world == source | receivers, (rule, tick)
        source = step(source, rule=rule)
        receivers = step(receivers, rule=rule)
        world = step(world, rule=rule)
    assert world == source | receivers | {(2, 8)} and (2, 8) not in source | receivers, rule


def check_enabled_prefix(rule: Rule) -> None:
    distance = 128
    gaps = (1, 0, 2, 0, 3, 0, 1, 0) * 2
    options, time, anchor = relay_seeds(rule, gaps + gaps, 49 + 4 * distance, (distance, distance))
    source = original_source(distance, (True, True, True), True, True)
    prefix = source.union(*options[:len(gaps)])
    inputs = [[i != missing for i in range(len(gaps))] for missing in (None, 0, 7, 15)]
    inputs.extend([[bool(i % 2) for i in range(len(gaps))], [False] * len(gaps)])
    for flags in inputs:
        seed = prefix.union(*(cells for cells, on in zip(options[len(gaps):], flags) if on))
        check_terminal(rule, seed, time, anchor, all(flags), 16)
        late = 768
        late_anchor = (anchor[0] + late // 4, anchor[1] + late // 4)
        check_terminal(rule, seed, time + late, late_anchor, all(flags), 16)


def least_rear_to_change_front(rule: Rule, phase: int, ticks: int) -> int | None:
    """Search only each target's local cone above the rear speed bound."""
    carrier = evolve(INCOMING, rule, phase)
    cap = min(map(sum, carrier)) - 3
    offsets = tuple(product(range(-ticks, ticks + 1), repeat=2))
    targets = {(x + dx, y + dy) for x, y in carrier for dx, dy in offsets
               if cap + 1 < x + y + dx + dy <= cap + 2 * ticks}
    isolated = evolve(carrier, rule, ticks)
    smallest = None
    for x, y in sorted(targets):
        rear = [(x + dx, y + dy) for dx, dy in offsets if x + y + dx + dy <= cap]
        limit = len(rear) + 1 if smallest is None else smallest
        for count in range(1, limit):
            if any(((x, y) in evolve(carrier | frozenset(seed), rule, ticks)) != ((x, y) in isolated)
                   for seed in combinations(rear, count)):
                smallest = count
                break
    return smallest


def return_devices(distance: int, gaps: tuple[int, ...], offset: int) -> Pattern:
    x = y = distance
    devices = frozenset()
    for gap in gaps:
        devices |= translate(RETURN_EATER, (x - offset, y - offset))
        x, y = x + gap + EXIT_SHIFT[0], y + gap + EXIT_SHIFT[1]
    return devices


def check_return_eaters(rule: Rule) -> None:
    distance = 128
    gaps = (0, 0, 0)
    start = 49 + 4 * distance
    options, time, anchor = relay_seeds(rule, gaps, start, (distance, distance))
    catcher = translate(RETURN_EATER, (-32, -32))
    assert evolve(catcher | OPTION_AT_CUT, rule, 136) == catcher
    assert evolve(catcher | INCOMING, rule, 136) == catcher | evolve(INCOMING, rule, 136)
    assert evolve(catcher | INCOMING | OPTION_AT_CUT, rule, CONTACT) == catcher | translate(INCOMING, EXIT_SHIFT)

    protected = return_devices(distance, gaps, 32)
    for bits, fourth, fifth in product(BITS, (False, True), (False, True)):
        source = original_source(distance, bits, fourth, fifth) | protected
        for receivers in product((False, True), repeat=len(options)):
            seed = source.union(*(cells for cells, on in zip(options, receivers) if on))
            check_terminal(rule, seed, time, anchor, all(bits) and fourth and fifth and all(receivers), 16)

    source = original_source(distance, (True, True, True), True, True)
    check_terminal(rule, source.union(return_devices(distance, gaps, 31), *options), time, anchor, False, 1)

    options, time, anchor = relay_seeds(rule, (1,), start, (distance, distance))
    check_terminal(rule, source.union(return_devices(distance, (1,), 31), *options), time, anchor, False, 1)
    check_terminal(rule, source.union(return_devices(distance, (1,), 32), *options), time, anchor, True, 16)

    gaps = (0, 1, 2, 0) * 4
    protected = return_devices(distance, gaps, 32)
    options, time, anchor = relay_seeds(rule, gaps, start, (distance, distance))
    for missing, early_false in ((None, False), (0, False), (7, False), (15, False), (None, True)):
        seed = original_source(distance, (not early_false, True, True), True, True) | protected
        seed = seed.union(*(cells for i, cells in enumerate(options) if i != missing))
        check_terminal(rule, seed, time, anchor, missing is None and not early_false, 20)


def main() -> None:
    for rule in RULES:
        assert evolve(INCOMING | OPTION_AT_CUT, rule, CONTACT) == translate(INCOMING, EXIT_SHIFT)
        assert (3, 12) in evolve(OPTION_AT_CUT, rule, 67)
        for gaps in ((0, 0, 0, 0), (0, 2, 5, 1)):
            for flags in product((False, True), repeat=5):
                check(rule, gaps, flags)
        for missing in (None, 0, 1, 17, 32):
            check(rule, (0,) * 32, tuple(i != missing for i in range(33)))
        print(f"{rule.__name__}: full five-input tables and five cases of a 33-input layout")
        check_earlier_source(rule, 128, (0,) * 32)
        print(f"{rule.__name__}: 35 cases with the earlier five-input source and 32 added receivers")
        gaps = (0, 1, 2)
        distance = 128 + CONTACT * len(gaps) + 4 * sum(gaps)
        late = 4 * distance + 256
        check_earlier_source(rule, distance, gaps, late)
        print(f"{rule.__name__}: 35 mixed-wait cases at the certified distance {distance}, also checked {late} generations later")
        check_first_return_collision(rule, distance, gaps)
        print(f"{rule.__name__}: first mixed birth at (2, 8) in generation 2945")
        check_earlier_source(rule, 128, (0, 3, 5, 0), 768)
        check_enabled_prefix(rule)
        print(f"{rule.__name__}: confirmed the compact mixed-wait layout and the 16-slot enabled prefix at distance 128")
        assert [least_rear_to_change_front(rule, phase, 1) for phase in range(4)] == [None] * 4
        counts = [least_rear_to_change_front(rule, phase, 2) for phase in range(4)]
        assert counts == [3, 2, 3, 2]
        print(f"{rule.__name__}: minimum two-step perturbations above the diagonal cap by phase {counts}")
        check_return_eaters(rule)
        print(f"{rule.__name__}: three protected receivers passed all 256 inputs; also checked waiting and offset changes")


if __name__ == "__main__":
    main()
