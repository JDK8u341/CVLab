"""Replay arbitrary-depth relay layouts and their five-input source."""

from itertools import product

from cvlab.life import Cell, Pattern, Rule, step, translate
from five_input_glider_certificate import SEED as FIFTH_SEED
from glider_routing import evolve
from repeated_glider_chain import INCOMING, OPTION_AT_CUT, RULES
from return_glider_relay import BITS, initial as guarded_initial, initial_receiver, shift_for_cut

CONTACT = 71
EXIT_SHIFT = (15, 21)
CENTERS = ((-10, -7), (-10, -7), (-9, -7), (-9, -7))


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


def check_earlier_source(rule: Rule, distance: int, gaps: tuple[int, ...], late: int = 0) -> None:
    options, time, anchor = relay_seeds(rule, gaps, 49 + 4 * distance, (distance, distance))
    fourth_seed = translate(initial_receiver(), (shift_for_cut(distance),) * 2)
    first_five = ((flags, fourth, fifth, None) for flags, fourth, fifth in product(BITS, (False, True), (False, True)))
    one_missing = (((True, True, True), True, True, i) for i in (0, len(gaps) // 2, len(gaps) - 1))
    for flags, fourth, fifth, missing in (*first_five, *one_missing):
        seed = guarded_initial(flags)
        if fourth:
            seed |= fourth_seed
        if fifth:
            seed |= FIFTH_SEED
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


if __name__ == "__main__":
    main()
