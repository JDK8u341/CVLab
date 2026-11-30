"""Replay the Lean-certified relay from an optional phase-zero source."""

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


def check_earlier_source(rule: Rule) -> None:
    distance = 128
    options, time, anchor = relay_seeds(rule, (0,) * 32, 49 + 4 * distance, (distance, distance))
    fourth_seed = translate(initial_receiver(), (shift_for_cut(distance),) * 2)
    first_five = ((flags, fourth, fifth, None) for flags, fourth, fifth in product(BITS, (False, True), (False, True)))
    one_missing = (((True, True, True), True, True, i) for i in (0, 16, 31))
    for flags, fourth, fifth, missing in (*first_five, *one_missing):
        seed = guarded_initial(flags)
        if fourth:
            seed |= fourth_seed
        if fifth:
            seed |= FIFTH_SEED
        seed = seed.union(*(cells for i, cells in enumerate(options) if i != missing))
        check_terminal(rule, seed, time, anchor, all(flags) and fourth and fifth and missing is None, 96)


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
        check_earlier_source(rule)
        print(f"{rule.__name__}: 35 cases with the earlier five-input source and 32 added receivers")


if __name__ == "__main__":
    main()
