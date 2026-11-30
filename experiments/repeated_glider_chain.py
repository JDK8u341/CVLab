"""Repeat one remote relay on the five-input chain's permanent output."""

from itertools import product

from cvlab.life import Cell, Pattern, Rule, translate
from five_input_glider_certificate import RULES, SEED
from five_input_glider_chain import BITS, EXIT as INCOMING, initial, initial_receiver, shift_for_cut
from glider_routing import evolve

OPTION_AT_CUT = frozenset({(19, 28), (20, 27), (20, 28), (21, 27), (21, 29)})
EXIT = frozenset({(12, 22), (13, 23), (14, 21), (14, 22), (14, 23)})
WINDOW = frozenset(product(range(12, 15), range(21, 24)))
CONTACT_TICKS = 104
SAMPLES = 48


def layout(rule: Rule, distance: int, gaps: tuple[int, ...]) -> tuple[list[Pattern], int, Cell]:
    assert gaps
    assert evolve(EXIT, rule, 3) == translate(INCOMING, (24, 30))
    assert evolve(EXIT, rule, 4) == translate(EXIT, (1, 1))
    assert evolve(OPTION_AT_CUT, rule, 4) == translate(OPTION_AT_CUT, (-1, -1))
    position = (distance, distance)
    time = 49 + 4 * distance
    seeds = []
    for gap in gaps:
        position = (position[0] + gap, position[1] + gap)
        time += 4 * gap
        cycles, phase = divmod(time, 4)
        prior = translate(evolve(OPTION_AT_CUT, rule, 4 - phase), (1, 1)) if phase else OPTION_AT_CUT
        assert evolve(prior, rule, phase) == OPTION_AT_CUT
        seeds.append(translate(prior, (position[0] + cycles, position[1] + cycles)))
        output_position = position
        output_time = time + CONTACT_TICKS
        position = position[0] + 24, position[1] + 30
        time = output_time + 3
    return seeds, output_time, output_position


def check(rule: Rule, distance: int, gaps: tuple[int, ...]) -> None:
    receivers, time, position = layout(rule, distance, gaps)
    fourth_seed = translate(initial_receiver(), (shift_for_cut(distance),) * 2)
    for flags, fourth, fifth, enabled in product(BITS, (False, True), (False, True),
                                                product((False, True), repeat=len(receivers))):
        world = initial(flags)
        if fourth:
            world |= fourth_seed
        if fifth:
            world |= SEED
        for seed, present in zip(receivers, enabled):
            if present:
                world |= seed
        world = evolve(world, rule, time)
        expected = EXIT if all(flags) and fourth and fifth and all(enabled) else frozenset()
        for sample in range(SAMPLES):
            offset = (position[0] + sample, position[1] + sample)
            assert world & translate(WINDOW, offset) == translate(expected, offset), (rule, flags, fourth, fifth, enabled, sample)
            if sample + 1 < SAMPLES:
                world = evolve(world, rule, 4)


def main() -> None:
    for distance, gaps in ((128, (48,)), (129, (64,)), (200, (97,)), (128, (48, 72)), (129, (48, 72, 92))):
        for rule in RULES:
            check(rule, distance, gaps)
        print(f"distance {distance}, gaps {gaps}: all {1 << (5 + len(gaps))} inputs and {SAMPLES} later samples in both rules")


if __name__ == "__main__":
    main()
