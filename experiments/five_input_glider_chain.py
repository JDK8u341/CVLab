"""Replay a downstream collision that tests the four-input return port."""

from itertools import product

from cvlab.life import Pattern, Rule, highlife_rule, local_rule, step, translate
from return_glider_relay import BITS, initial, initial_receiver, shift_for_cut
from glider_routing import evolve

FIFTH_AT_CUT = frozenset({(-14, -16), (-13, -18), (-13, -16), (-12, -17), (-12, -16)})
EXIT = frozenset({(-11, -8), (-10, -7), (-10, -6), (-9, -8), (-9, -7)})
WINDOW = frozenset(product(range(-11, -8), range(-8, -5)))
CONTACT_TICKS = 24
SAMPLES = 32


def seed_before_cut(rule: Rule, distance: int, cycle: int, time: int) -> Pattern:
    prior_phase = translate(evolve(FIFTH_AT_CUT, rule, 3), (-1, -1))
    assert step(prior_phase, rule=rule) == FIFTH_AT_CUT
    assert evolve(prior_phase, rule, 4) == translate(prior_phase, (1, 1))
    shift = distance - cycle - time // 4
    return translate(prior_phase, (shift, shift))


def check(rule: Rule, distance: int, cycle: int) -> None:
    time = 25 + 4 * distance + 4 * cycle
    fifth_seed = seed_before_cut(rule, distance, cycle, time)
    receiver_shift = shift_for_cut(distance)
    fourth_seed = translate(initial_receiver(), (receiver_shift, receiver_shift))
    assert evolve(EXIT, rule, 4) == translate(EXIT, (1, 1))
    # Two source branches already interact with the fifth glider before the scheduled cut.
    early_contacts = (((True, True, False), 4 * cycle + 44, (-cycle - 10, -cycle - 10)),
                      ((False, True, True), 8 * cycle + 88, (2, 1)))
    for flags, tick, point in early_contacts:
        assert tick < time
        upstream = initial(flags)
        assert point in evolve(upstream | fifth_seed, rule, tick)
        assert point not in (evolve(upstream, rule, tick) | evolve(fifth_seed, rule, tick))
    for flags, fourth, fifth in product(BITS, (False, True), (False, True)):
        world = initial(flags)
        if fourth:
            world |= fourth_seed
        if fifth:
            world |= fifth_seed
        world = evolve(world, rule, time + CONTACT_TICKS)
        expected = EXIT if all(flags) and fourth and fifth else frozenset()
        for sample in range(SAMPLES):
            position = distance - cycle + sample
            offset = (position, position)
            assert world & translate(WINDOW, offset) == translate(expected, offset), (rule, flags, fourth, fifth, sample)
            if sample + 1 < SAMPLES:
                world = evolve(world, rule, 4)


def main() -> None:
    for distance, cycle in ((64, 20), (100, 37), (180, 61)):
        for rule in (local_rule, highlife_rule):
            check(rule, distance, cycle)
        print(f"distance {distance}, cycle {cycle}: all 32 branches and {SAMPLES} output samples in both rules")


if __name__ == "__main__":
    main()
