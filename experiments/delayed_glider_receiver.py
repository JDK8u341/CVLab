"""Replay the guarded glider cascade with a downstream receiver input."""

from cvlab.life import highlife_rule, local_rule, translate
from diagonal_eater_grid import EATER
from glider_routing import evolve
from guarded_glider_output import BITS, initial


def main() -> None:
    for distance in (2, 8, 64, 100, 257):
        receiver = translate(EATER, (distance, distance))
        time = 11 + 4 * distance
        readout = distance + 2, distance + 3
        for rule in (local_rule, highlife_rule):
            for flags in BITS:
                seed = initial(flags)
                for enabled in (False, True):
                    world = evolve(seed | receiver if enabled else seed, rule, time)
                    assert (readout in world) == (all(flags) and enabled)
        print(f"distance {distance}, time {time}: both rules agree with all 16 four-input cases")


if __name__ == "__main__":
    main()
