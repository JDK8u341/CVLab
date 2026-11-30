"""Replay the two physical swap cascades and the insufficient cut witness."""

from cvlab.life import step
from guarded_swap import EAST_EXIT, INPUTS, RULES, WEST_EXIT, minimum_guards, seed, square

# Separate initial guard patterns. All guards listed here lie outside the
# original swap footprint. Coordinates and truth tables are fixed inputs.
CONSUMERS = (
    ("AND", (0, -1),
     {(-4, -1), (-4, 1), (-3, -4), (-2, -5), (-2, 3), (-1, -4), (0, 3), (1, -4), (2, -5), (2, -4)},
     (False, False, False, True)),
    ("XOR", (1, 0),
     {(-3, -3), (-2, -4), (-2, -3), (-2, 3), (0, -4), (0, 3), (3, -4), (4, -4),
      (4, 4), (5, 1), (5, 2), (5, 3)},
     (False, True, True, False)),
)


def main() -> None:
    guards = minimum_guards(independent_relay=True)
    assert guards is not None
    footprint = square(WEST_EXIT, 2) | square(EAST_EXIT, 2)
    changed = (-4, -2)
    assert changed not in footprint and changed not in guards
    for rule in RULES:
        base = step(step(guards, rule=rule), rule=rule)
        alternate = step(step(guards | {changed}, rule=rule), rule=rule)
        assert (base ^ alternate).isdisjoint({WEST_EXIT, EAST_EXIT})
        assert WEST_EXIT in step(base, rule=rule)
        assert WEST_EXIT not in step(alternate, rule=rule)
        print(f"{rule.__name__} one-cell counterexample {changed}: equal at t=2, west 1/0 at t=3")
        for name, output, added, truth in CONSUMERS:
            assert added.isdisjoint(footprint)
            for inputs, expected in zip(INPUTS, truth):
                initial = seed(guards | added, inputs)
                middle = step(step(initial, rule=rule), rule=rule)
                assert (WEST_EXIT in middle, EAST_EXIT in middle) == inputs[::-1]
                assert (output in step(step(middle, rule=rule), rule=rule)) == expected
                for replacements, want in zip(INPUTS, truth):
                    edited = middle - {WEST_EXIT, EAST_EXIT} | {
                        point for point, bit in zip((WEST_EXIT, EAST_EXIT), replacements) if bit
                    }
                    assert (output in step(step(edited, rule=rule), rule=rule)) == want
            print(f"{rule.__name__} {name}, {len(added)} extra guards, output {output}, 16 cut replacements verified")


if __name__ == "__main__":
    main()
