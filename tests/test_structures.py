import pytest

from cvlab.hickerson import COMPONENTS, assemble, join
from cvlab.life import highlife_rule, local_rule, matches_translation, step
from cvlab.strip import patterns


def test_hickerson_join_associativity_and_rejection():
    a, e, b = (COMPONENTS[symbol] for symbol in ("A0", "E0", "B0-"))
    assert join(join(a, e), b) == join(a, join(e, b))
    with pytest.raises(ValueError):
        join(a, b)


def test_hickerson_repeatable_cycle():
    prefix = ("A0", "E0", "F0")
    cycle = ("G0", "F2", "G2", "F1", "G1", "F0")
    suffix = ("G0", "B2-")
    heights = []
    for repetitions in range(3):
        live = assemble(prefix + cycle * repetitions + suffix)
        assert matches_translation(live, period=3, displacement=(-1, 0))
        heights.append(max(y for _, y in live))
    assert heights[0] < heights[1] < heights[2]


def test_strip_requires_intermediate_phases_to_fit():
    vertical = frozenset({(0, 0), (0, 1), (0, 2)})
    assert matches_translation(vertical, period=2)
    assert vertical not in set(patterns(1, 3, period=2))
    accepted = set(patterns(3, 3, period=2))
    assert vertical not in accepted
    assert frozenset((x + 1, y) for x, y in vertical) in accepted


def test_highlife_birth_and_quiescence():
    ring = {(0, 0), (1, 0), (2, 0), (0, 2), (1, 2), (2, 2)}
    assert (1, 1) in step(ring, rule=highlife_rule)
    assert (1, 1) not in step(ring, rule=local_rule)
    assert step({(0, 0)}, rule=lambda alive, count: alive and count == 0) == {(0, 0)}
