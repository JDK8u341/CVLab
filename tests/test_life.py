from itertools import product

import pytest

from cvlab.algebra import local_rule_anf, local_rule_newton
from cvlab.life import dumps_pattern, loads_pattern, local_rule, matches_translation, step

BLOCK = {(0, 0), (0, 1), (1, 0), (1, 1)}
BLINKER = {(0, 0), (1, 0), (2, 0)}
GLIDER = {(1, 0), (2, 1), (0, 2), (1, 2), (2, 2)}


def test_all_local_neighborhoods():
    for alive, mask in product((False, True), range(256)):
        count = mask.bit_count()
        expected = count in ((2, 3) if alive else (3,))
        assert local_rule(alive, count) == expected
        assert local_rule_anf(alive, count) == expected
        assert local_rule_newton(alive, count) == expected


def test_plane_reference_patterns():
    assert step(set()) == set()
    assert step(BLOCK) == BLOCK
    assert step(BLINKER) == {(1, -1), (1, 0), (1, 1)}
    assert matches_translation(BLINKER, period=2)
    assert matches_translation(GLIDER, period=4, displacement=(1, 1))
    assert not matches_translation(GLIDER, period=4)


@pytest.mark.parametrize("shape", [(3, 3), (2, 2), (1, 2)])
@pytest.mark.parametrize("wrap", [False, True])
def test_finite_step_against_dense_counting(shape, wrap):
    width, height = shape
    cells = list(product(range(width), range(height)))
    for bits in product((False, True), repeat=len(cells)):
        live = {cell for cell, bit in zip(cells, bits) if bit}
        expected = set()
        for x, y in cells:
            count = 0
            for i, j in product(range(x - 1, x + 2), range(y - 1, y + 2)):
                if (i, j) != (x, y):
                    lookup = (i % width, j % height) if wrap else (i, j)
                    count += lookup in live
            if count in ((2, 3) if (x, y) in live else (3,)):
                expected.add((x, y))
        assert step(live, shape=shape, wrap=wrap) == expected


def test_finite_translation_wraps_only_on_torus():
    assert matches_translation(BLOCK, period=1, displacement=(5, 0), shape=(5, 5), wrap=True)
    assert not matches_translation(BLOCK, period=1, displacement=(5, 0), shape=(5, 5))


def test_pattern_serialization_is_deterministic_and_keeps_origin():
    live = {(5, -2), (-3, 1)}
    assert dumps_pattern(live) == "[[-3,1],[5,-2]]"
    assert loads_pattern(dumps_pattern(live)) == live
    with pytest.raises(ValueError):
        loads_pattern("[[true,0]]")
