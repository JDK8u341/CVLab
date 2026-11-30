"""Replay all input cases of a collision with three possible output rays."""

from itertools import product

from cvlab.life import Pattern, Rule, highlife_rule, local_rule, step, translate
from diagonal_glider_grid import GLIDER

SECOND = frozenset({(3, -1), (3, 0), (3, 1), (4, 1), (5, 0)})
REDIRECTED = frozenset({(-1, 2), (0, 1), (0, 2), (1, 1), (1, 3)})
EXITS = (translate(GLIDER, (1, 1)), translate(SECOND, (-1, 1)), REDIRECTED)
DIRECTIONS = ((1, 1), (-1, 1), (-1, -1))
MARKERS = ((3, 3), (2, 0), (-1, 2))


def evolve(seed: Pattern, rule: Rule, ticks: int) -> Pattern:
    for _ in range(ticks):
        seed = step(seed, rule=rule)
    return seed


def check_rule(rule: Rule) -> None:
    for payload in product((False, True), repeat=2):
        a, b = payload
        actual = (GLIDER if a else frozenset()) | (SECOND if b else frozenset())
        actual = evolve(actual, rule, 4)
        chosen = (2 if b else 0) if a else (1 if b else None)
        for later in range(65):
            cycles, phase = divmod(later, 4)
            if chosen is None:
                expected = frozenset()
            else:
                dx, dy = DIRECTIONS[chosen]
                expected = translate(evolve(EXITS[chosen], rule, phase), (dx * cycles, dy * cycles))
            assert actual == expected, (rule.__name__, payload, later)
            if phase == 0:
                for port, ((x, y), (dx, dy)) in enumerate(zip(MARKERS, DIRECTIONS)):
                    opened = (x + dx * cycles, y + dy * cycles) in actual
                    assert opened == (chosen == port)
            if later < 64:
                actual = step(actual, rule=rule)
        print(f"{rule.__name__}: input {payload}, exit {chosen}, all 65 later configurations agree")


if __name__ == "__main__":
    for dynamics in (local_rule, highlife_rule):
        check_rule(dynamics)
