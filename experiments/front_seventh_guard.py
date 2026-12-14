"""Replay the seventh-line margin, boundary pulse and guard on the full plane.

No reduction, packed operator, front solver or stored certificate is used.
Run from the repository: PYTHONPATH=src python experiments/front_seventh_guard.py
"""

from cvlab.life import highlife_rule, local_rule, step


def pulse(rule, width, age):
    # These formulas apply to isolated runs at age >= 13.
    if width % 8 != 7:
        return False
    lag = 2 * age - width
    return 13 <= lag <= 17 if rule is highlife_rule else lag in (9, 13)


def line(board, age):
    return {x for x, y in board if y == 6 - age}


def terminal(rule):
    checks = lit = 0
    for width in range(51):
        board = {(x, 0) for x in range(width)}
        for age in range(34):
            if age:
                board = step(board, rule=rule)
            hits = line(board, age)
            assert all(age - 9 <= x <= width + 8 - age for x in hits)
            if age >= 13:
                edge = width + 8 - age in hits
                assert edge == pulse(rule, width, age), (rule.__name__, width, age)
                checks += 1
                lit += edge
        # At age 33 check all seven lines, not merely the seventh.
        assert not any(y <= 6 - 33 for _, y in board), (rule.__name__, width)
    return checks, lit


def common_guard(rule):
    # In the combined row a single dead column separates two live runs.
    gap = 143
    spans = [(0, 143), (gap + 1, 151)]
    left, right = ({(x, 0) for x in range(a, a + w)} for a, w in spans)
    combined = left | right
    seed = {x for x, _ in combined}
    observations = sharp = 0
    for age in range(1, 85):
        left = step(left, rule=rule)
        right = step(right, rule=rule)
        combined = step(combined, rule=rule)
        if age < 77:
            continue
        hits = line(combined, age)
        assert gap not in hits
        for isolated, side in ((left, lambda x: x <= gap), (right, lambda x: x >= gap)):
            assert {x for x in hits if side(x)} == {x for x in line(isolated, age) if side(x)}
            observations += 1
        for x in hits:
            assert all(z in seed for z in range(x - age + 9, x + age - 8))
        for a, width in spans:
            edge = a + width + 8 - age
            assert (edge in hits) == pulse(rule, width, age)
            if edge in hits:
                assert edge + age - 8 not in seed
                sharp += 1
    assert sharp > 0
    return observations, sharp


if __name__ == "__main__":
    for rule in (local_rule, highlife_rule):
        checks, lit = terminal(rule)
        sides, sharp = common_guard(rule)
        print(f"{rule.__name__}: {checks} terminal edge tests ({lit} lit), "
              f"{sides} half-line comparisons, {sharp} margin-eight counterexamples.")
