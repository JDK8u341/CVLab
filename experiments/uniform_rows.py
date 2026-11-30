"""Compare the invariant row algebra with free-plane Life and HighLife."""

from random import Random

from cvlab.life import Rule, highlife_rule, local_rule, step


def next_rows(rows: set[int], code: int) -> set[int]:
    neighbors = {y + dy for y in rows for dy in (-1, 0, 1)}
    return {
        y for y in neighbors
        if code >> (4 * (y - 1 in rows) + 2 * (y in rows) + (y + 1 in rows)) & 1
    }


def compare_plane(rule: Rule, code: int, horizon: int) -> None:
    rng = Random(22)
    rows = {y for y in range(-20, 21) if rng.getrandbits(1)}
    plane = {(x, y) for x in range(-horizon, horizon + 1) for y in rows}
    for time in range(horizon + 1):
        margin = horizon - time
        assert {(x, y) for x, y in plane if -margin <= x <= margin} == {
            (x, y) for x in range(-margin, margin + 1) for y in rows
        }
        if time < horizon:
            plane = step(plane, rule=rule)
            rows = next_rows(rows, code)


def dependence_degree(code: int, time: int) -> int:
    width = 2 * time + 1
    entries = 1 << width
    # One packed bit in each truth table for each initial cone assignment.
    ones = (1 << entries) - 1
    variables = [
        (((1 << (1 << i)) - 1) << (1 << i)) * (ones // ((1 << (2 << i)) - 1))
        for i in range(width)
    ]
    values = variables
    for _ in range(time):
        values = [
            a ^ b ^ c ^ (a & b & c if code == 22 else a & c)
            for a, b, c in zip(values, values[1:], values[2:])
        ]
    coefficients = values[0]
    for i, variable in enumerate(variables):
        coefficients ^= (coefficients << (1 << i)) & variable
    return max(
        (8 * j + i).bit_count()
        for j, byte in enumerate(coefficients.to_bytes((entries + 7) // 8, "little"))
        for i in range(8)
        if byte >> i & 1
    )


if __name__ == "__main__":
    for active_rule, code in ((local_rule, 22), (highlife_rule, 54)):
        compare_plane(active_rule, code, 12)
        degrees = [dependence_degree(code, time) for time in range(1, 9)]
        expected = list(range(3, 18, 2)) if code == 22 else [2, *range(3, 16, 2)]
        assert degrees == expected
        print(f"rule {code} agrees with {active_rule.__name__} for 12 steps; degrees {degrees}")
