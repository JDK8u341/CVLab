"""Compare the invariant row algebra with free-plane Life and HighLife."""

from itertools import product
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


def symmetric_preimages(code: int, time: int) -> list[int]:
    """Encode a symmetric seed by its values at distances 0 through time."""
    accepted = []
    for seed in range(1 << (time + 1)):
        rows = [seed >> abs(y) & 1 for y in range(-time, time + 1)]
        for _ in range(time):
            rows = [code >> (4 * a + 2 * b + c) & 1 for a, b, c in zip(rows, rows[1:], rows[2:])]
        if rows[0]:
            accepted.append(seed)
    return accepted


def verify_highlife_front() -> None:
    rng = Random(54)
    for _ in range(64):
        edge = rng.randrange(-8, 9)
        base = {y for y in range(-48, 49) if rng.getrandbits(1)}
        edited = {y for y in base if y < edge} | {
            y for y in range(edge, 49) if rng.getrandbits(1)
        }
        width = 2 + (edge + 8) % 11
        band = [((edge + i) in base) ^ ((edge + i) in edited) for i in range(width)]
        leading, trailing = band[:2]
        for age in range(25):
            position = edge - age
            observed = [((position + i) in base) ^ ((position + i) in edited) for i in range(width)]
            assert band == observed
            assert leading == ((position in base) ^ (position in edited))
            assert trailing == ((position + 1 in base) ^ (position + 1 in edited))
            leading, trailing = (
                leading and position - 2 not in base,
                leading ^ (trailing and position - 1 not in base),
            )
            padded = [False, False] + band
            band = [
                y ^ (x and (position + i not in base))
                ^ (z and (position + i - 2 not in base)) ^ (x and z)
                for i, (x, y, z) in enumerate(zip(padded, padded[1:], padded[2:]))
            ]
            base = next_rows(base, 54)
            edited = next_rows(edited, 54)


def verify_cross_scan() -> None:
    def advance(word: int) -> int:
        return (word >> 1) ^ (word | (word >> 2))

    def readout(radius: int, word: int) -> int:
        for _ in range(radius + 2):
            word = advance(word)
        return word & 1

    for radius in range(6):
        for core in range(1 << (2 * radius + 1)):
            direct = sum(
                readout(radius, (core << 2) | (left << 1) | (right << (2 * radius + 4)))
                for left, right in product((0, 1), repeat=2)
            ) % 2
            packed = core
            clear = leading = 1
            trailing = 0
            for age in range(radius + 1):
                clear &= 1 ^ ((packed >> (2 * (radius - age))) & 1)
                next_trailing = leading ^ (trailing & (1 ^ (packed & 1)))
                leading &= 1 ^ ((packed >> 1) & 1)
                trailing = next_trailing
                packed = advance(packed)
            assert direct == clear & trailing


if __name__ == "__main__":
    for active_rule, code in ((local_rule, 22), (highlife_rule, 54)):
        compare_plane(active_rule, code, 12)
        degrees = [dependence_degree(code, time) for time in range(1, 9)]
        expected = list(range(3, 18, 2)) if code == 22 else [2, *range(3, 16, 2)]
        assert degrees == expected
        print(f"rule {code} agrees with {active_rule.__name__} for 12 steps; degrees {degrees}")
    for time in range(13):
        alternating_seed = sum(1 << i for i in range(0, time + 1, 2))
        assert symmetric_preimages(22, time) == [alternating_seed]
    print("rule 22 has a unique symmetric preimage through generation 12")
    counts = [len(symmetric_preimages(54, time)) for time in range(1, 13)]
    assert all(count % 2 == 0 for count in counts)
    print(f"rule 54 symmetric preimage counts: {counts}")
    verify_highlife_front()
    print("rule 54 front bands of widths 2–12 agree with 64 direct replays through generation 24")
    verify_cross_scan()
    print("rule 54 combined scan agrees with direct differences on all cores through radius 5")
