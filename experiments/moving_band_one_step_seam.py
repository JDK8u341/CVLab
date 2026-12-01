"""Check the Lean distinguisher and the two-row contrast in Life and HighLife."""

from collections.abc import Callable
from functools import cache
from pathlib import Path
from subprocess import run

from cvlab.life import highlife_rule, local_rule, step

Rule = Callable[[bool, int], bool]


def row(width: int, data: int, y: int) -> set[tuple[int, int]]:
    return {(x, y) for x in range(width + 1) if data >> x & 1}


def legal_words(width: int) -> list[int]:
    return [data for data in range(1 << (width + 1)) if not data & (data >> 1) & (data >> 2)]


@cache
def physical(rule: Rule, width: int, below: int, above: int) -> bool:
    lower = row(width, below, -1)
    upper = row(width, above, 1)
    assert all(x == 0 for x, _ in step(lower, rule=rule))
    assert all(x == 0 for x, _ in step(upper, rule=rule))
    return all(not (1 <= x <= width + 1 and y == 0) for x, y in step(lower | upper, rule=rule))


def check_two_row_context() -> None:
    def first_birth(initial: set[tuple[int, int]], rule: Rule) -> tuple[int, int] | None:
        live = initial
        for time in range(14):
            for x in range(8):
                if (time + x, 0) in live:
                    return time, x
            live = step(live, rule=rule)
        return None

    lower_a = row(7, 49, -1)
    lower_b = row(7, 50, -1)
    upper_half = row(7, 63, 1) | row(7, 255, 2)
    for rule in (local_rule, highlife_rule):
        assert first_birth(lower_a, rule) is None
        assert first_birth(lower_b, rule) is None
        assert first_birth(lower_a | upper_half, rule) == (1, 1)
        assert first_birth(lower_b | upper_half, rule) is None


def verify() -> None:
    root = Path(__file__).resolve().parents[1]
    output = run(
        ["lake", "env", "lean", "--run", "experiments/moving_band_one_step_seam.lean"],
        cwd=root,
        check=True,
        capture_output=True,
        text=True,
    ).stdout.splitlines()
    expected = [
        (width, a, b)
        for width in range(1, 7)
        for a in legal_words(width)
        for b in legal_words(width)
        if width < 4 or (a * 59 + b * 71) % 67 == 0
    ] + [(7, 35, 37), (7, 49, 50)]
    equivalents = 0
    for line, key in zip(output, expected, strict=True):
        width, a, b = key
        fields = line.split(",")
        assert tuple(map(int, fields[:3])) == key
        if fields[3] == "-":
            for rule in (local_rule, highlife_rule):
                assert all(physical(rule, width, a, p) == physical(rule, width, b, p) for p in legal_words(width))
            equivalents += 1
        else:
            accepts_a = fields[3] == "1"
            assert len(fields[4]) == width + 1
            probe = int(fields[4][::-1], 2)
            assert probe in legal_words(width)
            for rule in (local_rule, highlife_rule):
                assert physical(rule, width, a, probe) == accepts_a
                assert physical(rule, width, b, probe) == (not accepts_a)
    print(f"{len(output)} donor comparisons agree under both rules, with {equivalents} equivalent pairs")
    check_two_row_context()
    print("Two-row context distinguishes the equivalent single-row donors under both rules")


if __name__ == "__main__":
    verify()
