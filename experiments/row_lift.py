"""Compare odd-interval coordinates with the two-dimensional reference dynamics."""

from cvlab.life import Pattern, Rule, highlife_rule, local_rule, step

type Interval = tuple[int, int]
type Lift = dict[Interval, bool]


def intervals(width: int) -> list[Interval]:
    return [(start, stop) for start in range(width) for stop in range(start, width, 2)]


def encode(width: int, cells: Pattern) -> Lift:
    return {(start, stop): all((x, 0) in cells for x in range(start, stop + 1))
            for start, stop in intervals(width)}


def advance(lift: Lift) -> Lift:
    return {(start, stop): lift.get((start - 1, stop + 1), False) for start, stop in lift}


def check_dynamics(width: int, rule: Rule) -> None:
    for mask in range(1 << width):
        cells = frozenset((x, 0) for x in range(width) if mask & (1 << x))
        lift = encode(width, cells)
        for _ in range((width + 1) // 2 + 1):
            assert lift == encode(width, cells)
            cells = step(cells, shape=(width, 1), rule=rule)
            lift = advance(lift)
        assert not any(lift.values())


def check_seams(width: int) -> None:
    windows = intervals(width)
    assert len(windows) == (width + 1) ** 2 // 4
    for cut in range(width + 1):
        crossing = [(start, stop) for start, stop in windows if start < cut <= stop]
        assert len(crossing) == cut * (width - cut) // 2
        for mask in range(1 << width):
            cells = frozenset((x, 0) for x in range(width) if mask & (1 << x))
            together = encode(width, cells)
            left = encode(cut, cells)
            right = encode(width - cut, frozenset((x - cut, y) for x, y in cells if x >= cut))
            merged = dict(left)
            merged.update({(start + cut, stop + cut): value for (start, stop), value in right.items()})
            for start, stop in crossing:
                l = all((x, 0) in cells for x in range(start, cut))
                r = all((x, 0) in cells for x in range(cut, stop + 1))
                merged[start, stop] = l and r
            assert merged == together


def check_endpoint_groups() -> None:
    for first in range(8):
        for middle in range(8):
            for last in range(8):
                windows = intervals(first + middle + last)
                across = sum(start < first and first + middle <= stop for start, stop in windows)
                assert across == first * (middle + last) // 2 - first * middle // 2


if __name__ == "__main__":
    for width in range(1, 11):
        for rule in (local_rule, highlife_rule):
            check_dynamics(width, rule)
    for width in range(9):
        check_seams(width)
    check_endpoint_groups()
    print("Life and HighLife: all initial rows of widths 1–10 agree with the lift through extinction.")
    print("Every cut and initial row of widths 0–8 reproduces the joint lift and the seam count.")
    print("Endpoint groups agree with the formula for all three widths in 0–7.")
