"""Cross-check indexed delayed blocks with independent sparse plane evolution."""

from itertools import product
from pathlib import Path
from subprocess import run

from cvlab.life import Pattern, Rule, highlife_rule, local_rule, step

REPO = Path(__file__).resolve().parents[1]
LOW: Pattern = frozenset((x, -2) for x in range(3))
UP: Pattern = frozenset((x, 2) for x in range(4))
GLYPHS: tuple[Pattern, ...] = (frozenset(), LOW, UP, LOW | UP)
TIMES = 45


def translate(cells: Pattern, shift: int) -> Pattern:
    return frozenset((x + shift, y) for x, y in cells)


def windows(rule: Rule, gap: int) -> list[str]:
    x0, x1 = -3 * gap - 3, 3 * gap + 5
    sites = [(x, y) for x in range(x0, x1) for y in range(-5, 9)]
    finite = frozenset().union(*(translate(GLYPHS[glyph], slot * gap)
                                 for slot, glyph in enumerate([3, 1, 2, 0, 3], -3)))
    # The finite witness includes the entire backward cone of every queried point.
    low_slot = (x0 - TIMES - 3) // gap
    high_slot = (x1 + TIMES) // gap
    repeated = [3, 1, 2, 0]
    periodic = frozenset().union(*(translate(GLYPHS[repeated[slot % len(repeated)]], slot * gap)
                                   for slot in range(low_slot, high_slot + 1)))
    outputs = []
    for state in (finite, periodic, frozenset()):
        for _ in range(TIMES):
            outputs.append("".join("1" if cell in state else "0" for cell in sites))
            state = step(state, rule=rule)
    return outputs


def first_crossing(rule: Rule, gap: int) -> int | None:
    first = None
    for a, b in product(GLYPHS, repeat=2):
        b = translate(b, gap)
        joint = a | b
        for time in range(TIMES):
            if a | b != joint:
                first = time if first is None else min(first, time)
                break
            a = step(a, rule=rule)
            b = step(b, rule=rule)
            joint = step(joint, rule=rule)
    return first


def main() -> None:
    process = run(["lake", "env", "lean", "--run", "experiments/delayed_block_layouts.lean"],
                  cwd=REPO, capture_output=True, text=True)
    if process.returncode:
        raise SystemExit(process.stdout + process.stderr)
    expected = []
    pair_depths = (
        (local_rule, [2, 1, 1, 1, 4, 6, 7, 12, 17, 20, 23]),
        (highlife_rule, [2, 1, 1, 1, 4, 6, 7, 12, 18, 19, 20, 21, 25]),
    )
    for rule, crossings in pair_depths:
        gap = len(crossings) + 1
        expected.extend(windows(rule, gap))
        assert [first_crossing(rule, d) for d in range(1, gap)] == crossings
        assert first_crossing(rule, gap) is None
    assert process.stdout.splitlines() == expected
    print(f"{len(expected)} finite windows and {sum(map(len, expected))} cell reads agree")
    print(f"Reproduced first interference at {sum(len(crossings) for _, crossings in pair_depths)} smaller spacings")


if __name__ == "__main__":
    main()
