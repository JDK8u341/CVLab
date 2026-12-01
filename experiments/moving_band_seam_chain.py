"""Check seam certificates and shared row queries against whole-plane evolution."""

from collections.abc import Iterator
from functools import cache
from pathlib import Path
from subprocess import run

from cvlab.life import Pattern, Rule, highlife_rule, local_rule, step

REPO = Path(__file__).resolve().parents[1]
CUTS = (-4, -3, 1, 2)
OFFSETS = (0, 17, 43, 59, 83)
HEIGHT = 19


def donor(width: int, seed: int, quiet_rows: tuple[int, ...]) -> Pattern:
    word = seed
    living = set()
    for row in range(-9, 10):
        for col in range(width + 1):
            word = (1664525 * word + 1013904223) % 4294967296
            if word // 65536 % 8 < 2 and row not in quiet_rows:
                living.add((col, row))
    return frozenset(living)


def stitch(cut: int, below: Pattern, above: Pattern) -> Pattern:
    return frozenset((x, y) for x, y in below if y <= cut) | frozenset(
        (x, y) for x, y in above if y > cut
    )


def trajectory(state: Pattern, rule: Rule, final: int) -> Iterator[Pattern]:
    for _ in range(final + 1):
        yield state
        state = step(state, rule=rule)


@cache
def permanent(width: int, state: Pattern, row: int, rule: Rule) -> bool:
    # Continue through the proven extinction time of this finite moving band.
    final = (width + 1) * ((HEIGHT + 1) // 2 + width // 2)
    return all(
        all((time + col, row) not in frame for col in range(width + 1))
        for time, frame in enumerate(trajectory(state, rule, final))
    )


def reference(width: int, seed: int, rule: Rule) -> str:
    parts = [
        donor(width, seed + offset, CUTS[max(0, index - 1) : index + 1])
        for index, offset in enumerate(OFFSETS)
    ]
    for cut, below, above in zip(CUTS, parts[:-1], parts[1:], strict=True):
        if not all(permanent(width, state, cut, rule) for state in (below, above, stitch(cut, below, above))):
            return "-"

    assembled = parts[-1]
    for cut, part in reversed(tuple(zip(CUTS, parts[:-1], strict=True))):
        assembled = stitch(cut, part, assembled)
    trace = list(trajectory(assembled, rule, 7))
    original = [list(trajectory(part, rule, 7)) for part in parts]

    sample = []
    for row in range(-8, 9):
        owner = sum(cut < row for cut in CUTS)
        for time, frame in enumerate(trace):
            for col in range(width + 2):
                point = (time + col, row)
                live = point in frame
                assert live == (point in original[owner][time]), (width, seed, point, time, rule.__name__)
                sample.append("1" if live else "0")
    return "".join(sample)


def main() -> None:
    command = ["lake", "env", "lean", "--run", "experiments/moving_band_seam_chain.lean"]
    process = run(command, cwd=REPO, capture_output=True, text=True)
    if process.returncode:
        raise SystemExit(process.stdout + process.stderr)

    actual = process.stdout.splitlines()
    assert len(actual) == 192
    positive, bits = 0, 0
    for i, answer in enumerate(actual):
        seed = i // 2 + 1
        rule = (local_rule, highlife_rule)[i % 2]
        expected = reference(seed % 5, seed, rule)
        assert answer == expected, (seed, rule.__name__)
        if answer != "-":
            positive += 1
            bits += len(answer)
    print(f"{len(actual)} multi-seam decisions agree, with {positive} certified layouts and {bits} queried bits")


if __name__ == "__main__":
    main()
