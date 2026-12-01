"""Cross-check the finite Lean separator checker by sparse plane evolution."""

from pathlib import Path
from subprocess import run

from cvlab.life import Pattern, Rule, highlife_rule, local_rule, step

REPO = Path(__file__).resolve().parents[1]
COLUMN = -3
HEIGHT = 13


def initial(width: int, seed: int, cut: int) -> Pattern:
    word = seed
    cells = set()
    for row in range(cut - 6, cut + 7):
        for lane in range(width + 1):
            word = (1664525 * word + 1013904223) % 4294967296
            allows_center = row != cut or seed % 7 == 0
            if word // 65536 % 4 < 2 and allows_center:
                cells.add((COLUMN + lane, row))
    return frozenset(cells)


def first_live(width: int, pattern: Pattern, cut: int, rule: Rule) -> int | None:
    # Long enough that the entire moving band has vanished for this support.
    limit = (width + 1) * ((HEIGHT + 1) // 2 + width // 2)
    for time in range(limit + 1):
        if any((COLUMN + time + lane, cut) in pattern for lane in range(width + 1)):
            return time
        pattern = step(pattern, rule=rule)
    return None


def main() -> None:
    command = ["lake", "env", "lean", "--run", "experiments/moving_band_separators.lean"]
    process = run(command, cwd=REPO, capture_output=True, text=True)
    if process.returncode:
        raise SystemExit(process.stdout + process.stderr)
    actual = process.stdout.splitlines()
    assert len(actual) == 128
    positives = [0, 0]
    for seed, answer in enumerate(actual, 1):
        width, cut = seed % 6, seed - 70
        pattern = initial(width, seed, cut)
        result = []
        for index, rule in enumerate((local_rule, highlife_rule)):
            quiet = first_live(width, pattern, cut, rule) is None
            positives[index] += quiet
            result.append("1" if quiet else "0")
        assert answer == "".join(result), (seed, width, cut, answer, result)

    delayed_birth = [(1, -1), (1, 1), (1, 2), (2, -3), (2, -2), (2, -1), (2, 1)]
    example = frozenset((COLUMN + x, y) for x, y in delayed_birth)
    assert first_live(2, example, 0, local_rule) == 3
    assert first_live(2, example, 0, highlife_rule) == 3
    print(f"{len(actual)} separators agree with whole-plane replay for both rules, accepted {positives}")


if __name__ == "__main__":
    main()
