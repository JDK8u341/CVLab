"""Compare executed Lean windows with independent whole-plane step simulation."""

from collections.abc import Iterator
from itertools import product
from pathlib import Path
from subprocess import run

from cvlab.life import Cell, Pattern, Rule, highlife_rule, local_rule, step, translate
from diagonal_glider_grid import GLIDER

REPO = Path(__file__).resolve().parents[1]


def trajectory(initial: Pattern, ticks: int, rule: Rule) -> Iterator[Pattern]:
    state = initial
    for _ in range(ticks):
        yield state
        state = step(state, rule=rule)


def bits(state: Pattern, sites: Iterator[Cell]) -> str:
    return "".join("1" if site in state else "0" for site in sites)


def expected(rule: Rule) -> list[str]:
    gliders = frozenset(
        cell
        for lane, row in product(range(-1, 2), repeat=2)
        for cell in translate(GLIDER, (7 * lane + 4 * row, 4 * row))
    )
    result = [
        bits(state, product(range(-12, 20), range(-7, 19)))
        for state in trajectory(gliders, 17, rule)
    ]
    interval = frozenset((1, row) for row in range(-6, 10))
    result.extend(
        bits(state, ((x, y) for y in range(-11, 14) for x in (time, time + 1)))
        for time, state in enumerate(trajectory(interval, 10, rule))
    )
    return result


def search_results(rule: Rule) -> str:
    candidates = [(lo, hi) for lo in range(-6, 7) for hi in range(lo, 7)] + [(0, -1)]
    histories = [
        tuple(trajectory(frozenset((1, y) for y in range(lo, hi + 1)), 4, rule))
        for lo, hi in candidates
    ]

    def satisfied(history: tuple[Pattern, ...], time: int, y: int, mask: int) -> bool:
        state = history[time]
        pair = 2 * ((time, y) in state) + ((time + 1, y) in state)
        return bool(mask & (1 << pair))

    results: list[bool] = []
    for seed in range(1, 97):
        word = seed
        probes = []
        for _ in range(3):
            word = (1664525 * word + 1013904223) % 4294967296
            probes.append((word % 4, word // 4 % 5 - 2, word // 20 % 16))
        results.append(any(all(satisfied(history, *probe) for probe in probes) for history in histories))
    return "".join("1" if found else "0" for found in results)


def main() -> None:
    command = ["lake", "env", "lean", "--run", "experiments/computational_expressions.lean"]
    process = run(command, cwd=REPO, capture_output=True, text=True)
    if process.returncode:
        raise SystemExit(process.stdout + process.stderr)
    *actual, solutions = process.stdout.splitlines()
    for rule in (local_rule, highlife_rule):
        reference = expected(rule)
        assert len(actual) == len(reference), actual
        for frame, (out, want) in enumerate(zip(actual, reference, strict=True)):
            assert out == want, (rule.__name__, frame, out, want)
        assert solutions == search_results(rule), (rule.__name__, solutions)
    print(f"{len(actual)} Lean windows, {sum(map(len, actual))} bits match Life and HighLife")
    print(f"{len(solutions)} sparse searches match brute-force reference simulation for both rules")


if __name__ == "__main__":
    main()
