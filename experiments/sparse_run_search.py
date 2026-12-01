"""Check the sparse Lean solver against independent Life and HighLife replay."""

from collections.abc import Sequence
from functools import cache
from itertools import product
from pathlib import Path
from subprocess import run

from cvlab.life import Pattern, Rule, highlife_rule, local_rule, step

type Probe = tuple[int, int, int]

REPO = Path(__file__).resolve().parents[1]


def probes_for(seed: int) -> list[Probe]:
    probes = []
    for _ in range(3):
        seed = (1664525 * seed + 1013904223) % 4294967296
        probes.append((seed % 3, seed // 3 % 5 - 2, seed // 15 % 16))
    return probes


@cache
def timeline(active: tuple[int, ...], rule: Rule) -> tuple[Pattern, ...]:
    initial = frozenset((1, y) for y in active)
    first = step(initial, rule=rule)
    return initial, first, step(first, rule=rule)


def observations(probes: Sequence[Probe], active: tuple[int, ...], rule: Rule) -> list[int]:
    history = timeline(active, rule)
    return [
        2 * ((time, row) in history[time]) + ((time + 1, row) in history[time])
        for time, row, _ in probes
    ]


def accepts(probes: Sequence[Probe], active: tuple[int, ...], rule: Rule) -> bool:
    return all(
        mask & (1 << pair)
        for (_, _, mask), pair in zip(probes, observations(probes, active, rule), strict=True)
    )


def earliest_end(probes: Sequence[Probe], rule: Rule) -> int | None:
    radius = max(abs(row) + time for time, row, _ in probes)
    rows = range(-radius, radius + 1)
    return min(
        (
            active[-1] if active else -radius - 2
            for bits in product((False, True), repeat=len(rows))
            if accepts(probes, active := tuple(row for row, bit in zip(rows, bits, strict=True) if bit), rule)
        ),
        default=None,
    )


def main() -> None:
    command = ["lake", "env", "lean", "--run", "experiments/sparse_run_search.lean"]
    process = run(command, cwd=REPO, capture_output=True, text=True)
    if process.returncode:
        raise SystemExit(process.stdout + process.stderr)
    results = process.stdout.splitlines()
    assert len(results) == 192
    satisfiable = 0
    for seed, result in enumerate(results, 1):
        probes = probes_for(seed)
        radius = max(abs(row) + time for time, row, _ in probes)
        if result == "-":
            for rule in (local_rule, highlife_rule):
                assert earliest_end(probes, rule) is None, (seed, rule.__name__, probes)
            continue

        satisfiable += 1
        encoded, sampled = result.split("|")
        reported = list(map(int, sampled.split()))
        marker, *coordinates = encoded.split()
        assert marker == "+"
        intervals = list(zip(map(int, coordinates[::2]), map(int, coordinates[1::2]), strict=True))
        assert len(intervals) <= len(probes)
        assert all(-radius <= lo <= hi <= radius for lo, hi in intervals)
        assert all(hi + 2 <= next_lo for (next_lo, _), (_, hi) in zip(intervals, intervals[1:]))
        active = tuple(sorted(y for lo, hi in intervals for y in range(lo, hi + 1)))
        finish = active[-1] if active else -radius - 2
        for rule in (local_rule, highlife_rule):
            assert reported == observations(probes, active, rule), (seed, rule.__name__, probes, reported)
            assert accepts(probes, active, rule), (seed, rule.__name__, probes, intervals)
            assert finish == earliest_end(probes, rule), (seed, rule.__name__, probes, intervals)

    print(f"{len(results)} schedules match both rules, including {satisfiable} witnesses and indexed windows")


if __name__ == "__main__":
    main()
