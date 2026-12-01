"""Compare packed two-time seam probes to an independent sparse plane simulation."""

from pathlib import Path
from subprocess import run

from cvlab.life import Rule, highlife_rule, local_rule, step

REPO = Path(__file__).resolve().parents[1]


def replies(rule: Rule, early_count: int) -> str:
    width = 3 * early_count + 6
    east = 3 * early_count + 3
    answers = []
    for word in range(1 << (early_count + 1)):
        bits = [bool(word & (1 << index)) for index in range(early_count + 1)]
        donor = {(3 * index + 1, -1) for index in range(early_count) if bits[index]}
        if bits[-1]:
            donor.update((east + col, -2) for col in range(3))
        answers.append(True)  # The original payload is recovered by the Lean encoder.
        for index, bit in enumerate(bits):
            delayed = index == early_count
            probe = (
                {(east + col, 2) for col in range(4)}
                if delayed
                else {(3 * index, 1), (3 * index + 2, 1)}
            )
            lower, upper, joint = donor, probe, donor | probe
            passed = True
            trace = []
            # The existing permanent-seam criterion certifies this horizon.
            for generation in range(2 * width):
                if any(y == 0 and generation <= x <= generation + width
                       for state in (lower, upper, joint) for x, y in state):
                    passed = False
                if generation <= 2:
                    trace.append([(generation + col, 0) in joint for col in range(width + 1)])
                lower, upper, joint = (step(state, rule=rule) for state in (lower, upper, joint))
            time, column = (2, east - 1) if delayed else (1, 3 * index)
            assert trace[time][column] == bit
            assert passed == (not bit)
            if delayed:
                assert not any(trace[0] + trace[1])
            answers.extend((passed, bit))
            answers.extend(cell for row in trace for cell in row)
    return "".join("1" if value else "0" for value in answers)


def main() -> None:
    result = run(
        ["lake", "env", "lean", "--run", "experiments/moving_band_delayed_probe.lean"],
        cwd=REPO, capture_output=True, text=True,
    )
    if result.returncode:
        raise SystemExit(result.stdout + result.stderr)
    cases = range(5)
    expected = [replies(rule, count) for count in cases for rule in (local_rule, highlife_rule)]
    assert result.stdout.splitlines() == expected
    words = 2 * sum(2 ** (count + 1) for count in cases)
    probes = 2 * sum((count + 1) * 2 ** (count + 1) for count in cases)
    reads = sum(map(len, expected)) - words - 2 * probes
    print(f"{words} round trips, {probes} probes and {reads} observed seam cells agree")


if __name__ == "__main__":
    main()
