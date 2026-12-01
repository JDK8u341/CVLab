"""Check independent bit tests and delayed seam births by sparse plane steps."""

from pathlib import Path
from subprocess import run

from cvlab.life import Pattern, Rule, highlife_rule, local_rule, step

REPO = Path(__file__).resolve().parents[1]
RULES = (local_rule, highlife_rule)


def encode(bits: list[bool]) -> str:
    return "".join("1" if bit else "0" for bit in bits)


def bit_replies(rule: Rule, count: int) -> str:
    answers = []
    for word in range(1 << count):
        below = frozenset((3 * i + 1, -1) for i in range(count) if word & (1 << i))
        assert not step(below, rule=rule)
        for index in range(count):
            above = frozenset({(3 * index, 1), (3 * index + 2, 1)})
            assert not step(above, rule=rule)
            result = step(below | above, rule=rule)
            birth = (3 * index + 1, 0) in result
            if not birth:
                assert not any(x >= 1 for x, _ in result)
            assert birth == bool(word & (1 << index))
            answers.append(not birth)
    return encode(answers)


def seam_activity(rule: Rule, state: Pattern, width: int, last: int) -> list[bool]:
    activity = []
    for time in range(last + 1):
        activity.append(any(y == 0 and time <= x <= time + width for x, y in state))
        state = step(state, rule=rule)
    return activity


def late_trace(rule: Rule, k: int) -> str:
    width = 2 * k + 1
    low = frozenset((x, -k - 1) for x in range(width))
    high = frozenset((x, k + 1) for x in range(width + 1))
    # The two single-row donors are already extinct within this moving band horizon.
    extinction = (width + 1) * (1 + width // 2)
    low_quiet = not any(seam_activity(rule, low, width, extinction))
    high_quiet = not any(seam_activity(rule, high, width, extinction))
    history = seam_activity(rule, low | high, width, k + 1)
    assert low_quiet and high_quiet
    assert history == [False] * (k + 1) + [True]
    return encode([low_quiet, high_quiet, not any(history), *history])


def main() -> None:
    command = ["lake", "env", "lean", "--run", "experiments/moving_band_seam_capacity.lean"]
    process = run(command, cwd=REPO, capture_output=True, text=True)
    if process.returncode:
        raise SystemExit(process.stdout + process.stderr)
    actual = process.stdout.splitlines()
    assert len(actual) == 34

    expected_bits = [bit_replies(rule, count) for count in range(1, 6) for rule in RULES]
    expected_late = [late_trace(rule, k) for k in range(12) for rule in RULES]
    assert actual == expected_bits + expected_late
    print(f"{sum(map(len, expected_bits))} bit decisions and {len(expected_late)} delayed seam traces agree")


if __name__ == "__main__":
    main()
