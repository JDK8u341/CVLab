"""Compare finite candidate search and returned witnesses with sparse plane replay."""

from itertools import product
from pathlib import Path
from subprocess import run

from cvlab.life import Rule, highlife_rule, local_rule
from moving_band_seam_chain import donor, permanent, stitch, trajectory

REPO = Path(__file__).resolve().parents[1]
CUTS = (-2, -1, 3)
SIZES = (2, 3, 3, 2)
RULES = (local_rule, highlife_rule)


def reference(width: int, seed: int, rule: Rule) -> set[str]:
    offsets = (0, 11, 17, 29)
    pools = [
        [donor(width, seed + offset + 37 * i, CUTS[max(0, j - 1) : j + 1]) for i in range(size)]
        for j, (offset, size) in enumerate(zip(offsets, SIZES, strict=True))
    ]
    traces = set()
    for donors in product(*pools):
        meets = all(
            all(permanent(width, state, cut, rule) for state in (below, above, stitch(cut, below, above)))
            for cut, below, above in zip(CUTS, donors[:-1], donors[1:], strict=True)
        )
        if meets:
            seed_pattern = donors[-1]
            for cut, below in reversed(tuple(zip(CUTS, donors[:-1], strict=True))):
                seed_pattern = stitch(cut, below, seed_pattern)
            traces.add(
                "".join(
                    "1" if (time + col, row) in current else "0"
                    for time, current in enumerate(trajectory(seed_pattern, rule, 4))
                    for row in range(-9, 10)
                    for col in range(width + 1)
                )
            )
    return traces


def main() -> None:
    command = ["lake", "env", "lean", "--run", "experiments/moving_band_seam_candidates.lean"]
    process = run(command, cwd=REPO, capture_output=True, text=True)
    if process.returncode:
        raise SystemExit(process.stdout + process.stderr)

    answers = process.stdout.splitlines()
    assert len(answers) == 128
    accepted, bits = 0, 0
    for index, result in enumerate(answers):
        sample, rule_index = divmod(index, 2)
        expected = reference(1 + sample % 4, sample + 1, RULES[rule_index])
        if result == "-":
            assert not expected, (index, len(expected))
        else:
            assert result in expected, (index, len(expected), result)
            accepted += 1
            bits += len(result)
    print(f"{len(answers)} finite candidate searches agree, with {accepted} witnesses and {bits} readout bits")


if __name__ == "__main__":
    main()
