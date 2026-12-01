"""Compare the spaced-word codec and seam probes with sparse plane evolution."""

from collections.abc import Callable, Iterator
from itertools import product
from pathlib import Path
from subprocess import run

from cvlab.life import highlife_rule, local_rule, step


def spaced_words(length: int) -> Iterator[tuple[bool, ...]]:
    for row in product((False, True), repeat=length):
        if all(sum(row[start : start + 3]) <= 1 for start in range(length)):
            yield row


def joint_witnesses(n: int, rule: Callable[[bool, int], bool], seed: int) -> set[str]:
    width = n + 2

    def donor(salt: int) -> set[tuple[int, int]]:
        word = (7919 * (seed + salt) + 4517) * (seed + 2) + 135661
        lower = {(x, -1) for x in range(width) if seed % 3 == 0 and word >> x & 1}
        upper = {(x, 1) for x in range(width) if word >> (x + width) & 1}
        return lower | upper

    def quiet(live: set[tuple[int, int]]) -> bool:
        for time in range(2 * n + 2):
            if any((x, 0) in live for x in range(time, time + width)):
                return False
            live = step(live, rule=rule)
        return True

    opposing = [donor(0), donor(9 + seed % 5)]
    if not all(quiet(live) for live in opposing):
        return set()
    witnesses = set()
    for row in spaced_words(n):
        lower = {(x, -1) for x, lit in enumerate(row) if lit}
        if all(quiet(lower | {(x, y) for x, y in other if y > 0}) for other in opposing):
            witnesses.add("".join(str(int(bit)) for bit in row))
    return witnesses


def verify() -> None:
    root = Path(__file__).resolve().parents[1]
    result = run(
        ["lake", "env", "lean", "--run", "experiments/moving_band_spaced_seam.lean"],
        cwd=root,
        check=True,
        capture_output=True,
        text=True,
    )
    expected = []
    decisions = 0
    for n in (0, 1, 2, 5, 8):
        for rule in (local_rule, highlife_rule):
            for below in (False, True):
                cut = -(10**12) if below else 10**12
                side = -1 if below else 1
                for row in spaced_words(n):
                    donor = {(x, cut + side) for x, live in enumerate(row) if live}
                    replies = []
                    for start in range(n):
                        probe = {(start, cut - side), (start + 2, cut - side)}
                        live = donor | probe
                        quiet = True
                        for time in range(4):
                            quiet &= all((x, cut) not in live for x in range(time, time + n + 2))
                            live = step(live, rule=rule)
                        replies.append(str(int(quiet)))
                        decisions += 1
                    expected.append("".join(str(int(bit)) for bit in row) + "|" + "".join(replies))
    lines = result.stdout.splitlines()
    assert lines[: len(expected)] == expected
    print(f"{len(expected)} spaced-code round trips and {decisions} physical probe decisions agree")

    joint_results = lines[len(expected) :]
    runs = product((1, 2, 4), (local_rule, highlife_rule), range(24))
    accepted = 0
    for line, (n, rule, seed) in zip(joint_results, runs, strict=True):
        tag, actual = line.split("|")
        assert tag == "joint"
        witnesses = joint_witnesses(n, rule, seed)
        if witnesses:
            assert actual in witnesses
        else:
            assert actual == "-"
        accepted += bool(witnesses)
    print(f"{len(joint_results)} joint searches agree, including {accepted} decoded witnesses")


if __name__ == "__main__":
    verify()
