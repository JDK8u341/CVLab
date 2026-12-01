"""Compare the spaced-word codec and seam probes with sparse plane evolution."""

from collections.abc import Iterator
from itertools import product
from pathlib import Path
from subprocess import run

from cvlab.life import highlife_rule, local_rule, step


def spaced_words(length: int) -> Iterator[tuple[bool, ...]]:
    for row in product((False, True), repeat=length):
        if all(sum(row[start : start + 3]) <= 1 for start in range(length)):
            yield row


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
    assert result.stdout.splitlines() == expected
    print(f"{len(expected)} spaced-code round trips and {decisions} physical probe decisions agree")


if __name__ == "__main__":
    verify()
