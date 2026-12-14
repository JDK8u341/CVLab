"""Check the seventh-line separation family on the unbounded plane.

These finite regressions use the raw cellular automata, not an interval
formula, a reduced front, or a stored history code. The family has a
common cut: every word ends with eight dead cells. All words of a fixed
length get the same left history, and a dead right continuation.
"""

from cvlab.life import highlife_rule, local_rule, step


def check_terminal(rule):
    # After the common trim and cone restriction, all larger widths
    # give the same 30-step input. The diagonal width is five cells shorter.
    for left in (-25, -30):
        board = {(x, 0) for x in range(left, 22)}
        for _ in range(30):
            board = step(board, rule=rule)
        observed = tuple((0, line - 30) in board for line in range(7))
        assert observed == (False,) * 6 + (left == -25,), (left, observed)
    return 2


def check_family(rule, cut):
    n = max(0, cut - 144) // 8
    prior = 151 + 8 * n - cut
    left = {(x, 0) for x in range(-prior, 0)}
    ages = [78 + 4 * i for i in range(n + 1)]
    queries = 0
    widths = [0] + [143 + 8 * i for i in range(n)] + [cut - 8]
    for j, width in enumerate(widths, start=-1):
        # The last (open) run joins the left history. All shorter runs
        # are separated from the very same history by at least one gap.
        board = left | {(x, 0) for x in range(cut - 8 - width, cut - 8)}
        for age in range(1, ages[-1] + 1):
            board = step(board, rule=rule)
            if age not in ages:
                continue
            i = (age - 78) // 4
            x = cut - age
            observed = tuple((x, line - age) in board for line in range(7))
            assert observed == (False,) * 6 + (i == j,), (cut, prior, age, j, observed)
            queries += 1
    return queries


if __name__ == "__main__":
    # Smallest cut, both sides of the transition at 152, all eight
    # residues, and a larger family with a nonempty common history.
    cuts = [9, 77, 78, 143, 144, 151, *range(152, 160), 166, 200]
    for rule in (local_rule, highlife_rule):
        samples = check_terminal(rule)
        count = sum(check_family(rule, cut) for cut in cuts)
        print(f"{rule.__name__}: {samples} terminal checks, {count} direct "
              "readings; identity matrices and dark controls matched.")
