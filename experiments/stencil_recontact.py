"""Measure the separator of two pinned label-258 windows by plane replay."""

from argparse import ArgumentParser
from random import Random

from cvlab.life import Rule, highlife_rule, local_rule, step
from stencil_interfaces import read
from stencil_xor_periods import ROWS, advance_seams, allowed_triples


def plane_columns(base: int, columns: tuple[int, ...]) -> set[tuple[int, int]]:
    return {
        (x, i - 2)
        for x, column in enumerate(columns, base)
        for i in range(5)
        if column >> i & 1
    }


def check(rule: Rule, right: tuple[int, ...]) -> None:
    left = (3, 11, 2, 0)
    left_rows, right_rows, joint_rows = set(), set(), set()
    for seam in range(32):
        if read(step(plane_columns(-2, (*left, seam)), rule=rule), (0, 0)) == 258:
            left_rows.add(seam)
        if read(step(plane_columns(2, (seam, *right)), rule=rule), (4, 0)) == 258:
            right_rows.add(seam)
        after = step(plane_columns(-2, (*left, seam, *right)), rule=rule)
        if read(after, (0, 0)) == read(after, (4, 0)) == 258:
            joint_rows.add(seam)
    assert sorted(left_rows) == [0, 1, 2, 4, 8, 9, 15, 16, 17, 18, 20, 24, 25]
    assert sorted(right_rows) == [3, 5, 6, 7, 11, 19, 29, 30, 31]
    assert joint_rows == left_rows & right_rows == set()
    witnesses = []
    for i in range(5):
        a, b = min((a, b) for a in left_rows for b in right_rows if a ^ b == 1 << i)
        witnesses.append((a, b))
    print(f"{rule.__name__}: {len(left_rows)} left rows, {len(right_rows)} right rows, no common row")
    print(f"  Witnesses for omitting each separator cell: {witnesses}")


def reachable_end(allowed: list[list[int]], exterior: tuple[int, ...], known: list[int]) -> set[int]:
    permitted = [{row for row in ROWS if (row ^ value) & mask == 0}
                 for value, mask in zip(exterior, known, strict=True)]
    states = frozenset(a | (b << 5) for a in permitted[0] for b in permitted[1])
    for column, wanted in enumerate((0, 3, 0), start=2):
        states = advance_seams(allowed[wanted], states, backward=False)
        if column < len(permitted):
            states = frozenset(seam for seam in states if seam >> 5 in permitted[column])
    return {seam >> 5 for seam in states}


def search_fewer_pins(rule: Rule, right: tuple[int, ...], rng: Random) -> None:
    allowed = allowed_triples(rule)
    # Both scans move from the exterior towards the shared column.
    exterior = ((3, 11, 2, 0), right[::-1])

    def separated(masks: list[list[int]]) -> bool:
        return reachable_end(allowed, exterior[0], masks[0]).isdisjoint(reachable_end(allowed, exterior[1], masks[1]))

    best_size = 41
    best_masks: list[list[int]] = []
    for trial in range(36):
        masks = [[31] * 4 for _ in exterior]
        order = list(range(40))
        if trial:
            rng.shuffle(order)
        for bit in order:
            side, index = divmod(bit, 20)
            column, y = divmod(index, 5)
            masks[side][column] ^= 1 << y
            if not separated(masks):
                masks[side][column] ^= 1 << y
        kept = sum(mask.bit_count() for part in masks for mask in part)
        if kept < best_size:
            best_size, best_masks = kept, masks

    assert separated(best_masks)
    for part in best_masks:
        for column, mask in enumerate(part):
            for y in range(5):
                if mask >> y & 1:
                    part[column] ^= 1 << y
                    assert not separated(best_masks)
                    part[column] ^= 1 << y
    print(f"{rule.__name__}: {best_size} exterior pins in an inclusion-minimal conflict, masks {best_masks}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--minimize", action="store_true", help="search for inclusion-minimal exterior pins")
    args = parser.parse_args()
    rng = Random(258)
    for active_rule, outside in ((local_rule, (2, 6, 0, 0)), (highlife_rule, (6, 28, 16, 0))):
        check(active_rule, outside)
        if args.minimize:
            search_fewer_pins(active_rule, outside, rng)
