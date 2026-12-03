"""Compare open Hickerson prefixes using the archived component table."""

from collections import defaultdict
from itertools import combinations, product

from cvlab.hickerson import COMPONENTS, TRANSITIONS, Fragment, join
from cvlab.life import Pattern


def normalized(fragment: Fragment) -> tuple[Pattern, int]:
    x0, y0 = min(fragment.cells, key=lambda point: (point[1], point[0]))
    return frozenset((x - x0, y - y0) for x, y in fragment.cells), fragment.height - y0


def differs(left: tuple[Pattern, int | None], right: tuple[Pattern, int | None]) -> bool:
    # A finished fragment has certified blank rows after its last panel.
    left_cells, left_cut = left
    right_cells, right_cut = right
    return any(
        (left_cut is None or y < left_cut) and (right_cut is None or y < right_cut)
        for _, y in left_cells ^ right_cells
    )


def prefix(first: str, second: str | None) -> tuple[Pattern, int | None]:
    if second is None:
        cells, _ = normalized(COMPONENTS[first])
        return cells, None
    return normalized(join(COMPONENTS[first], COMPONENTS[second]))


def main() -> None:
    successors: dict[str, list[str]] = defaultdict(list)
    for parent, child in sorted(TRANSITIONS):
        successors[parent].append(child)
    starts = sorted(COMPONENTS)
    samples = {label: normalized(COMPONENTS[label]) for label in starts}
    pending = [
        (left, right)
        for left, right in combinations(starts, 2)
        if not differs(samples[left], samples[right])
    ]
    assert pending == [("A2", "B2")]
    checked = 0
    for left, right in pending:
        for after_left, after_right in product(
            [None, *successors[left]], [None, *successors[right]]
        ):
            assert differs(prefix(left, after_left), prefix(right, after_right))
            checked += 1
    print(f"{len(starts)} oriented labels have {len(pending)} unresolved first-panel pair.")
    print(f"The first seam or a known end distinguishes all {checked} extensions of A2/B2.")

    words = list(COMPONENTS.values())
    signatures: set[Pattern] = set()
    for depth in range(1, 8):
        distinct_before = len(signatures)
        signatures.update(normalized(fragment)[0] for fragment in words)
        assert len(signatures) - distinct_before == len(words)
        print(f"{depth} panels: {len(words)} distinct open fragments, including across lengths.")
        if depth < 7:
            words = [
                join(fragment, COMPONENTS[child])
                for fragment in words
                for child in successors[fragment.last]
            ]


if __name__ == "__main__":
    main()
