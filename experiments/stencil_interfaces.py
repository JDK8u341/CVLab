"""Measure one-step completion classes and check their planar compatibility."""

from collections import defaultdict
from itertools import combinations, product
from random import Random

from cvlab.life import MOORE_OFFSETS, Cell, Rule, highlife_rule, local_rule, step

OFFSETS = (*MOORE_OFFSETS, (0, 0))
SATURATED = 511
SIX_REQUESTS = [((0, 0), SATURATED), ((-2, -2), 0), ((-2, 1), 16),
                ((1, -2), 64), ((0, 2), 5), ((2, 0), 33)]
HORIZONTAL_FOUR = [((0, 0), SATURATED), ((-2, 0), 132), ((-1, 0), 194), ((2, 0), 0)]
PREIMAGE_WITNESSES = (6, 5, 3, 7, 133, 7, 7, 7, 7, 133, 7, 7, 7, 7, 133,
                      97, 97, 97, 193, 4225, 3073, 3073, 3073, 6145, 20483)

type Request = tuple[Cell, int]


def signature_classes(rule: Rule) -> dict[int, list[int]]:
    """Group masks by their full response table, independently of the closed form."""
    outcomes = [rule(bool(mask & 256), (mask & 255).bit_count()) for mask in range(512)]
    classes: dict[bytes, list[int]] = defaultdict(list)
    for mask in range(512):
        classes[bytes(outcomes[mask | extra] for extra in range(512))].append(mask)
    return {SATURATED if SATURATED in masks else masks[0]: masks for masks in classes.values()}


def sites(center: Cell) -> tuple[Cell, ...]:
    x, y = center
    return tuple((x + dx, y + dy) for dx, dy in OFFSETS)


def bits(mask: int) -> tuple[bool, ...]:
    return tuple(bool(mask & (1 << index)) for index in range(9))


def read(state: set[Cell] | frozenset[Cell], center: Cell) -> int:
    return sum(1 << i for i, point in enumerate(sites(center)) if point in state)


def realize(requests: list[Request], classes: dict[int, list[int]]) -> bool:
    """Try allowed local masks, enforcing equality on physically shared cells."""
    constraints = sorted(((sites(center), sorted(classes[label], key=int.bit_count, reverse=True))
                          for center, label in requests),
                         key=lambda constraint: len(constraint[1]))

    def fit(index: int, placed: dict[Cell, bool]) -> bool:
        if index == len(constraints):
            return True
        points, masks = constraints[index]
        known = sum(1 << i for i, point in enumerate(points) if point in placed)
        live = sum(1 << i for i, point in enumerate(points) if placed.get(point))
        for mask in masks:
            if mask & known == live:
                partial = dict(zip(points, bits(mask), strict=True))
                if fit(index + 1, placed | partial):
                    return True
        return False

    return fit(0, {})


def maximal_check(requests: list[Request], classes: dict[int, list[int]]) -> bool:
    disabled = {
        point
        for center, label in requests
        for i, point in enumerate(sites(center))
        if label != SATURATED and all(not (mask & (1 << i)) for mask in classes[label])
    }
    return all(
        sum(1 << i for i, point in enumerate(sites(center)) if point not in disabled) in classes[label]
        for center, label in requests
    )


def horizontal_counts(classes: dict[int, list[int]]) -> tuple[int, int]:
    code = {mask: label for label, masks in classes.items() for mask in masks}
    indices = [((dx + 1), dy + 1) for dx, dy in OFFSETS]

    def label(columns: tuple[int, ...]) -> int:
        return code[sum(((columns[x] >> y) & 1) << i for i, (x, y) in enumerate(indices))]

    return tuple(len({
        tuple(label(columns[i:i + 3]) for i in range(length))
        for columns in product(range(8), repeat=length + 2)
    }) for length in (2, 3))


def horizontal_cover(highlife: bool) -> None:
    target = set(OFFSETS)
    kinds = (set(), target) if highlife else (set(), set(MOORE_OFFSETS), target)
    most = 0
    for choices in product(kinds, repeat=4):
        cover = [{(x + delta, y) for x, y in shape} & target
                 for delta, shape in zip((-2, -1, 1, 2), choices, strict=True)]
        complete = set().union(*cover)
        need = next(size for size in range(5) if any(
            set().union(*chosen) == complete for chosen in combinations(cover, size)
        ))
        most = max(most, need)
    assert most == (2 if highlife else 3)


def update_stencil_row(rule: Rule, a: int, b: int, c: int) -> int:
    result = 0
    for x in range(1, 4):
        live = bool(b & (1 << x))
        neighbors = sum(((row >> (x - 1)) & 7).bit_count() for row in (a, b, c)) - live
        result |= rule(live, neighbors) << (x - 1)
    return result


def row_preimage_tables(rule: Rule, targets: tuple[int, ...]) -> list[list[list[int]]]:
    """Record the transfer of input multiplicities across successive row pairs."""
    rows = range(32)
    counts = [[1 for _ in rows] for _ in rows]
    tables = []
    for target in targets:
        following = [[0 for _ in rows] for _ in rows]
        for a, b, c in product(rows, repeat=3):
            if counts[a][b] and update_stencil_row(rule, a, b, c) == target:
                following[b][c] += counts[a][b]
        counts = following
        tables.append(following)
    return tables


def count_square_preimages(rule: Rule, bottom: int, middle: int, top: int) -> int:
    """Count 5-by-5 input blocks using only the last pair of input rows."""
    return sum(map(sum, row_preimage_tables(rule, (bottom, middle, top))[-1]))


def verify_clause_layout(rule: Rule, encoded: dict[int, int]) -> None:
    fixed = {(-2, -2), (-1, -2)}
    pins = ((-1, -1), (0, 0), (0, -2))
    clauses = [(0, 1, 2), (0, 2, 3), (1, 2, 3)]
    for values in product((False, True), repeat=4):
        seeds = [fixed | {site for site, name in zip(pins, names, strict=True) if values[name]}
                 for names in clauses]
        seed = {(x + 5 * i, y) for i, cells in enumerate(seeds) for x, y in cells}
        successor = step(seed, rule=rule)
        observed = [encoded[read(successor, (5 * i, 0))] == 1 for i in range(len(clauses))]
        assert observed == [sum(values[name] for name in clause) == 1 for clause in clauses]


def verify_independent_readout(rule: Rule, encoded: dict[int, int]) -> None:
    anchors = ((-20, 5), (-15, 5), (-20, 0), (10**9, -10**9))
    live = {(x, -1) for x in (-1, 0, 1)}
    for choices in product((False, True), repeat=len(anchors)):
        seed = {(x + a, y + b) for (a, b), use in zip(anchors, choices, strict=True)
                if use for x, y in live}
        next_state = step(seed, rule=rule)
        reads = tuple(encoded[read(next_state, anchor)] == 258 for anchor in anchors)
        assert reads == choices


def main() -> None:
    rng = Random(1729)
    for rule, counts, triple in (
        (local_rule, (131, 1102, 7505), (2, SATURATED, 2)),
        (highlife_rule, (341, 2449, 17435), (18, SATURATED, 10)),
    ):
        classes = signature_classes(rule)
        assert (len(classes), *horizontal_counts(classes)) == counts
        horizontal_cover(rule is highlife_rule)
        three_requests = [((i, 0), label) for i, label in enumerate(triple)]
        assert not realize(three_requests, classes)
        assert all(realize(list(pair), classes) for pair in combinations(three_requests, 2))
        assert not realize(SIX_REQUESTS, classes)
        assert all(realize(list(proper), classes) for proper in combinations(SIX_REQUESTS, 5))
        deletions = [realize(list(proper), classes) for proper in combinations(HORIZONTAL_FOUR, 3)]
        assert not realize(HORIZONTAL_FOUR, classes)
        assert deletions == ([True] * 4 if rule is local_rule else [False, True, False, True])
        encoded = {mask: label for label, masks in classes.items() for mask in masks}
        assert classes[258] == [258]
        preimages = count_square_preimages(rule, 2, 2, 0)
        assert preimages == (280_539 if rule is local_rule else 190_943)
        verify_clause_layout(rule, encoded)
        verify_independent_readout(rule, encoded)
        # The next stencil only reads cells in this radius-two square.
        largest = set(product(range(-2, 3), repeat=2)).difference(sites((1, 1)))
        witness = {(-2, -2), (0, -2), (-2, 0)}
        assert read(largest, (1, 1)) == read(witness, (1, 1)) == 0
        assert encoded[read(step(largest, rule=rule), (0, 0))] == 80
        assert encoded[read(step(witness, rule=rule), (0, 0))] == 1
        quiet = set(sites((-1, -1)))
        # Clearing the initial square fixes the affected birth bit,
        # regardless of any cells outside that square.
        assert not ((-1, -1) in step(largest - quiet, rule=rule))
        square = [(x, y) for y in range(-2, 3) for x in range(-2, 3)]
        for i, mask in enumerate(PREIMAGE_WITNESSES):
            seed = {point for j, point in enumerate(square) if mask & (1 << j)}
            before = encoded[read(step(seed, rule=rule), (0, 0))]
            after = encoded[read(step(seed ^ {square[i]}, rule=rule), (0, 0))]
            assert (before == 1) != (after == 1)
        for _ in range(360):
            seed = {(x, y) for x, y in product(range(-3, 4), repeat=2) if rng.randrange(2)}
            requests = []
            for _ in range(rng.randint(1, 5)):
                center = (rng.randint(-2, 2), rng.randint(-2, 2))
                if rng.randrange(3):
                    label = encoded[read(seed, center)]
                else:
                    label = rng.choice(tuple(classes))
                requests.append((center, label))
            assert maximal_check(requests, classes) == realize(requests, classes)
        print(f"{rule.__name__}: {counts[0]} classes, {counts[1]} pairs, {counts[2]} triples")
        print("  both projection obstructions reproduced; exact solvers agreed on 360 layouts")
        print(f"  feasible three-request projections of the horizontal four: {sum(deletions)}/4")
        print("  the one-layer maximal state fails the next layer, which has a three-cell witness")
        print("  all 25 time-zero cells are essential for the same future label")
        print(f"  label 258 has {preimages:,} square preimages by two-row transfer")
        print("  three translated clauses share four named Boolean values")
        print("  16 assignments of four separated preimages preserve every one-step readout")


if __name__ == "__main__":
    main()
