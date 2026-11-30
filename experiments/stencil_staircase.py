"""Check physical staircase joins and coupling between the two outer rows."""

from dataclasses import dataclass
from itertools import accumulate, combinations, product
from random import Random

from cvlab.life import Rule, highlife_rule, local_rule, step
from stencil_interfaces import read, update_stencil_row
from stencil_xor_periods import BLOCK, ROWS, advance_block, allowed_triples


@dataclass(frozen=True)
class Band:
    x: int
    y: int
    gaps: tuple[int, ...]

    @property
    def height(self) -> int:
        return 5 + sum(self.gaps)

    def centers(self) -> list[tuple[int, int]]:
        return [(self.x, self.y + 2 + dy) for dy in accumulate(self.gaps, initial=0)]

    def sites(self) -> set[tuple[int, int]]:
        return {(self.x + dx, self.y + dy) for dx in range(-2, 3) for dy in range(self.height)}

    def row_targets(self) -> list[int | None]:
        targets = [None] * (self.height - 2)
        for dy in accumulate(self.gaps, initial=0):
            targets[dy:dy + 3] = BLOCK
        return targets

    def rows(self, seed: set[tuple[int, int]]) -> list[int]:
        return [
            sum(1 << i for i in range(5) if (self.x + i - 2, self.y + dy) in seed)
            for dy in range(self.height)
        ]


def accepted_rows(allowed: list[list[int]], band: Band, bottom: int, top: int | None = None) -> list[int]:
    reachable = {bottom | (b << 5) for b in ROWS}
    history: list[dict[int, int]] = []
    for target in band.row_targets():
        candidates = range(32768) if target is None else allowed[target]
        predecessors: dict[int, int] = {}
        for triple in candidates:
            low, high = triple & 1023, triple >> 5
            if low in reachable:
                predecessors.setdefault(high, low)
        history.append(predecessors)
        reachable = set(predecessors)
    trail = []
    seam = min(last for last in reachable if top is None or last >> 5 == top)
    for neighbors in reversed(history):
        trail.append(seam >> 5)
        seam = neighbors[seam]
    return [seam & 31, seam >> 5, *reversed(trail)]


def staircase(east: tuple[int, ...], gaps: tuple[tuple[int, ...], ...]) -> list[Band]:
    bands = [Band(-13, -9, gaps[0])]
    for shift, inside in zip(east, gaps[1:], strict=True):
        prior = bands[-1]
        bands.append(Band(prior.x + shift, prior.y + prior.height - 1, inside))
    return bands


def compare(rule: Rule, bands: list[Band], seed: set[tuple[int, int]]) -> bool:
    after = step(seed, rule=rule)
    per_band = []
    for band in bands:
        rows = band.rows(seed)
        local = all(
            target is None or update_stencil_row(rule, *rows[i:i + 3]) == target
            for i, target in enumerate(band.row_targets())
        )
        assert local == all(read(after, center) == 258 for center in band.centers())
        per_band.append(local)
    return all(per_band)


def check_staircase(rule: Rule, allowed: list[list[int]], rng: Random) -> None:
    east = (0, 1, 3, 8, 4, 2)
    gaps = ((3, 5), (), (4, 3), (3, 3, 4), (5,), (4,), (3, 4, 5))
    bands = staircase(east, gaps)
    centers = [c for band in bands for c in band.centers()]
    sites = set().union(*(band.sites() for band in bands))
    squares = {(x + i, y + j) for x, y in centers for i, j in product(range(-2, 3), repeat=2)}
    assert sites == squares
    assert len(sites) == sum(5 * band.height for band in bands) - sum(max(0, 5 - d) for d in east)

    shared_row = rng.randrange(32)
    planted: dict[tuple[int, int], bool] = {}
    for i, band in enumerate(bands):
        rows = accepted_rows(allowed, band, shared_row)
        for y, row in enumerate(rows, band.y):
            for j in range(5):
                site = (band.x + j - 2, y)
                bit = bool(row & (1 << j))
                assert planted.setdefault(site, bit) == bit
        if i < len(east):
            shifted = east[i]
            shared_row = (rows[-1] >> shifted) | (rng.randrange(1 << min(5, shifted)) << max(0, 5 - shifted))
    assert set(planted) == sites
    seed = {site for site, active in planted.items() if active}
    exterior = {(x + i, y + j) for x, y in centers
                for i, j in product(range(-3, 4), repeat=2)} - squares
    assert compare(rule, bands, seed | {p for p in exterior if rng.getrandbits(1)})
    points = sorted(sites)
    assert any(not compare(rule, bands, seed ^ {point}) for point in points[:25])
    for _ in range(30):
        random_seed = {p for p in points if rng.getrandbits(1)}
        compare(rule, bands, random_seed | {p for p in exterior if rng.getrandbits(1)})
    print(f"{rule.__name__} staircase has {len(bands)} bands, {len(centers)} windows and {len(sites)} distinct input cells")


def smallest_projection_obstruction(pairs: set[int]) -> list[tuple[tuple[int, ...], list[int]]]:
    # The lower row occupies bits 0 through 4 and the upper row occupies 5 through 9.
    for count in range(1, 11):
        missing = []
        for positions in combinations(range(10), count):
            mask = sum(1 << i for i in positions)
            projected = {pair & mask for pair in pairs}
            if len(projected) != 1 << count:
                missing.append((positions, sorted({x & mask for x in range(1024)} - projected)))
        if missing:
            return missing
    return []


def check_pairs(rule: Rule, allowed: list[list[int]]) -> None:
    reachable = [frozenset(a | (b << 5) for b in ROWS) for a in ROWS]
    results = []
    for n in range(1, 5):
        reachable = [advance_block(allowed, state, backward=False) for state in reachable]
        missing = [(a, b) for a, state in enumerate(reachable) for b in ROWS
                   if not any((seam >> 5) == b for seam in state)]
        if n == 1 and rule is local_rule:
            assert len(missing) == 48 and missing[0] == (14, 2)
        else:
            assert not missing
        results.append(1024 - len(missing))
        if n == 1:
            pairs = {a | ((seam >> 5) << 5) for a, state in enumerate(reachable) for seam in state}
            smallest = smallest_projection_obstruction(pairs)
            if rule is local_rule:
                assert smallest == [((1, 2, 3, 6, 7, 8), [78, 142, 270])]
                print(f"{rule.__name__} smallest partial endpoint obstructions {smallest}")
            else:
                assert not smallest
    print(f"{rule.__name__} allowed pairs of outer rows for one through four windows {results}")


if __name__ == "__main__":
    for active_rule in (local_rule, highlife_rule):
        tables = allowed_triples(active_rule)
        check_staircase(active_rule, tables, Random(258))
        check_pairs(active_rule, tables)
