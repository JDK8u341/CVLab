"""Replay locally planted folded strips and forks on the free plane."""

from itertools import pairwise, product
from random import Random

from cvlab.life import Rule, highlife_rule, local_rule, step
from stencil_interfaces import read
from stencil_staircase import Band, accepted_rows, compare, staircase
from stencil_xor_periods import allowed_triples


def plant(
    band: Band, allowed: list[list[int]], cells: dict[tuple[int, int], bool], rng: Random,
    *, bottom: int | None = None, top: int | None = None,
) -> None:
    if bottom is None:
        bottom = 0
        for column in range(5):
            site = (band.x + column - 2, band.y)
            bit = cells[site] if site in cells else bool(rng.getrandbits(1))
            bottom |= bit << column
    rows = accepted_rows(allowed, band, bottom, top)
    assert rows[0] == bottom and (top is None or rows[-1] == top)
    for y, row in enumerate(rows, band.y):
        for column in range(5):
            site = (band.x + column - 2, y)
            bit = bool(row & (1 << column))
            assert cells.setdefault(site, bit) == bit


def replay(rule: Rule, allowed: list[list[int]], bands: list[Band], rng: Random, footprint_size: int) -> None:
    centers = [center for band in bands for center in band.centers()]
    sites = set().union(*(band.sites() for band in bands))
    neighborhood = {(x + dx, y + dy) for x, y in centers for dx, dy in product(range(-2, 3), repeat=2)}
    assert sites == neighborhood
    assert len(sites) == footprint_size
    exterior = sorted({(x + dx, y + dy) for x, y in centers
                       for dx, dy in product(range(-3, 4), repeat=2)} - sites)
    for _ in range(12):
        cells: dict[tuple[int, int], bool] = {}
        for band in bands:
            plant(band, allowed, cells, rng)
        assert cells.keys() == sites
        noise = {p for p in exterior if rng.getrandbits(1)}
        accepted = {p for p, live in cells.items() if live} | noise
        assert compare(rule, bands, accepted)
        site = rng.choice(sorted(sites))
        compare(rule, bands, accepted ^ {site})
        compare(rule, bands, noise | {p for p in sorted(sites) if rng.getrandbits(1)})


def check_prescribed_ends(rule: Rule, allowed: list[list[int]], fork: list[Band], rng: Random) -> None:
    for windows in (2, 5, 13):
        band = Band(5, -5, (3,) * (windows - 1))
        for _ in range(8):
            cells: dict[tuple[int, int], bool] = {}
            plant(band, allowed, cells, rng, bottom=rng.randrange(32), top=rng.randrange(32))
            assert compare(rule, [band], {p for p in cells if cells[p]})
    for _ in range(32):
        cells = {}
        plant(fork[0], allowed, cells, rng, bottom=rng.randrange(32), top=0)
        for arm in fork[1:]:
            plant(arm, allowed, cells, rng, bottom=0, top=rng.randrange(32))
        assert compare(rule, fork, {p for p in cells if cells[p]})


def horizontal_contacts(rule: Rule, rng: Random) -> None:
    # A five-bit column pair (9, 22) returns after two or three columns.
    targets = [-8]
    for gap in (2, 3, 4, 5, *(rng.randrange(2, 12) for _ in range(16))):
        targets.append(targets[-1] + gap)
    columns = [12, 9, 22]
    for left, right in pairwise(targets):
        gap = right - left
        if gap % 2:
            columns.extend((25, 9, 22))
            gap -= 3
        for _ in range(gap // 2):
            columns.extend((9, 22))
    columns.extend((9, 22))
    y = 6
    seed = {(x, y + i - 2) for x, mask in enumerate(columns, targets[0] - 2)
            for i in range(5) if mask & (1 << i)}
    after = step(seed, rule=rule)
    assert all(read(after, (x, y)) == 258 for x in targets)
    assert all(read(after, (x + 1, y)) != 258 for x in targets)
    print(f"{rule.__name__}: {len(targets)} horizontal targets with minimum spacing two")


def main() -> None:
    shifts = (3, -2, 0, 8, -7, 1)
    gaps = ((3, 5), (), (4, 3), (3, 3, 4), (5,), (4,), (3, 4, 5))
    folded = staircase(shifts, gaps)
    folded_size = sum(5 * band.height for band in folded) - sum(max(0, 5 - abs(dx)) for dx in shifts)
    fork = [Band(0, 0, ()), Band(-3, 4, ()), Band(3, 4, ())]
    assert len(fork[0].sites() & fork[1].sites()) == len(fork[0].sites() & fork[2].sites()) == 2
    assert fork[1].sites().isdisjoint(fork[2].sites())
    for rule in (local_rule, highlife_rule):
        allowed = allowed_triples(rule)
        rng = Random(258)
        replay(rule, allowed, folded, rng, folded_size)
        replay(rule, allowed, fork, rng, 71)
        print(f"{rule.__name__}: folded strip {folded_size} cells, two-contact fork 71 cells")
        check_prescribed_ends(rule, allowed, fork, rng)
        print(f"{rule.__name__}: prescribed ends replayed for lengths 2, 5, 13 and for the fork")
        horizontal_contacts(rule, rng)


if __name__ == "__main__":
    main()
