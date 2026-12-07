"""Compare cyclic-column updates against planar replay and local truth tables."""

from random import Random

from cvlab.life import MOORE_OFFSETS, Rule, highlife_rule, local_rule, step

Site = tuple[int, int]


def cyclic_step(period: int, grid: set[Site], rule: Rule) -> set[Site]:
    candidates = {
        ((x - dx) % period, y - dy)
        for x, y in grid
        for dx, dy in ((0, 0), *MOORE_OFFSETS)
    }
    return {
        (x, y) for x, y in candidates
        if rule((x, y) in grid, sum(
            ((x + dx) % period, y + dy) in grid for dx, dy in MOORE_OFFSETS
        ))
    }


def compare_plane(period: int, rule: Rule, horizon: int) -> None:
    random = Random(2026 + period)
    cyclic = {
        (x, y) for x in range(period) for y in range(-12, 13) if random.getrandbits(1)
    }
    edge = horizon + period
    plane = {
        (x, y) for x in range(-edge, edge + 1) for j, y in cyclic if x % period == j
    }
    for time in range(horizon + 1):
        margin = edge - time
        assert {(x, y) for x, y in plane if -margin <= x <= margin} == {
            (x, y) for x in range(-margin, margin + 1) for j, y in cyclic if x % period == j
        }
        if time < horizon:
            plane = step(plane, rule=rule)
            cyclic = cyclic_step(period, cyclic, rule)


def compare_arrival(period: int, rule: Rule, horizon: int) -> int:
    random = Random(4080 + period)
    reads = 0
    for row in (set(range(period)), {0}, {x for x in range(period) if random.getrandbits(1)}):
        origin = -3
        margin = horizon + period
        # Add arbitrary rows on the populated side of the line.
        initial = {
            (x, y) for x in range(period) for y in range(origin + 1, origin + 5)
            if random.getrandbits(1)
        }
        initial.update((x, origin) for x in row)
        plane = {(x, y) for x in range(-margin, margin + 1) for i, y in initial if x % period == i}
        for t in range(horizon + 1):
            for x in range(-period, period + 1):
                expected = all((x+d) % period in row for d in range(-t, t+1))
                assert ((x, origin-t) in plane) == expected
                assert (x, origin-t-1) not in plane
                reads += 2
            if t < horizon:
                plane = step(plane, rule=rule)
    return reads


def local_degree(period: int, rule: Rule) -> int:
    neighbors = [(dx % period, dy) for dx, dy in MOORE_OFFSETS]
    coordinates = sorted({(0, 0), *neighbors})
    bits = {site: 1 << i for i, site in enumerate(coordinates)}
    coefficients = [
        rule(bool(mask & bits[0, 0]), sum(bool(mask & bits[site]) for site in neighbors))
        for mask in range(1 << len(bits))
    ]
    for bit in bits.values():
        for mask in range(len(coefficients)):
            if mask & bit:
                coefficients[mask] ^= coefficients[mask ^ bit]
    return max(mask.bit_count() for mask, nonzero in enumerate(coefficients) if nonzero)


def assignment_masks(slots: int) -> list[int]:
    """Pack the truth table of each input slot into bits of an integer."""
    byte_count = 1 << (slots - 3)
    masks = [int.from_bytes(bytes([pattern]) * byte_count, "little") for pattern in (0xAA, 0xCC, 0xF0)]
    for slot in range(3, slots):
        half = 1 << (slot - 3)
        block = bytes(half) + b"\xff" * half
        masks.append(int.from_bytes(block * (byte_count // len(block)), "little"))
    return masks


def iterated_degree(period: int, time: int, high: bool) -> int:
    """Measure a bounded local cone using packed truth tables."""
    slots = period * (2 * time + 1)
    variables = assignment_masks(slots)
    ones = (1 << (1 << slots)) - 1
    rows = [variables[start:start + period] for start in range(0, slots, period)]
    for _ in range(time):
        next_rows = []
        for y in range(1, len(rows) - 1):
            row = []
            for x in range(period):
                low, two, four, eight = 0, 0, 0, 0
                for dx, dy in MOORE_OFFSETS:
                    carry = rows[y + dy][(x + dx) % period]
                    carry, low = carry & low, carry ^ low
                    carry, two = carry & two, carry ^ two
                    carry, four = carry & four, carry ^ four
                    eight ^= carry
                center = rows[y][x]
                alive = (low | center) & two & (ones ^ four) & (ones ^ eight)
                if high:
                    alive |= (ones ^ low) & two & four & (ones ^ eight) & (ones ^ center)
                row.append(alive)
            next_rows.append(row)
        rows = next_rows

    coefficients = rows[0][0]
    for slot, mask in enumerate(variables):
        coefficients ^= (coefficients << (1 << slot)) & mask
    return max(
        (8 * byte_id + bit).bit_count()
        for byte_id, byte in enumerate(coefficients.to_bytes(1 << (slots - 3), "little"))
        for bit in range(8)
        if byte >> bit & 1
    )


if __name__ == "__main__":
    periods = (1, 2, 3, 5, 8)
    for rule, expected in ((local_rule, (3, 5, 8, 8, 8)), (highlife_rule, (2, 4, 6, 6, 6))):
        degrees = []
        arrival_reads = 0
        for period in periods:
            compare_plane(period, rule, 12)
            arrival_reads += compare_arrival(period, rule, 8)
            degrees.append(local_degree(period, rule))
        assert tuple(degrees) == expected
        print(f"{rule.__name__}: {list(zip(periods, degrees))}, 12 matching generations, "
              f"{arrival_reads} matching half-plane boundary and exterior reads")
    for period, life, highlife in (
        (2, [5, 10, 13, 17, 22], [4, 9, 13, 17, 21]),
        (3, [8, 15, 20], [6, 15, 20]),
        (4, [8, 19], [6, 19]),
        (5, [8, 24], [6, 24]),
    ):
        measured = [
            [iterated_degree(period, time, high) for time in range(1, len(life) + 1)]
            for high in (False, True)
        ]
        assert measured == [life, highlife]
        print(f"period {period}, degree by generation: Life {life}, HighLife {highlife}")
