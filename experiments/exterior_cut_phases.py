"""Compare contracting cut windows and joint ranks with sparse plane evolution."""

from collections.abc import Iterator
from itertools import product
from math import prod
from random import Random
from typing import Literal

from cvlab.life import Rule, highlife_rule, local_rule, step

from quiet_seam_banks import Query

type Groups = list[tuple[int, list[Query]]]


def window(rule: Rule, stage: int, width: int, seam: list[int], rows: tuple[int, ...]) -> list[bool]:
    patch = [[bool(bit)] + [bool(row >> i & 1) for i in range(width)] + [False] * (2 * stage)
             for bit, row in zip(seam, rows)]
    for _ in range(stage):
        patch = [
            [rule(patch[y][x], sum(patch[y + dy][x + dx]
                                  for dx, dy in product((-1, 0, 1), repeat=2) if dx or dy))
             for x in range(1, len(patch[0]) - 1)]
            for y in range(1, len(patch) - 1)
        ]
    return patch[0]


def moving_trace(rule: Rule, width: int, depth: int, span: int,
                 seam: list[int], rows: tuple[int, ...], adaptive: bool = False) -> list[list[list[bool]]]:
    return [frame for _, frame in moving_layers(rule, width, depth, span, seam, rows, adaptive)]


def moving_layers(rule: Rule, width: int, depth: int, span: int, seam: list[int],
                  rows: tuple[int, ...], adaptive: bool) -> Iterator[tuple[int, list[list[bool]]]]:
    current = [[bool(bit)] + [bool(row >> i & 1) for i in range(width)] for bit, row in zip(seam, rows)]
    for phase in range(depth + 1):
        if adaptive:
            keep = width
            while keep and not any(row[keep] for row in current):
                keep -= 1
            if keep < width:
                width = keep
                current = [row[:width + 1] for row in current]
        halo = depth - phase
        yield width, current[halo:halo + span]
        if halo == 0:
            break
        padded = [row + [False, False] for row in current]
        current = [
            [rule(b[x + 1], a[x] + b[x] + c[x] + a[x + 1] + c[x + 1]
                  + a[x + 2] + b[x + 2] + c[x + 2]) for x in range(width + 1)]
            for a, b, c in zip(padded, padded[1:], padded[2:])
        ]


def seed(bits: list[int], rows: tuple[int, ...], width: int, origin: int) -> set[tuple[int, int]]:
    return {(0, origin + y) for y, bit in enumerate(bits) if bit} | {
        (x + 1, origin + y) for y, row in enumerate(rows) for x in range(width) if row >> x & 1
    }


def physical(rule: Rule, plane: set[tuple[int, int]], groups: Groups, origin: int) -> tuple[bool, ...]:
    checked = [True] * len(groups)
    end = max((stage + q.delay for stage, group in groups for q in group), default=0)
    for t in range(end + 1):
        for j, (stage, group) in enumerate(groups):
            for q in group:
                if t == stage:
                    checked[j] &= all(x <= stage or not q.covers(y - origin) for x, y in plane)
                if t == stage + q.delay:
                    checked[j] &= (((t, origin + q.center) in plane) == q.live)
        if t < end:
            plane = step(plane, rule=rule)
    return tuple(checked)


def crossing_keys(groups: Groups, cut: int) -> list[list[int]]:
    return [sorted({1} | {q.lo + 2 for q in group if not q.live and q.lo < cut <= q.hi}) for _, group in groups[:-1]]


def scan(rule: Rule, width: int, depth: int, bits: list[int], groups: Groups,
         mode: Literal["dense", "sparse", "moving", "band", "adaptive"] = "dense") -> bool:
    retained = sorted({1} | {q.lo + 2 for _, group in groups[:-1] for q in group if not q.live})
    peak = max(stage for stage, _ in groups)
    states = list(product(range(1 << width), repeat=2 * depth))
    old = {p: {(1,) * (len(groups) - 1): 1} for p in states}
    for i in range(len(bits) - 2 * depth):
        clears = [any(q.covers(i) for q in group) for _, group in groups]
        lives = [any(q.live and q.covers(i) for q in group) for _, group in groups]
        deadlines = [max((q.lo + 2 for q in group if not q.live and q.hi == i), default=0) for _, group in groups]
        if mode in ("moving", "band", "adaptive"):
            keys = list(product(*crossing_keys(groups, i + 1)))
        else:
            keys = list(product(retained if mode == "sparse" else range(1, i + 3), repeat=len(groups) - 1))
        new = {}
        for prior, previous in old.items():
            for append in range(1 << width):
                frame = prior + (append,)
                target = frame[1:]
                pulses = []
                trajectory = None
                if mode in ("band", "adaptive"):
                    start = depth - peak
                    stop = depth + peak + 1
                    trajectory = moving_trace(rule, width, peak, 1, bits[i + start:i + stop],
                                              frame[start:stop], adaptive=mode == "adaptive")
                for j, (stage, _) in enumerate(groups):
                    if trajectory is None:
                        start = depth - stage
                        stop = depth + stage + 1
                        values = window(rule, stage, width, bits[i + start:i + stop], frame[start:stop])
                    else:
                        values = trajectory[stage][0]
                    front, *ahead = values
                    if (clears[j] and any(ahead)) or (lives[j] and not front):
                        break
                    pulses.append(front)
                if len(pulses) != len(groups):
                    continue
                target_ranks = new.setdefault(target, {})
                for key in keys:
                    need = tuple(1 if not front and max(k, deadline) <= i + 2 else max(k, deadline)
                                 for front, k, deadline in zip(pulses[:-1], key, deadlines))
                    last = previous.get(need, 0)
                    if last:
                        value = last if pulses[-1] else i + 2
                        if value >= deadlines[-1] and value > target_ranks.get(key, 0):
                            target_ranks[key] = value
        old = {p: ranks for p, ranks in new.items() if ranks}
    return any((1,) * (len(groups) - 1) in ranks for ranks in old.values())


def band_verdict(rule: Rule, width: int, depth: int, span: int, bits: list[int], rows: tuple[int, ...],
                 groups: Groups, adaptive: bool = False) -> tuple[bool, ...]:
    peak = max(stage for stage, _ in groups)
    start = depth - peak
    stop = depth + peak + span
    trace = moving_trace(rule, width, peak, span, bits[start:stop], rows[start:stop], adaptive)
    answer = []
    for phase, queries in groups:
        verdict = True
        for query in queries:
            cells = trace[phase][query.lo:query.hi + 1]
            verdict &= all(not any(row[1:]) for row in cells) and all(row[0] for row in cells) == query.live
        answer.append(verdict)
    return tuple(answer)


def packed_verdict(high: bool, width: int, depth: int, span: int, bits: list[int], rows: tuple[int, ...],
                   groups: Groups) -> tuple[bool, ...]:
    stride = width + 1 + 2 * depth
    word = sum((bit | (row << 1)) << (j * stride) for j, (bit, row) in enumerate(zip(bits, rows)))
    mask = (1 << (stride * (span + 2 * depth))) - 1
    offsets = [dx + stride * dy for dx, dy in product((-1, 0, 1), repeat=2) if dx or dy]
    trace = [word]
    for _ in range(depth):
        low = mid = upper = 0
        for delta in offsets:
            neighbor = word >> delta if delta > 0 else word << -delta
            carry = low & neighbor
            low ^= neighbor
            upper ^= carry & mid
            mid ^= carry
        ordinary = (low | word) & mid & ~upper
        birth6 = ~word & ~low & mid & upper if high else 0
        word = (ordinary | birth6) & mask
        trace.append(word)

    result = []
    for phase, queries in groups:
        cells = [(trace[phase] >> ((i + depth) * stride + phase)) & ((1 << (width + 1)) - 1)
                 for i in range(span)]
        result.append(all(all(v < 2 for v in cells[q.lo:q.hi + 1]) and
                          all(v & 1 for v in cells[q.lo:q.hi + 1]) == q.live for q in queries))
    return tuple(result)


def verify_crossing_probes(rule: Rule) -> None:
    for cut in (0, 1, 2, 4, 8, 16, 24):
        thresholds = list(product(range(cut), (False, True)))
        probes = [(1, [Query(cut, cut - lo, live)]) for lo, live in thresholds]
        seen = set()
        for tag in range(cut + 1):
            plane = {(0, y) for y in range(-1, 2 * cut + 2)}
            if tag:
                plane.add((1, tag - 2))
            actual = physical(rule, plane, probes, 0)
            expected = tuple(tag <= lo if live else lo < tag for lo, live in thresholds)
            assert actual == expected
            seen.add(actual)
        assert len(seen) == cut + 1


def verify_panel_probes(rule: Rule) -> None:
    for cut, panels in ((2, 3), (5, 2)):
        offsets = [j * (2 * cut + 4) for j in range(panels)]
        indices = list(product(range(panels), range(cut), (False, True)))
        groups = [(1, [Query(offsets[j] + cut, cut - lo, live)]) for j, lo, live in indices]
        seam = {(0, y + offset) for offset in offsets for y in range(-1, 2 * cut + 2)}
        seen = set()
        for tags in product(range(cut + 1), repeat=panels):
            plane = seam | {(1, offset + tag - 2) for offset, tag in zip(offsets, tags) if tag}
            actual = physical(rule, plane, groups, 0)
            assert actual == tuple(tags[j] <= lo if live else lo < tags[j] for j, lo, live in indices)
            seen.add(actual)
        assert len(seen) == (cut + 1) ** panels


def verify_shared_ranks(rule: Rule) -> int:
    histories = 0
    for n, halo in ((0, 3), (1, 0), (2, 1), (3, 5), (6, 3), (8, 7)):
        cut = n + halo
        indices = list(product(range(halo + 1), range(n), (False, True)))
        groups = [(1 + elapsed, [Query(cut, cut - elapsed - left, live)]) for elapsed, left, live in indices]
        seam = {(0, y) for y in range(-1, 2 * cut + 2)}
        seen = set()
        for tag in range(n + 1):
            plane = seam | ({(1, tag - 2)} if tag else set())
            actual = physical(rule, plane, groups, 0)
            assert actual == tuple(tag <= left if live else left < tag for _, left, live in indices)
            seen.add(actual)
            histories += 1
        assert len(seen) == n + 1
    return histories


def verify_shared_prefix(rule: Rule) -> None:
    partial_line = {(0, y) for y in range(-6, 16)}
    common_suffix = {(1, 9), (2, 9), (1, 11)}
    for earlier_death in (False, True):
        plane = partial_line | common_suffix | ({(1, 4)} if earlier_death else set())
        early = step(plane, rule=rule)
        late = step(early, rule=rule)
        assert (2, 10) in early
        rank = max((i + 2 for i in range(6) if (1, i) not in early), default=1)
        assert (rank >= 3) == earlier_death
        prefix_dead = rank >= 3 or (1, 6) not in early
        suffix_dead = any((2, i) not in late for i in range(6, 11))
        suffix_clear = not any(x > 2 and 6 <= y <= 10 for x, y in late)
        for wants_live in (False, True):
            groups = [
                (1, [Query(4, 3, not earlier_death)]),
                (2, [Query(6, 4, wants_live)]),
                (1, [Query(6, 5, wants_live)]),
            ]
            early_verified, late_read, full_promotion = physical(rule, plane, groups, 0)
            assert early_verified and not full_promotion
            assert late_read == (suffix_clear and wants_live == (not (prefix_dead or suffix_dead)))

    collision_line = {(0, -1)} | {(0, y) for y in range(2, 6)}
    first = collision_line | {(1, 0), (1, 1)}
    second = first | {(1, -1)}
    before, after = (step(plane, rule=rule) for plane in (first, second))
    assert second ^ first == {(1, -1)}
    assert {(x, y) for x, y in first if y >= 0} == {(x, y) for x, y in second if y >= 0}
    assert all(((1, i) in before) == ((1, i) in after) for i in range(2))
    groups = [(1, [Query(0, 0, True)]), (2, [Query(2, 1, False)])]
    assert physical(rule, first, groups, 0) == (True, False)
    assert physical(rule, second, groups, 0) == (False, True)
    assert physical(rule, first, [(2, [Query(2, 1, True)])], 0) == (True,)


def verify_band_cost(rule: Rule) -> None:
    calls = 0

    def counted(center: bool, neighbors: int) -> bool:
        nonlocal calls
        calls += 1
        return rule(center, neighbors)

    width, depth = 2, 6
    bits = [i % 3 == 0 for i in range(13)]
    rows = tuple(i % 4 for i in range(13))
    trace = moving_trace(counted, width, depth, 1, bits, rows)
    assert calls == 108
    calls = 0
    for phase in range(depth + 1):
        start = depth - phase
        stop = depth + phase + 1
        assert trace[phase][0] == window(counted, phase, width, bits[start:stop], rows[start:stop])
    assert calls == 763

    spot = moving_trace(rule, 2, 1, 1, [1, 1, 1], (1, 2, 1))[1][0]
    assert spot[0] == (rule is highlife_rule)
    assert spot[1:] == [True, False]

    width, depth = 6, 5
    bits = [1] * (1 + 2 * depth)
    rows = (0,) * (2 * depth) + (1 << (width - 1),)
    calls = 0
    fixed = moving_trace(counted, width, depth, 1, bits, rows)
    assert calls == 175
    calls = 0
    compact = list(moving_layers(counted, width, depth, 1, bits, rows, adaptive=True))
    assert calls == 79
    assert [columns for columns, _ in compact] == [6, 0, 0, 0, 0, 0]
    assert [frame[0] + [False] * (width - columns) for columns, frame in compact] == [frame[0] for frame in fixed]


def verify_far_halo(rule: Rule) -> None:
    for depth in (1, 2, 3, 5, 8, 13, 20):
        seam = {(0, y) for y in range(-depth, depth + 1)}
        branches = [seam, seam | {(1, depth)}]
        for _ in range(depth):
            branches = [step(plane, rule=rule) for plane in branches]
        assert [(depth, 0) in plane for plane in branches] == [True, False]


def verify_wedge(rule: Rule) -> None:
    rng = Random(541)
    for width in range(13):
        plane = {(x, 0) for x in range(width + 1)}
        for time in range(width // 2 + 2):
            tip = {x - time for x, y in plane if x >= time and y == time}
            assert tip == set(range(max(0, width - 2 * time + 1)))
            plane = step(plane, rule=rule)

    for run in range(36):
        width = run % 7
        height = rng.randrange(9)
        origin = rng.randrange(-6, 7)
        cutoff = (width + 1) * ((height + 1) // 2) + (width // 2) * ((width + 1) // 2)
        plane = {(x, origin + y) for x, y in product(range(width + 1), range(height)) if rng.randrange(2)}
        plane |= {(-rng.randrange(1, 6), origin + rng.randrange(-3, height + 4)) for _ in range(8)}
        for time in range(cutoff + 3):
            band = {(x - time, y) for x, y in plane if x >= time}
            assert all(x + 2 * (origin - y) <= width and x + 2 * (y - origin - height + 1) <= width
                       for x, y in band)
            if time >= cutoff:
                assert not band
            plane = step(plane, rule=rule)


def verify_shifted_band(rule: Rule) -> None:
    rng = Random(1841)
    for trial in range(40):
        width = trial % 6
        time = trial % 11
        shift = rng.randrange(time + 1)
        height = rng.randrange(1, 7)
        column = rng.randrange(-10, 11)
        origin = rng.randrange(-10, 11)
        left = column + shift - time
        input_width = width + time - shift
        plane = {(x, y) for x, y in product(range(left - 3, column + width + 1),
                                            range(origin - time - 2, origin + height + time + 2))
                 if rng.randrange(3) == 0}
        y_values = range(origin - time, origin + height + time)
        seam = [int((left, y) in plane) for y in y_values]
        rows = tuple(sum(1 << (dx - 1) for dx in range(1, input_width + 1) if (left + dx, y) in plane)
                     for y in y_values)
        compact = moving_trace(rule, input_width, time, height, seam, rows, adaptive=True)[-1]
        for _ in range(time):
            plane = step(plane, rule=rule)
        actual = {(x, y) for x, y in plane if x >= column + shift and origin <= y < origin + height}
        expected = {(column + shift + x, origin + y) for y, row in enumerate(compact)
                    for x, alive in enumerate(row) if alive}
        assert actual == expected

    for time in (0, 1, 2, 4, 6, 9):
        world_shift = time // 3
        left = world_shift - time
        seam = {(left, y) for y in range(-time, time + 1)}
        full = seam
        for _ in range(time):
            full = step(full, rule=rule)
        assert (world_shift, 0) in full
        for point in seam:
            with_hole = seam - {point}
            for _ in range(time):
                with_hole = step(with_hole, rule=rule)
            assert (world_shift, 0) not in with_hole


def verify(rule: Rule) -> None:
    rng = Random(463)
    west_rng = Random(467)
    for _ in range(64):
        width = rng.randrange(5)
        stage = rng.randrange(13)
        origin = rng.randrange(-12, 13)
        length = 2 * stage + 5
        seam = [rng.randrange(2) for _ in range(length)]
        rows = tuple(rng.randrange(1 << width) for _ in range(length))
        center = origin + stage + 2
        column = west_rng.randrange(-10, 11)
        plane = {(column + x, y) for x, y in seed(seam, rows, width, origin)}
        plane |= {(column - west_rng.randrange(1, 5), origin + west_rng.randrange(length))
                  for _ in range(2 * length)}
        for _ in range(stage):
            plane = step(plane, rule=rule)
        values = window(rule, stage, width, seam[2:-2], rows[2:-2])
        band = moving_trace(rule, width, stage, 1, seam[2:-2], rows[2:-2])
        assert band[stage][0] == values
        compact = moving_layers(rule, width, stage, 1, seam[2:-2], rows[2:-2], adaptive=True)
        assert [frame[0] + [False] * (width - columns) for columns, frame in compact] == [frame[0] for frame in band]
        other_rule = highlife_rule if rule is local_rule else local_rule
        other_band = moving_trace(other_rule, width, stage, 1, seam[2:-2], rows[2:-2])
        assert all(a[0][-2:] == b[0][-2:] for a, b in zip(band, other_band))
        assert values == [((column + x, center) in plane) for x in range(stage, stage + width + 1)]
        assert all(x <= column + stage + width for x, _ in plane)
        assert values[1:] == window(rule, stage, width, [0] * (2 * stage + 1), rows[2:-2])[1:]

    for _ in range(30):
        width = rng.randrange(2)
        depth = rng.randrange(1, 4) if width else rng.randrange(1, 6)
        n = rng.randrange(1, 4)
        origin = rng.randrange(-8, 9)
        stages = rng.sample(range(depth + 1), rng.randrange(1, depth + 2))
        groups: Groups = [(stage, []) for stage in stages]
        for _, queries in groups:
            for _ in range(rng.randrange(1, 4)):
                center = rng.randrange(n)
                queries.append(Query(center, rng.randrange(min(center, n - 1 - center) + 1), bool(rng.randrange(2))))
        bits = [rng.randrange(2) for _ in range(n + 2 * depth)]
        oracle = any(all(physical(rule, seed(bits, rows, width, origin - depth), groups, origin))
                     for rows in product(range(1 << width), repeat=len(bits)))
        assert all(scan(rule, width, depth, bits, groups, mode) == oracle
                   for mode in ("dense", "sparse", "moving", "band", "adaptive"))

    for trial in range(80):
        width = rng.randrange(4)
        depth = trial % 9
        span = rng.randrange(1, 19)
        origin = rng.randrange(-24, 25)
        bits = [rng.randrange(2) for _ in range(span + 2 * depth)]
        rows = tuple(rng.randrange(1 << width) for _ in bits)
        groups = []
        for _ in range(1 + rng.randrange(8)):
            center = rng.randrange(span)
            delay = rng.randrange(1 + min(center, span - 1 - center))
            groups.append((rng.randrange(depth + 1), [Query(center, delay, bool(rng.randrange(2)))]))
        expected = physical(rule, seed(bits, rows, width, origin - depth), groups, origin)
        assert packed_verdict(rule is highlife_rule, width, depth, span, bits, rows, groups) == expected
        assert band_verdict(rule, width, depth, span, bits, rows, groups) == expected
        assert band_verdict(rule, width, depth, span, bits, rows, groups, adaptive=True) == expected

    # Long banks with many possible rank stamps use just three relevant
    # thresholds. Two different dead requests share the same left end.
    span = 18
    groups = [(0, [Query(2, 0, False), Query(3, 1, False), Query(12, 0, False)]),
              (1, [Query(4, 2, False)]), (2, [Query(14, 3, False)])]
    bits = [0] * (span + 4)
    assert all(scan(rule, 1, 2, bits, groups, mode) for mode in ("dense", "sparse", "moving", "band", "adaptive"))
    assert sum(prod(len(keys) for keys in crossing_keys(groups, cut)) for cut in range(1, span + 1)) == 26

    pinned_cases = [
        (3, 3, 0, 138, (1, 2, 3, 3, 2, 1),
         [(1, [Query(0, 0, True)]), (2, [Query(0, 0, False)]), (3, [Query(1, 0, False)])]),
        (4, 4, 0, 3860, (2, 2, 3, 2, 2, 0, 3, 3),
         [(1, [Query(0, 0, True)]), (2, [Query(0, 0, True)]), (3, [Query(0, 0, False)]), (4, [Query(1, 0, False)])]),
        (5, 6, 0, 61767, (2, 3, 3, 2, 1, 3, 3, 0, 1, 1),
         [(1, [Query(0, 0, True)]), (2, [Query(0, 0, True)]), (3, [Query(0, 0, True)]),
          (4, [Query(0, 0, False)]), (5, [Query(1, 0, False)])]),
        (6, 8, 3, 1041039, (3, 3, 2, 2, 3, 3, 0, 3, 1, 0, 2, 2),
         [(1, [Query(0, 0, False)]), (2, [Query(0, 0, True)]), (3, [Query(0, 0, False)]),
          (4, [Query(1, 0, False)]), (5, [Query(5, 0, True)]), (6, [Query(5, 0, False)])]),
    ]
    for depth, span, ignored, word, pins, requests in pinned_cases:
        assert all(ignored - depth <= q.lo - stage for stage, queries in requests for q in queries)
        bits = [word >> j & 1 for j in range(span + 2 * depth)]
        patterns = {physical(rule, seed(bits, (0,) * ignored + before + pins, 2, -depth), requests, 0)
                    for before in product(range(4), repeat=span - ignored)}
        assert {tuple(i != drop for i in range(depth)) for drop in range(depth)} <= patterns
        assert (True,) * depth not in patterns

    verify_crossing_probes(rule)
    verify_panel_probes(rule)
    shared_histories = verify_shared_ranks(rule)
    verify_shared_prefix(rule)
    verify_band_cost(rule)
    verify_far_halo(rule)
    verify_wedge(rule)
    verify_shifted_band(rule)
    print(f"{rule.__name__}: 64 moving windows, 80 packed and moving replays, 31 searches in five modes, "
          f"5440 pinned prefixes, crossing-probe separation through cut 24, 63 panel histories, "
          f"{shared_histories} shared-seam histories, 7 halo witnesses, 49 wedge cases, 40 shifted windows, "
          "50 single-cell west-edge witnesses, "
          "and 79 versus 175 local evaluations when the outer cells clear")


if __name__ == "__main__":
    for rule in (local_rule, highlife_rule):
        verify(rule)
