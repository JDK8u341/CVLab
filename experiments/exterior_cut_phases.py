"""Compare contracting cut windows and joint ranks with sparse plane evolution."""

from itertools import product
from random import Random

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


def scan(rule: Rule, width: int, depth: int, bits: list[int], groups: Groups) -> bool:
    states = list(product(range(1 << width), repeat=2 * depth))
    old = {p: {(1,) * (len(groups) - 1): 1} for p in states}
    for i in range(len(bits) - 2 * depth):
        clears = [any(q.covers(i) for q in group) for _, group in groups]
        lives = [any(q.live and q.covers(i) for q in group) for _, group in groups]
        deadlines = [max((q.lo + 2 for q in group if not q.live and q.hi == i), default=0) for _, group in groups]
        keys = list(product(range(1, i + 3), repeat=len(groups) - 1))
        new = {}
        for prior, previous in old.items():
            for append in range(1 << width):
                frame = prior + (append,)
                target = frame[1:]
                pulses = []
                for j, (stage, _) in enumerate(groups):
                    start = depth - stage
                    stop = depth + stage + 1
                    front, *ahead = window(rule, stage, width, bits[i + start:i + stop], frame[start:stop])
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
    return bool(old)


def verify(rule: Rule) -> None:
    rng = Random(463)
    for _ in range(64):
        width = rng.randrange(5)
        stage = rng.randrange(13)
        origin = rng.randrange(-12, 13)
        length = 2 * stage + 5
        seam = [rng.randrange(2) for _ in range(length)]
        rows = tuple(rng.randrange(1 << width) for _ in range(length))
        center = origin + stage + 2
        plane = seed(seam, rows, width, origin)
        for _ in range(stage):
            plane = step(plane, rule=rule)
        values = window(rule, stage, width, seam[2:-2], rows[2:-2])
        assert values == [((x, center) in plane) for x in range(stage, stage + width + 1)]
        assert all(x <= stage + width for x, _ in plane)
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
        assert scan(rule, width, depth, bits, groups) == oracle

    pinned_cases = [
        (3, 3, 138, (1, 2, 3, 3, 2, 1),
         [(1, [Query(0, 0, True)]), (2, [Query(0, 0, False)]), (3, [Query(1, 0, False)])]),
        (4, 4, 3860, (2, 2, 3, 2, 2, 0, 3, 3),
         [(1, [Query(0, 0, True)]), (2, [Query(0, 0, True)]), (3, [Query(0, 0, False)]), (4, [Query(1, 0, False)])]),
        (5, 6, 61767, (2, 3, 3, 2, 1, 3, 3, 0, 1, 1),
         [(1, [Query(0, 0, True)]), (2, [Query(0, 0, True)]), (3, [Query(0, 0, True)]),
          (4, [Query(0, 0, False)]), (5, [Query(1, 0, False)])]),
    ]
    for depth, span, word, pins, requests in pinned_cases:
        bits = [word >> j & 1 for j in range(span + 2 * depth)]
        patterns = {physical(rule, seed(bits, before + pins, 2, -depth), requests, 0)
                    for before in product(range(4), repeat=span)}
        assert {tuple(i != drop for i in range(depth)) for drop in range(depth)} <= patterns
        assert (True,) * depth not in patterns

    print(f"{rule.__name__}: 64 contracting windows, 30 multistage banks, and all 4416 pinned prefixes")


if __name__ == "__main__":
    for rule in (local_rule, highlife_rule):
        verify(rule)
