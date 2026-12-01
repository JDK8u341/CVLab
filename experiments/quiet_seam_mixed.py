"""Check joint cutoff ranks against complete histories and sparse planar replay."""

from itertools import product
from random import Random

from cvlab.life import Rule, highlife_rule, local_rule, step

from quiet_seam_banks import Query
from quiet_seam_second import exterior

type Boundary = tuple[int, int, int, int]
type Edge = tuple[Boundary, tuple[int, int], tuple[bool, bool]]
type Requests = tuple[list[Query], list[Query]]
type Key = tuple[Boundary, int]


def build_edges(rule: Rule) -> dict[Boundary, list[Edge]]:
    edges = {rows: [] for rows in product(range(4), repeat=4)}
    words = [{(0, j - 2) for j in range(5) if word >> j & 1} for word in range(32)]
    for rows in product(range(4), repeat=5):
        outside = exterior(list(rows), -2)
        masks = [0, 0]
        clear = None
        for word, seam in enumerate(words):
            first = step(outside | seam, rule=rule)
            second = step(first, rule=rule)
            cleared = (not any((x, 0) in first for x in (2, 3)), not any((x, 0) in second for x in (3, 4)))
            if clear is None:
                clear = cleared
            assert clear == cleared
            for phase, plane in enumerate((first, second)):
                if (phase + 1, 0) in plane:
                    masks[phase] |= 1 << word
        edges[rows[:4]].append((rows[1:], tuple(masks), clear))
    return edges


def cutoff_scan(edges: dict[Boundary, list[Edge]], codes: list[int], queries: Requests) -> list[int] | None:
    ranks = {(boundary, 1): 1 for boundary in edges}
    predecessors = []
    for i, code in enumerate(codes):
        cover = [[query for query in group if query.covers(i)] for group in queries]
        must_live = [any(query.live for query in group) for group in cover]
        deadline = [max((query.lo + 2 for query in group if not query.live and query.hi == i), default=0)
                    for group in cover]
        newer: dict[Key, int] = {}
        parents: dict[Key, Key] = {}
        for boundary, moves in edges.items():
            for target, masks, cleared in moves:
                first, late = (bool(bits >> code & 1) for bits in masks)
                if any((cover[j] and not cleared[j]) or (must_live[j] and not on)
                       for j, on in enumerate((first, late))):
                    continue
                for threshold in range(1, i + 3):
                    need = max(threshold, deadline[0])
                    if not first and need <= i + 2:
                        need = 1
                    late_rank = ranks.get((boundary, need), 0)
                    if not late_rank:
                        continue
                    updated = late_rank if late else i + 2
                    key = (target, threshold)
                    if updated >= deadline[1] and updated > newer.get(key, 0):
                        newer[key] = updated
                        parents[key] = (boundary, need)
        ranks = newer
        predecessors.append(parents)
    key = next((key for key in ranks if key[1] == 1), None)
    if key is None:
        return None
    tail = []
    for parents in reversed(predecessors):
        tail.append(key[0][-1])
        key = parents[key]
    return list(key[0]) + list(reversed(tail))


def histories(edges: dict[Boundary, list[Edge]], codes: list[int], queries: Requests) -> set[tuple[Boundary, int, int]]:
    paths = {(boundary, 0, 0) for boundary in edges}
    for i, code in enumerate(codes):
        cover = [any(q.covers(i) for q in group) for group in queries]
        paths = {
            (target, past | ((early >> code & 1) << i), recent | ((late >> code & 1) << i))
            for boundary, past, recent in paths
            for target, (early, late), clears in edges[boundary]
            if all(clear or not needs for clear, needs in zip(clears, cover))
        }
    return {path for path in paths if all(query.accepts(mask) for mask, group in zip(path[1:], queries) for query in group)}


def check_planar(rule: Rule, seam: list[int], rows: list[int], queries: Requests, origin: int) -> None:
    plane = exterior(rows, origin - 2) | {(0, origin + i - 2) for i, bit in enumerate(seam) if bit}
    last = max((time + q.delay for time, group in enumerate(queries, 1) for q in group), default=0)
    for t in range(1, last + 1):
        plane = step(plane, rule=rule)
        if t <= 2:
            assert all(x <= t or not any(q.covers(y - origin) for q in queries[t - 1]) for x, y in plane)
        for time, group in enumerate(queries, 1):
            for q in group:
                if time + q.delay == t:
                    assert ((t, origin + q.center) in plane) == q.live


def verify(rule: Rule) -> None:
    edges = build_edges(rule)
    def rank_pairs(codes: list[int], queries: Requests, boundary: Boundary) -> set[tuple[int, int]]:
        mask = (1 << len(codes)) - 1
        return {(((~early) & mask).bit_length() + 1, ((~late) & mask).bit_length() + 1)
                for state, early, late in histories(edges, codes, queries) if state == boundary}

    pairs = rank_pairs([0, 0], ([], []), (3, 2, 0, 0))
    assert pairs == {(1, 1), (1, 2), (1, 3), (2, 1), (2, 2)}
    pinned = (0, 2, 3, 2)
    early_dead = [Query(0, 0, False)]
    late_dead = [Query(1, 0, False)]
    for queries, outside in [((early_dead, []), [0, 0]), (([], late_dead), [0, 3])]:
        assert any(path[0] == pinned for path in histories(edges, [0, 0], queries))
        check_planar(rule, [0] * 6, outside + list(pinned), queries, 0)
    assert all(path[0] != pinned for path in histories(edges, [0, 0], (early_dead, late_dead)))

    split_live = ([Query(0, 0, True)], [Query(3, 0, True)])
    assert rank_pairs([18, 9, 4, 18], split_live, (0, 1, 3, 3)) == {(1, 4), (3, 3), (4, 2), (4, 1)}

    for radius in range(3):
        n = 2 * radius + 3
        earlier = [Query(i, 0, False) for i in range(n)]
        for live in (False, True):
            late = Query(radius + 1, radius, live)
            queries = (earlier, [late])
            witness = cutoff_scan(edges, [0] * n, queries)
            assert bool(witness) == (not live)
            assert bool(witness) == bool(cutoff_scan(edges, [0] * n, (earlier + [Query(late.center, radius + 1, live)], [])))
            if witness is not None:
                check_planar(rule, [0] * (n + 4), witness, queries, -9)

    rng = Random(258)
    total, accepted, covered_count = 0, 0, 0
    for n in range(1, 8):
        for trial in range(24):
            seam = [rng.randrange(2) for _ in range(n + 4)]
            codes = [sum(seam[i + j] << j for j in range(5)) for i in range(n)]
            queries: Requests = ([], [])
            for group in queries:
                for _ in range(rng.randrange(1, 5)):
                    center = rng.randrange(n)
                    delay = rng.randrange(1 + min(center, n - center - 1))
                    group.append(Query(center, delay, bool(rng.randrange(2))))
            if n >= 3 and trial % 2 == 0:
                center = rng.randrange(1, n - 1)
                delay = rng.randrange(min(center, n - center - 1))
                queries[0].append(Query(center, delay + 1, bool(rng.randrange(2))))
                queries[1].append(Query(center, delay, bool(rng.randrange(2))))
            witness = cutoff_scan(edges, codes, queries)
            assert bool(witness) == bool(histories(edges, codes, queries))
            if witness is not None:
                check_planar(rule, seam, witness, queries, rng.randrange(-8, 9))
                accepted += 1
            earlier = [Query(q.center, q.delay + 1, q.live) for q in queries[1]]
            if all(any(p.covers(i) for p in queries[0]) for q in earlier for i in range(q.lo, q.hi + 1)):
                covered_count += 1
                assert bool(witness) == bool(cutoff_scan(edges, codes, (queries[0] + earlier, [])))
            total += 1
    print(f"{rule.__name__}: {total} sampled mixed banks, {accepted} sampled planar replays, "
          f"{covered_count + 6} covered reductions; pinned conflict and the two exact rank-pair sets")


if __name__ == "__main__":
    for rule in (local_rule, highlife_rule):
        verify(rule)
