"""Check two-step clearance using an independent sparse planar update."""

import argparse
from collections import deque
from itertools import product
from random import Random

from cvlab.life import Rule, highlife_rule, local_rule, step

from quiet_seam_banks import Query
from quiet_seam_probes import indices

type Edges = list[list[tuple[int, int, bool]]]

PERIOD = [3, 1, 1, 0, 3, 3, 1, 1, 1, 3, 3, 0, 1, 1]


def exterior(rows: list[int], origin: int) -> set[tuple[int, int]]:
    return {(x + 1, y + origin) for y, row in enumerate(rows) for x in range(2) if row >> x & 1}


def build_edges(rule: Rule, width: int) -> Edges:
    base = 1 << width
    edges: Edges = [[] for _ in range(base**4)]
    seam = [{(0, j - 2) for j in range(5) if word >> j & 1} for word in range(32)]

    def encode(rows: tuple[int, ...]) -> int:
        return sum(value * base**i for i, value in enumerate(rows))

    for rows in product(range(base), repeat=5):
        start, target = encode(rows[:4]), encode(rows[1:])
        outside = exterior(list(rows), -2)
        mask = 0
        clear = None
        for word, seam_cells in enumerate(seam):
            second = step(step(outside | seam_cells, rule=rule), rule=rule)
            empty_ahead = not any((x, 0) in second for x in (3, 4))
            if clear is None:
                clear = empty_ahead
            assert clear == empty_ahead
            if (2, 0) in second:
                mask |= 1 << word
        edges[start].append((target, mask, bool(clear)))
    return edges


def next_states(states: int, transfer: list[int]) -> int:
    following = 0
    for state in indices(states):
        following |= transfer[state]
    return following


def live_transfers(edges: Edges) -> list[list[int]]:
    return [[sum(1 << target for target, mask, clear in row if clear and mask >> count & 1)
             for row in edges] for count in range(32)]


def shortest_rejection(step_masks: list[list[int]]) -> tuple[int, int]:
    initial = (1 << len(step_masks[0])) - 1
    seen = {(tag, initial) for tag in range(16)}
    pending = deque((tag, initial, tag, 0) for tag in range(16))
    while pending:
        tag, states, word, length = pending.popleft()
        if not states:
            return length, word
        for bit in (0, 1):
            label = tag + 16 * bit
            after = next_states(states, step_masks[label])
            key = (label >> 1, after)
            if key not in seen:
                seen.add(key)
                pending.append((*key, word | (bit << (length + 4)), length + 1))
    raise AssertionError("all words accepted")


def trace(step_masks: list[list[int]], word: int, length: int) -> list[int]:
    states = (1 << len(step_masks[0])) - 1
    path = []
    for i in range(length):
        states = next_states(states, step_masks[word >> i & 31])
        path.append(states)
    return path


def solve(edges: Edges, codes: list[int], queries: list[Query]) -> list[int] | None:
    ranks = dict.fromkeys(range(256), 1)
    witnesses = []
    for i, code in enumerate(codes):
        covered = [q for q in queries if q.covers(i)]
        must_live = any(q.live for q in covered)
        deadline = max((q.lo + 2 for q in covered if not q.live and q.hi == i), default=0)
        next_ranks, parent = {}, {}
        for source, rank in ranks.items():
            for target, outputs, clear in edges[source]:
                live = bool(outputs >> code & 1)
                if (covered and not clear) or (must_live and not live):
                    continue
                candidate = rank if live else i + 2
                if candidate >= deadline and candidate > next_ranks.get(target, 0):
                    next_ranks[target] = candidate
                    parent[target] = source
        ranks = next_ranks
        witnesses.append(parent)
    if not ranks:
        return None
    state = min(ranks)
    tail = []
    for parent in reversed(witnesses):
        tail.append(state // 64)
        state = parent[state]
    return [(state >> (2 * k)) & 3 for k in range(4)] + list(reversed(tail))


def history_oracle(edges: Edges, codes: list[int], queries: list[Query]) -> bool:
    states = {(start, 0) for start in range(256)}
    for i, code in enumerate(codes):
        covered = any(q.covers(i) for q in queries)
        states = {(target, past | ((mask >> code & 1) << i)) for start, past in states
                  for target, mask, clear in edges[start] if clear or not covered}
    return any(all(q.accepts(history) for q in queries) for _, history in states)


def check_physical(rule: Rule, seam: list[int], rows: list[int], queries: list[Query], origin: int) -> None:
    cells = exterior(rows, origin - 2) | {(0, origin + i - 2) for i, bit in enumerate(seam) if bit}
    first = step(cells, rule=rule)
    cells = step(first, rule=rule)
    assert all(x < 3 or not any(q.covers(y - origin) for q in queries) for x, y in cells)
    delay_max = max((q.delay for q in queries), default=0)
    for delay in range(delay_max + 1):
        for q in queries:
            if q.delay == delay:
                assert ((2 + delay, origin + q.center) in cells) == q.live
        if delay < delay_max:
            cells = step(cells, rule=rule)


def check_banks(rule: Rule, edges: Edges) -> None:
    rng = Random(258)
    total = 0
    for n in range(1, 7):
        for _ in range(18):
            seam = [rng.randrange(2) for _ in range(n + 4)]
            codes = [sum(seam[i + j] << j for j in range(5)) for i in range(n)]
            queries = []
            for _ in range(rng.randrange(5)):
                at = rng.randrange(n)
                queries.append(Query(at, rng.randrange(1 + min(at, n - at - 1)), bool(rng.randrange(2))))
            found = solve(edges, codes, queries)
            assert (found is not None) == history_oracle(edges, codes, queries)
            if found is not None:
                check_physical(rule, seam, found, queries, rng.randrange(-8, 9))
                total += 1
    for tail in (0, 1, 4, 12, 24, 46, 94):
        span = 2 * tail + 1
        rows = [PERIOD[y % 14] for y in range(-tail - 2, tail + 3)]
        assert (2, 0) in step(exterior(rows, -tail - 2), rule=rule)
        check_physical(rule, [0] * (span + 4), rows, [Query(tail, tail, True)], -tail)
    print(f"{rule.__name__}: 108 short banks, {total} witnesses, and period replay through generation 96")


def check_third_step(rule: Rule, code: int, outside: int, time: int) -> None:
    height = 2 * time + 1
    center = time - 2
    rows = [(outside >> (2 * i)) & 3 for i in range(height)]
    cells = exterior(rows, -2) | {(0, i - 2) for i in range(height) if code >> i & 1}
    second = step(step(cells, rule=rule), rule=rule)
    assert any(x >= 3 and 0 <= y <= 2 * (time - 2) for x, y in second)
    third = step(second, rule=rule)
    lower, upper = center - (time - 3), center + (time - 3)
    assert all(x <= 3 or not lower <= y <= upper for x, y in third)
    assert all((3, y) in third for y in range(lower, upper + 1))
    for _ in range(3, time):
        third = step(third, rule=rule)
    assert (time, center) in third
    print(f"{rule.__name__}: allowing third-step clearance restores the generation-{time} live read")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-data", action="store_true", help="print the two certified traces as hexadecimal masks")
    args = parser.parse_args()
    for rule, code, extent in ((local_rule, 783, 7), (highlife_rule, 13121355872, 30)):
        edges = build_edges(rule, 2)
        positive = live_transfers(edges)
        masks = trace(positive, code, extent)
        assert masks[-1] == 0
        if args.lean_data:
            print(f"{rule.__name__}: [{', '.join(hex(mask) for mask in masks)}]")
            continue
        length, word = shortest_rejection(positive)
        assert length == extent
        print(f"{rule.__name__}: shortest all-live obstruction has {length} rows, seam word {word}")
        check_banks(rule, edges)
    if not args.lean_data:
        check_third_step(local_rule, 783, 79044, 5)
        check_third_step(highlife_rule, 13121355872, 9134926481268224432, 17)


if __name__ == "__main__":
    main()
