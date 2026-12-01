"""Cross-check compiled seam transfers against row-by-row evaluation."""

from dataclasses import dataclass, replace
from random import Random

from cvlab.life import Rule, highlife_rule, local_rule

from quiet_seam_banks import Query, TransitionTable, planar_check, scan, transitions

type Clauses = dict[int, int]
type Matrix = dict[tuple[int, int], Clauses]


@dataclass(frozen=True)
class Check:
    count: int
    clear: bool
    live: bool
    stamp: int
    deadline: int


def schedule(counts: list[int], queries: list[Query]) -> list[Check]:
    checks = []
    for i, count in enumerate(counts):
        covers = [q for q in queries if q.covers(i)]
        deadline = max((q.lo + 2 for q in covers if not q.live and q.hi == i), default=0)
        checks.append(Check(count, bool(covers), any(q.live for q in covers), i + 2, deadline))
    return checks


def edges(moves: TransitionTable, check: Check):
    for source, row in enumerate(moves):
        for target, pulse, clear in row:
            live = bool(pulse >> check.count & 1)
            if (not check.clear or clear) and (not check.live or live):
                yield source, target, live


def replay(moves: TransitionTable, checks: list[Check], ranks: list[int]) -> list[int]:
    for check in checks:
        following = [0] * 64
        for source, target, live in edges(moves, check):
            rank = ranks[source]
            if not rank:
                continue
            after = rank if live else max(rank, check.stamp)
            if after >= check.deadline:
                following[target] = max(following[target], after)
        ranks = following
    return ranks


def multiply(left: Matrix, right: Matrix) -> Matrix:
    by_start: dict[int, list[tuple[int, Clauses]]] = {}
    for (middle, target), clauses in right.items():
        by_start.setdefault(middle, []).append((target, clauses))
    result: Matrix = {}
    for (source, middle), first in left.items():
        for target, last in by_start.get(middle, ()):
            out = result.setdefault((source, target), {})
            # Cross every pair of clauses independently of Lean's
            # cutoff-pulling implementation.
            for key, floor in first.items():
                for next_key, next_floor in last.items():
                    lower = key if floor > next_key else max(key, next_key)
                    out[lower] = max(out.get(lower, 0), floor, next_floor)
    return result


def identity() -> Matrix:
    return {(i, i): {0: 0} for i in range(64)}


def compile_rows(moves: TransitionTable, rows: list[Check]) -> Matrix:
    matrix = identity()
    for check in rows:
        one: Matrix = {}
        for source, target, live in edges(moves, check):
            floor = 0 if live else check.stamp
            lower = 0 if not live and floor >= check.deadline else max(0, check.deadline - 1)
            one[source, target] = {lower: floor}
        matrix = multiply(matrix, one)
    return matrix


def act(matrix: Matrix, ranks: list[int]) -> list[int]:
    out = [0] * 64
    for (source, dst), clauses in matrix.items():
        rank = ranks[source]
        for lower, floor in clauses.items():
            if lower < rank:
                out[dst] = max(out[dst], rank, floor)
    return out


def shift_index(value: int, offset: int) -> int:
    return value + offset if value else 0


def shift_matrix(matrix: Matrix, offset: int) -> Matrix:
    return {pair: {shift_index(key, offset): shift_index(floor, offset) for key, floor in clauses.items()}
            for pair, clauses in matrix.items()}


def shift_rows(rows: list[Check], offset: int) -> list[Check]:
    return [replace(check, stamp=shift_index(check.stamp, offset),
                    deadline=check.deadline + offset if check.deadline > 1 else check.deadline)
            for check in rows]


def repeat_blocks(block: Matrix, stride: int, copies: int) -> Matrix:
    if copies == 0:
        return identity()
    half = copies // 2
    shared = repeat_blocks(block, stride, half)
    doubled = multiply(shared, shift_matrix(shared, half * stride))
    if copies % 2:
        return multiply(doubled, shift_matrix(block, 2 * half * stride))
    return doubled


def check_cuts(rule: Rule, moves: TransitionTable) -> None:
    rng = Random(258)
    for _ in range(28):
        span = rng.randrange(1, 15)
        seam = [rng.randrange(2) for _ in range(span + 2)]
        counts = [sum(seam[i:i + 3]) for i in range(span)]
        queries = []
        for _ in range(rng.randrange(1, 8)):
            center = rng.randrange(span)
            queries.append(Query(center, rng.randrange(1 + min(center, span - center - 1)), bool(rng.randrange(2))))
        rows = schedule(counts, queries)
        cut = rng.randrange(span + 1)
        base = compile_rows(moves, rows)
        split = multiply(compile_rows(moves, rows[:cut]), compile_rows(moves, rows[cut:]))
        offset = rng.choice([1, 7, 101, 10**12])
        relocated = shift_matrix(base, offset)
        moved_rows = shift_rows(rows, offset)
        assert all(len(clauses) <= 1 + sum(not q.live for q in queries) for clauses in base.values())
        for ceiling in (1, span + 3, offset + span + 3, 2 * 10**12):
            ranks = [rng.randrange(ceiling + 1) for _ in range(64)]
            direct = replay(moves, rows, ranks)
            assert act(base, ranks) == direct == act(split, ranks)
            assert act(relocated, ranks) == replay(moves, moved_rows, ranks)
    print(f"{rule.__name__}: 28 compiled cuts and translations agree at arbitrary entrance ranks")


def check_repetition(rule: Rule, moves: TransitionTable) -> None:
    width = 5
    local = [Query(0, 0, True), Query(2, 1, False), Query(4, 0, True)]
    rows = schedule([0] * width, local)
    base = compile_rows(moves, rows)
    for copies in (0, 1, 2, 3, 8, 13):
        joint = [Query(q.center + width * c, q.delay, q.live) for c in range(copies) for q in local]
        counts = [0] * (width * copies)
        expanded = schedule(counts, joint)
        translated = [row for c in range(copies) for row in shift_rows(rows, width * c)]
        assert expanded == translated
        accelerated = repeat_blocks(base, width, copies)
        for ranks in ([1] * 64, list(range(64)), [10**12] * 64):
            assert act(accelerated, ranks) == replay(moves, expanded, ranks)
        witness = scan(moves, counts, joint)
        assert (witness is not None) == any(act(accelerated, [1] * 64))
        if witness is not None:
            planar_check(rule, [0] * (len(counts) + 2), witness, joint, -3)

    live_only = compile_rows(moves, schedule([0], [Query(0, 0, True)]))
    billion = repeat_blocks(live_only, 1, 10**9)
    assert all(list(clauses) == [0] for clauses in billion.values())
    assert any(act(billion, [1] * 64))
    print(f"{rule.__name__}: repeated mixed banks replayed, 10^9 live-only rows use one clause per occupied entry")


def main() -> None:
    for rule in (local_rule, highlife_rule):
        moves = transitions(rule)
        check_cuts(rule, moves)
        check_repetition(rule, moves)


if __name__ == "__main__":
    main()
