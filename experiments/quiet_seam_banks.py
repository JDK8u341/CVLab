"""Compare shared-exterior rank scanning with full short histories and planar replay."""

from collections import deque
from dataclasses import dataclass
from random import Random

from cvlab.life import Rule, highlife_rule, local_rule, step

from quiet_seam_probes import indices, quiet_moves

type TransitionTable = list[list[tuple[int, int, bool]]]


@dataclass(frozen=True)
class Query:
    center: int
    delay: int
    live: bool

    @property
    def lo(self) -> int:
        return self.center - self.delay

    @property
    def hi(self) -> int:
        return self.center + self.delay

    def covers(self, i: int) -> bool:
        return self.lo <= i <= self.hi

    def accepts(self, history: int) -> bool:
        mask = ((1 << (2 * self.delay + 1)) - 1) << self.lo
        return ((history & mask) == mask) == self.live


def transitions(rule: Rule) -> TransitionTable:
    quiet = quiet_moves(rule, 3)
    result = []
    for state in range(64):
        a, b = divmod(state, 8)
        quiet_targets = {target for target, _, _ in quiet[state]}
        row = []
        for c in range(8):
            target = b * 8 + c
            exterior_neighbors = (a & 1) + (c & 1) + sum((row >> 1) & 1 for row in (a, b, c))
            pulse = sum(1 << count for count in range(4) if rule(bool(b & 1), exterior_neighbors + count))
            row.append((target, pulse, target in quiet_targets))
        result.append(row)
    return result


def scan(moves: TransitionTable, counts: list[int], queries: list[Query]) -> list[int] | None:
    ranks = dict.fromkeys(range(64), 1)
    predecessors = []
    for i, count in enumerate(counts):
        covering = [query for query in queries if query.covers(i)]
        require_live = any(query.live for query in covering)
        deadline = max((query.lo + 2 for query in covering if not query.live and query.hi == i), default=0)
        next_ranks, parent = {}, {}
        for state, rank in ranks.items():
            for target, pulse, clear in moves[state]:
                live = bool(pulse >> count & 1)
                if (covering and not clear) or (require_live and not live):
                    continue
                new_rank = rank if live else i + 2
                if new_rank >= deadline and new_rank > next_ranks.get(target, 0):
                    next_ranks[target] = new_rank
                    parent[target] = state
        predecessors.append(parent)
        ranks = next_ranks
    if not ranks:
        return None
    state = min(ranks)
    tails = []
    for parent in reversed(predecessors):
        tails.append(state % 8)
        state = parent[state]
    return [state // 8, state % 8, *reversed(tails)]


def full_histories(moves: TransitionTable, counts: list[int], queries: list[Query]) -> bool:
    states = {(state, 0) for state in range(64)}
    for i, count in enumerate(counts):
        cover = any(query.covers(i) for query in queries)
        states = {
            (target, history | ((pulse >> count & 1) << i))
            for state, history in states for target, pulse, clear in moves[state] if clear or not cover
        }
    return any(all(query.accepts(history) for query in queries) for _, history in states)


def planar_check(rule: Rule, seam: list[int], rows: list[int], queries: list[Query], origin: int) -> None:
    cells = {(0, origin + i - 1) for i, live in enumerate(seam) if live}
    cells.update((x + 1, origin + i - 1) for i, row in enumerate(rows) for x in range(3) if row >> x & 1)
    if not queries:
        return
    cells = step(cells, rule=rule)
    assert all(x < 2 or not any(q.covers(y - origin) for q in queries) for x, y in cells)
    latest = max(q.delay for q in queries)
    for delay in range(latest + 1):
        for q in queries:
            if q.delay == delay:
                assert ((delay + 1, origin + q.center) in cells) == q.live
        if delay < latest:
            cells = step(cells, rule=rule)


def counts_of(seam: list[int]) -> list[int]:
    return [sum(seam[i:i + 3]) for i in range(len(seam) - 2)]


def compare_short(rule: Rule, moves: TransitionTable, rng: Random) -> None:
    passed = 0
    for length in range(1, 8):
        candidates = [Query(i, delay, live) for i in range(length)
                      for delay in range(1 + min(i, length - i - 1)) for live in (False, True)]
        for _ in range(20):
            seam = [rng.randrange(2) for _ in range(length + 2)]
            queries = rng.sample(candidates, rng.randrange(1 + min(7, len(candidates))))
            counts = counts_of(seam)
            witness = scan(moves, counts, queries)
            assert (witness is not None) == full_histories(moves, counts, queries)
            if witness is not None:
                planar_check(rule, seam, witness, queries, rng.randint(-10, 10))
                passed += 1
    print(f"{rule.__name__}: 140 histories agree, {passed} witnesses replayed on the plane")


def check_large(rule: Rule, moves: TransitionTable) -> None:
    for delay in (1, 4, 12, 24):
        length = 2 * delay + 1
        dead = Query(delay, delay, False)
        singles = [Query(i, 0, True) for i in range(length)]
        zeros = [0] * length
        seam = [0] * (length + 2)
        assert scan(moves, zeros, [dead, *singles]) is None
        assert scan(moves, zeros, singles) is not None
        for mark in range(length):
            queries = [dead, *singles[:mark], *singles[mark + 1:]]
            witness = scan(moves, zeros, queries)
            assert witness is not None
            if mark in (0, delay, length - 1):
                planar_check(rule, seam, witness, queries, -13)

    n = 7
    cut = 6 * n
    span = 2 * cut + 1
    period = [1, 1, 3, 5, 1, 5]
    sources = []
    for tag in range(n):
        rows = [3 if row == 6 * tag else period[row % 6] for row in range(-1, span + 1)]
        sources.append(rows)
    assert all(rows[cut:] == sources[0][cut:] for rows in sources)
    for later in range(1, n):
        query_delay = cut - (6 * later + 1)
        for tag in (0, later - 1, later):
            planar_check(rule, [0] * (span + 2), sources[tag], [Query(cut, query_delay, tag != later)], 0)
    print(f"{rule.__name__}: conflicts up to 50 slots, every single deletion, and shared-cut memory replayed")


def shortest_blank_word(rule: Rule, moves: TransitionTable) -> None:
    by_bit = [[sum(1 << target for target, pulse, clear in row if clear and (pulse & 1) == bit)
               for row in moves] for bit in (0, 1)]
    initial = (1 << 64) - 1
    reached = {initial}
    pending = deque([(initial, "")])
    while pending:
        mask, word = pending.popleft()
        if not mask:
            break
        for bit, table in enumerate(by_bit):
            new = 0
            for source in indices(mask):
                new |= table[source]
            if new not in reached:
                reached.add(new)
                pending.append((new, word + str(bit)))
    else:
        raise AssertionError("Every blank-seam word is realizable")
    assert word == "01010011101101"
    queries = [Query(i, 0, live == "1") for i, live in enumerate(word)]
    assert scan(moves, [0] * len(word), queries) is None
    for i in range(len(word)):
        partial = queries[:i] + queries[i + 1:]
        rows = scan(moves, [0] * len(word), partial)
        assert rows is not None
        planar_check(rule, [0] * (len(word) + 2), rows, partial, 0)
    print(f"{rule.__name__}: shortest blank-seam forbidden word {word}, every single deletion realizes")


def main() -> None:
    for rule in (local_rule, highlife_rule):
        moves = transitions(rule)
        compare_short(rule, moves, Random(258))
        check_large(rule, moves)
        shortest_blank_word(rule, moves)


if __name__ == "__main__":
    main()
