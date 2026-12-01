"""Count single-row seam codes with a fixed graph of endpoint constraints."""

from collections import defaultdict
from itertools import product

PAIR_COUNT = 4
EMPTY_PAIR = 0
EMPTY_MASK = 1 << EMPTY_PAIR
ANY_PAIR = (1 << PAIR_COUNT) - 1
PAIR_MASKS = tuple(range(EMPTY_MASK, ANY_PAIR + 1, 2))

State = tuple[int, int, int]
Subsets = dict[frozenset[State], dict[int, frozenset[State]]]


def edges(pair: int) -> tuple[tuple[int, int], tuple[int, int]]:
    next_pair = (pair % 2) * 2
    count = pair.bit_count()
    return (next_pair, count), (next_pair + 1, count + 1)


def posts(lower: int, begin: int, end: int = ANY_PAIR) -> list[tuple[int, int, int]]:
    return [
        (source, target, count)
        for source in range(PAIR_COUNT)
        if begin >> source & 1
        for target, count in edges(source)
        if count <= 2 and lower + count != 3 and end >> target & 1
    ]


def scan_graph() -> tuple[Subsets, frozenset[State], set[State], int]:
    states = list(product(range(PAIR_COUNT), PAIR_MASKS, PAIR_MASKS))
    initial = {state for state in states if state[1] == ANY_PAIR}
    final = {state for state in states if state[0] == EMPTY_PAIR and state[2] == EMPTY_MASK}
    relation = defaultdict(list)
    predecessors = defaultdict(set)
    for pair, begin, end in states:
        for next_pair, lower in edges(pair):
            if lower == 3:
                continue
            next_begin = sum(1 << target for target in {target for _, target, _ in posts(lower, begin)})
            for next_end in PAIR_MASKS:
                can_end = posts(lower, ANY_PAIR, next_end)
                if end != sum(1 << source for source in {source for source, _, _ in can_end}):
                    continue
                count_mask = sum(1 << count for count in {count for source, _, count in can_end if begin >> source & 1})
                current, following = (pair, begin, end), (next_pair, next_begin, next_end)
                relation[current].append((count_mask, following))
                predecessors[following].add(current)

    useful = set(final)
    pending = list(final)
    for state in pending:
        new = predecessors[state] - useful
        useful.update(new)
        pending.extend(new)

    start = frozenset(initial & useful)
    graph = {}
    queue = [start]
    found = {start}
    for subset in queue:
        choices = defaultdict(set)
        for state in subset:
            for label, following in relation[state]:
                if following in useful:
                    choices[label].add(following)
        graph[subset] = {label: frozenset(targets) for label, targets in choices.items()}
        for next_subset in graph[subset].values():
            if next_subset not in found:
                found.add(next_subset)
                queue.append(next_subset)
    return graph, start, final, len(set().union(*graph))


def counts_through(last: int) -> list[int]:
    graph, start, final, useful = scan_graph()
    assert useful == 39
    assert len(graph) == 34
    paths = {start: 1}
    counts = []
    for _ in range(last + 1):
        counts.append(sum(paths[state] for state in paths if state & final))
        extended = defaultdict(int)
        for state, count in paths.items():
            for following in graph[state].values():
                extended[following] += count
        paths = extended
    return counts


def direct_count(length: int) -> int:
    legal = [row for row in range(1 << length) if not row & (row >> 1) & (row >> 2)]
    profiles = [tuple(((row >> start) & 7).bit_count() for start in range(length)) for row in legal]
    return len({tuple(all(a + b != 3 for a, b in zip(lower, upper)) for upper in profiles) for lower in profiles})


if __name__ == "__main__":
    counts = counts_through(32)
    assert [direct_count(n) for n in range(2, 9)] == counts[2:9]
    print("39 useful endpoint states project to 34 reachable subsets")
    print("Code counts for lengths 2 to 12:", counts[2:13])
    print("Code count at length 32:", counts[32])
