"""Search sparse pair-observer graphs and reproduce the reverse-closure certificate."""

import argparse
from collections import defaultdict, deque
from collections.abc import Callable
from functools import lru_cache
from itertools import product

from corner_feedback import RULES
from cvlab.life import Rule
from four_slot_chain import SEEDS, local_step, reachable_two_tiles, to_east


type Snapshot = tuple[int, int]
type CandidateSet = tuple[int, ...]


def observer[Symbol](labels: list[Symbol], successors: list[CandidateSet]
                     ) -> tuple[dict[Symbol, CandidateSet], Callable[[CandidateSet], dict[Symbol, CandidateSet]]]:
    ordered: dict[Symbol, list[int]] = defaultdict(list)
    for i, symbol in enumerate(labels):
        ordered[symbol].append(i)
    buckets = {symbol: tuple(states) for symbol, states in ordered.items()}

    @lru_cache(maxsize=131072)
    def follow(pool: CandidateSet) -> dict[Symbol, CandidateSet]:
        observed: dict[Symbol, set[int]] = defaultdict(set)
        for state in pool:
            for target in successors[state]:
                observed[labels[target]].add(target)
        return {symbol: tuple(sorted(states)) for symbol, states in observed.items()}

    return buckets, follow


def obstruction_graph(labels: list[Snapshot], successors: list[CandidateSet],
                      read: Callable[[Snapshot], Snapshot] | None = None) -> tuple[int, int, int, int, int | None]:
    """Count productive cycles and find the longest surviving obstruction of length at least three."""
    buckets, follow = observer(labels, successors)
    projected, follow_projection = observer([read(label) for label in labels], successors) if read else ({}, None)
    pending = [(pool, (), projected[read(label)] if read else ()) for label, pool in buckets.items()]
    root_count = len(pending)
    numbers = {state: i for i, state in enumerate(pending)}
    backward: dict[int, list[int]] = defaultdict(list)
    exits = []
    edges = 0
    for index, (whole, tail, visible) in enumerate(pending):
        choices = follow(whole)
        suffix_choices = follow(tail) if tail else buckets
        visible_choices = follow_projection(visible) if follow_projection else {}
        if tail and any(read is None or read(label) in visible_choices for label in suffix_choices.keys() - choices.keys()):
            exits.append(index)
        for label, matches in choices.items():
            vertex = matches, suffix_choices[label], visible_choices[read(label)] if read else ()
            if vertex not in numbers:
                numbers[vertex] = len(pending)
                pending.append(vertex)
            backward[numbers[vertex]].append(index)
            edges += 1

    productive = set(exits)
    pending_reverse = list(exits)
    for index in pending_reverse:
        for prior in backward[index]:
            if prior not in productive:
                productive.add(prior)
                pending_reverse.append(prior)
    incoming = {index: 0 for index in productive}
    onward: dict[int, list[int]] = defaultdict(list)
    for index in productive:
        for prior in backward[index]:
            if prior in productive:
                incoming[index] += 1
                onward[prior].append(index)
    roots = deque(index for index, count in incoming.items() if count == 0)
    peeled = []
    while roots:
        index = roots.popleft()
        peeled.append(index)
        for target in onward[index]:
            incoming[target] -= 1
            if incoming[target] == 0:
                roots.append(target)
    residue = len(productive) - len(peeled)
    if residue:
        return len(pending), edges, len(productive), residue, None
    distances = dict.fromkeys(exits, 1)
    for index in reversed(peeled):
        for target in onward[index]:
            distances[index] = max(distances.get(index, 0), distances[target] + 1)
    length = max((distances.get(root, 0) for root in range(root_count)), default=0) + 1
    return len(pending), edges, len(productive), residue, max(2, length)


def check_family(labels: list[Snapshot], successors: list[CandidateSet], first: Snapshot, pulse: Snapshot,
                 approach: tuple[Snapshot, ...], last: Snapshot, omitted: int) -> None:
    def outcomes[Symbol](read: Callable[[Snapshot], Symbol]) -> set[tuple[bool, bool, bool]]:
        buckets, follow = observer([read(label) for label in labels], successors)

        def run(pool: CandidateSet, word: tuple[Snapshot, ...]) -> CandidateSet:
            for label in word:
                pool = follow(pool).get(read(label), ())
            return pool

        front, back = run(buckets[read(first)], (pulse,)), buckets[read(pulse)]
        seen = set()
        checks = set()
        while (front, back) not in seen:
            seen.add((front, back))
            checks.add((bool(run(front, approach)), bool(run(front, approach + (last,))),
                        bool(run(back, approach + (last,)))))
            front, back = run(front, (pulse,)), run(back, (pulse,))
        return checks

    assert outcomes(lambda pair: pair) == {(True, False, True)}
    for view in (lambda pair: pair[0], lambda pair: pair[1], lambda pair: (pair[0] & ~(1 << omitted), pair[1])):
        assert all(whole for _, whole, _ in outcomes(view))


def reverse_closure(rule: Rule, target: Snapshot) -> list[Snapshot]:
    left: dict[int, dict[tuple[int, int], set[int]]] = defaultdict(lambda: defaultdict(set))
    right: dict[int, dict[tuple[int, int], set[int]]] = defaultdict(lambda: defaultdict(set))
    for state, raw, command in product(range(512), range(8), range(2)):
        left[local_step(rule, state, command, 0, raw)][to_east(state), raw].add(state)
    for state, west, command in product(range(512), range(4), range(2)):
        right[local_step(rule, state, command, west, 0)][west, state & 7].add(state)
    closure = [target]
    seen = set(closure)
    for a, b in closure:
        matches = left[a].keys() & right[b].keys()
        predecessors = {pair for seam in matches for pair in product(left[a][seam], right[b][seam])}
        for pair in sorted(predecessors - seen):
            closure.append(pair)
            seen.add(pair)
    assert not any(a in SEEDS and b in SEEDS for a, b in closure)
    return closure


def emit_certificate() -> None:
    blocked = reverse_closure(RULES[1][2], (399, 326))
    print("import CVLab.AdjacentBackward\n\nnamespace CVLab\n")
    print("private def highBlocked : List AdjacentTileState :=")
    rows = [", ".join(f"({a},{b})" for a, b in blocked[i:i + 8]) for i in range(0, len(blocked), 8)]
    print("  [" + ",\n   ".join(rows) + "]\n")
    print("set_option maxRecDepth 30000\nset_option maxHeartbeats 20000000\nset_option Elab.async false\n")
    for i in range(32):
        print(f"private theorem block{i} : verifyAdjacentBackwardOn highLife highBlocked (adjacentLeftBlock {i}) = true := by")
        print("  decide +kernel\n")
    print("private theorem highBlocked_verified : verifyAdjacentBackward highLife highBlocked = true := by")
    print("  apply verifyAdjacentBackward_blocks\n  intro ⟨block, bound⟩")
    rows = [" ∨ ".join(f"block = {j}" for j in range(i, i + 8)) for i in range(0, 32, 8)]
    print("  have cases : " + " ∨\n    ".join(rows) + " := by omega")
    print("  rcases cases with " + " | ".join(["rfl"] * 32))
    for i in range(32):
        print(f"  · exact block{i}")
    print("""
set_option maxRecDepth 30000 in
private theorem highBlocked_seed_check :
    highBlocked.all (fun state => decide (state ∉ adjacentTileSeeds)) = true := by decide +kernel

theorem adjacentHighLife_unreachable : ¬ (twoAdjacentTiles highLife).ReachFrom adjacentTileSeeds (399,326) :=
  verifiedAdjacentUnreachable highLife highBlocked highBlocked_verified
    (fun state seed blocked => (of_decide_eq_true (List.all_eq_true.mp highBlocked_seed_check state blocked)) seed)
    (by decide +kernel)

end CVLab""")


def experiment() -> None:
    families = (((64, 106), (0, 90), ((0, 122), (0, 115)), (0, 115), 6),
                ((99, 81), (99, 1), ((67, 1), (90, 1)), (46, 1), 2))
    for (name, _, rule), family in zip(RULES, families, strict=True):
        states, successors = reachable_two_tiles(rule)
        labels = [(a // 4, b // 4) for a, b in states]
        vertices, edges, productive, residue, _ = obstruction_graph(labels, successors)
        print(f"{name}: {vertices} monitor vertices, {edges} edges, {productive} productive vertices, {residue} after peeling.")
        check_family(labels, successors, *family)
        print("  Pumped family passes both single-tile views and the specified 13-bit view.")
        for tile in range(2):
            thresholds = []
            for bit in range(7):
                def read(pair: Snapshot) -> Snapshot:
                    field = ~(1 << bit)
                    return (pair[0] & field, pair[1]) if tile == 0 else (pair[0], pair[1] & field)

                _, _, _, _, bound = obstruction_graph(labels, successors, read)
                thresholds.append("unbounded" if bound is None else "≤2" if bound == 2 else str(bound))
            print(f"  Omit one bit from tile {tile}, low to high: {', '.join(thresholds)}.")
    print(f"HighLife: {len(reverse_closure(RULES[1][2], (399, 326)))} states in the backward certificate.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="regenerate the HighLife backward certificate")
    if parser.parse_args().lean:
        emit_certificate()
    else:
        experiment()
