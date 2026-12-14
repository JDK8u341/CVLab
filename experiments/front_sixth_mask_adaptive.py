"""Independent exact search for adaptive seam probes. Python 3.12, no dependencies.

Run: python experiments/front_sixth_mask_adaptive.py [--full] [--tree path.json]
The DP minimizes total root-to-leaf depth for one visit per *code*, then
worst depth. A separate adversary proves the minimax bound, not just an
average-cost bound. This program reads neither Lean tables nor a saved tree.
"""

import argparse
import json
from collections import Counter
from functools import cache
from itertools import product
from pathlib import Path

# Pair (x,y) is x + 2*y. Digit 0 is failure, digits 1..4 are pair + 1.
type State = tuple[tuple[int, ...], ...]
type Probe = tuple[int, int]  # entrance, subset of eligible seam pairs
type Partition = tuple[int, ...]  # one bitset of candidate codes per digit
PAIRS = range(4)

# Probe.fifteen: (entrance, suffix, exit) in the exact public order.
FIFTEEN = (
    [(i // 4, "", i % 4) for i in range(10)]
    + [(2, "0", 1)]
    + [(l, "00", 0) for l in PAIRS]
)


def advance(s: State, active: str) -> State:
    """Only the least prefix reaching each pair can win a lexicographic tie."""
    return tuple(
        tuple(dict.fromkeys(
            (p >> 1) + 2 * bit
            for p in row for bit in (0, 1)
            if active == "0" or p.bit_count() + bit == 1
        ))
        for row in s
    )


def enumerate_states() -> dict[State, str]:
    """Close under both one-window moves; BFS gives rank and shortest mask."""
    queue = [tuple((i,) for i in PAIRS)]
    reps = {queue[0]: ""}
    for state in queue:
        for b in "01":
            nxt = advance(state, b)
            if nxt not in reps:
                reps[nxt] = reps[state] + b
                queue.append(nxt)
    return reps


def eligible(suffix: State, r: int) -> int:
    return sum(1 << p for p in PAIRS if r in suffix[p])


def digit(s: State, q: Probe) -> int:
    l, allowed = q
    return next((p + 1 for p in s[l] if allowed & (1 << p)), 0)


def brute(mask: str, suffix: str) -> dict[tuple[int, int], int]:
    """No state compression: enumerate entire words, including both endpoints."""
    constraint = mask + suffix
    active = [i for i, b in enumerate(constraint) if b == "1"]
    out = {}
    k = len(mask)
    for w in product((0, 1), repeat=len(constraint) + 2):
        if all(w[i] + w[i+1] + w[i+2] == 1 for i in active):
            key = (w[0] + 2*w[1], w[-2] + 2*w[-1])
            out.setdefault(key, 1 + w[k] + 2*w[k+1])
    return out


def find_star(states: list[State]) -> tuple[int, list[int]]:
    """Greedy *discovery* only; verify disjointness even for all 16 filters."""
    tests = [tuple(digit(s, q) for s in states) for q in product(PAIRS, range(16))]
    best = (-1, [])
    for i in range(len(states)):
        differences = [
            ({k for k, t in enumerate(tests) if t[i] != t[j]}, j)
            for j in range(len(states)) if i != j
        ]
        covered, neighbors = set(), []
        for diff, j in sorted(differences, key=lambda x: len(x[0])):
            if diff and covered.isdisjoint(diff):
                covered.update(diff)
                neighbors.append(j)
        if len(neighbors) > len(best[1]):
            best = i, neighbors
    i, neighbors = best
    assert all(sum(t[i] != t[j] for j in neighbors) <= 1 for t in tests)
    return best


def partitions(states: list[State], tests: list[Probe]) -> dict[Partition, int]:
    """Retain one probe per informative partition, ignoring digit relabeling."""
    seen = set()
    choices = {}
    for index, q in enumerate(tests):
        buckets = [0] * 5
        for i, s in enumerate(states):
            buckets[digit(s, q)] |= 1 << i
        key = tuple(sorted(x for x in buckets if x))
        if len(key) > 1 and key not in seen:
            seen.add(key)
            choices[tuple(buckets)] = index
    return choices


def optimize(n: int, choices: dict[Partition, int]):
    """Bellman recurrence: each informative query costs |S| plus child costs.

    Non-splitting probes can always be deleted. Each child is strictly smaller,
    so this covers all finite policies, with no guessed depth cap.
    """
    policy = {}

    @cache
    def cost(s: int) -> tuple[int, int]:
        size = s.bit_count()
        if size <= 1:
            return 0, 0
        seen = set()
        best = None
        for buckets in choices:
            children = tuple(sorted((b & s for b in buckets if b & s),
                                    key=int.bit_count, reverse=True))
            if len(children) <= 1 or children in seen:
                continue
            seen.add(children)
            total, depth = size, 0
            for c in children:
                subtotal, subdepth = cost(c)
                total += subtotal
                depth = max(depth, 1 + subdepth)
            # Last two fields give a reproducible tie break.
            key = total, depth, tuple(c.bit_count() for c in children), buckets
            if best is None or key < best:
                best = key
        if best is None:
            raise ValueError("Indistinguishable codes in the selected vocabulary")
        policy[s] = best[-1]
        return best[:2]

    def tree(s: int):
        if not s:
            return None
        if s.bit_count() == 1:
            return s.bit_length() - 1
        buckets = policy[s]
        return [choices[buckets], [tree(b & s) for b in buckets]]

    root = (1 << n) - 1
    score = cost(root)
    result = tree(root)
    cost.cache_clear()
    return score, result


def replay(tree, readings: list[list[int]]) -> Counter:
    """Consume answers as a black box; no state lookup during traversal."""
    lengths = Counter()
    used = set()
    for rank, row in enumerate(readings):
        node, depth = tree, 0
        while isinstance(node, list):
            index, branches = node
            used.add(index)
            node = branches[row[index]]
            depth += 1
        assert node == rank
        lengths[depth] += 1
    assert used == set(range(len(FIFTEEN)))
    return lengths


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true",
                        help="also optimize beyond the fifteen probes (slower)")
    parser.add_argument("--tree", type=Path, help="write [probeIndex, five children]; "
                        "leaves are ranks, impossible branches are null")
    args = parser.parse_args()
    reps = enumerate_states()
    states = list(reps)
    by_mask = {mask: s for s, mask in reps.items()}
    assert len(states) == 94 and len({row for s in states for row in s}) == 14

    # Every suffix has one of these states. Shortest representatives therefore
    # enumerate every physical filter, even when suffix lengths are unbounded.
    filters = {}
    for s, mask in reps.items():
        for r in PAIRS:
            filters.setdefault(eligible(s, r), (mask, r))
    short = [f for f, (mask, _) in filters.items() if len(mask) <= 2]
    assert len(short) == 9 and len(filters) == 11
    vocab = [(l, eligible(by_mask[mask], r)) for l, mask, r in FIFTEEN]
    pools = [partitions(states, list(product(PAIRS, fs)))
             for fs in [short, filters, range(16)]]
    assert list(map(len, pools)) == [32, 37, 48]
    print("94 states; <=2 / physical / arbitrary: 9 / 11 / 16 filters,"
          " 32 / 37 / 48 informative partitions")

    center, witnesses = find_star(states)
    assert len(witnesses) == 8
    print(f"Lower bound: code {center} ({reps[states[center]]}) vs {witnesses}")
    score, tree = optimize(len(states), partitions(states, vocab))
    assert score == (465, len(witnesses))

    readings = []
    for s, mask in reps.items():
        oracle = {w: brute(mask, w) for w in ("", "0", "00")}
        row = [oracle[w].get((l, r), 0) for l, w, r in FIFTEEN]
        assert row == [digit(s, q) for q in vocab]
        readings.append(row)
    depths = replay(tree, readings)
    assert (sum(h * c for h, c in depths.items()), max(depths)) == score
    print(f"All {len(states)*len(vocab)} whole-word readings matched."
          f" Path histogram {dict(sorted(depths.items()))}; total {score[0]}.")
    if args.tree:
        args.tree.write_text(json.dumps(tree), encoding="utf-8")
    if args.full:
        for name, pool in zip(("<=2", "physical", "arbitrary"), pools):
            score, _ = optimize(len(states), pool)
            assert score == (460, 8)
            print(f"{name}: total {score[0]}, worst {score[1]}")


if __name__ == "__main__":
    main()
