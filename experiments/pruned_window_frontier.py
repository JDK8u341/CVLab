"""Measure the reduced monitor for the 13-bit view and compare initial-state scopes."""

from collections import Counter
from itertools import product

from corner_feedback import RULES
from coupled_window_search import observer
from cvlab.life import Rule
from four_slot_chain import chain_step, reachable_two_tiles


DRIVES = tuple(product(range(2), repeat=2))


def all_raw(rule: Rule) -> tuple[list[tuple[int, int]], list[tuple[int, ...]]]:
    states = list(product(range(512), repeat=2))
    successors = []
    for state in states:
        ends = [chain_step(rule, state, drive) for drive in DRIVES]
        successors.append(tuple(dict.fromkeys(a * 512 + b for a, b in ends)))
    return states, successors


def remaining_rows(states: list[tuple[int, int]], edges: list[tuple[int, ...]]) -> tuple[int, int]:
    """Count checked rows at length at least three and those with an eligible forbidden exit."""
    def erase(pair: tuple[int, int]) -> tuple[int, int]:
        return pair[0], pair[1] & ~16

    observations = [(a // 4, b // 4) for a, b in states]
    roots, follow = observer(observations, edges)
    reduced, follow_view = observer([erase(label) for label in observations], edges)
    reached = [(whole, (), reduced[erase(symbol)], 1) for symbol, whole in roots.items()]
    seen = set(reached)
    exits = Counter()
    for whole, tail, projection, depth in reached:
        whole_next = follow(whole)
        tail_next = follow(tail) if tail else roots
        view_next = follow_view(projection)
        if tail and any(erase(symbol) in view_next for symbol in tail_next.keys() - whole_next.keys()):
            exits[depth] += 1
        for symbol, after in whole_next.items():
            suffix = tail_next[symbol]
            if after == suffix:
                continue
            row = (after, suffix, view_next[erase(symbol)], min(depth + 1, 3))
            if row not in seen:
                seen.add(row)
                reached.append(row)
    return sum(depth == 3 for _, _, _, depth in reached), exits[3]


def experiment() -> None:
    for name, _, rule in RULES:
        for scope, collect in (("reachable", reachable_two_tiles), ("raw", all_raw)):
            rows, exits = remaining_rows(*collect(rule))
            print(f"{name}, {scope}: {rows} nonsynchronized rows at length ≥3, {exits} with forbidden exits.", flush=True)


if __name__ == "__main__":
    experiment()
