"""Measure seam-history memories and generate checked lower bounds for linear endpoint readout."""

import argparse
from collections.abc import Callable, Iterator
from functools import cache
from itertools import product

from corner_feedback import RULES
from cvlab.life import Rule
from four_slot_chain import EAST_REPRESENTATIVE, SEEDS, local_step, to_east, west_message


type Letter = tuple[int, int]
type Word = tuple[Letter, ...]
type Candidates = tuple[int, ...]
type Endpoints = tuple[Candidates, Candidates]

DEPTH = 9


def seam_successors(rule: Rule) -> Callable[[Endpoints], Iterator[tuple[Letter, Endpoints]]]:
    """Construct the observer for the two directed reports and two hidden drives."""
    reports = (tuple(to_east(s) for s in range(512)), tuple(west_message(s & 7) for s in range(512)))

    @cache
    def options(side: int, states: Candidates) -> tuple[int, ...]:
        return tuple(sorted({reports[side][state] for state in states}))

    @cache
    def follow(side: int, pool: Candidates, emits: int, receives: int) -> Candidates:
        west, east = (0, EAST_REPRESENTATIVE[receives]) if side == 0 else (receives, 0)
        return tuple(sorted({local_step(rule, state, command, west, east)
                             for state in pool if reports[side][state] == emits for command in (0, 1)}))

    def successors(endpoints: Endpoints) -> Iterator[tuple[Letter, Endpoints]]:
        left, right = endpoints
        for east, west in product(options(0, left), options(1, right)):
            yield (east, west), (follow(0, left, east, west), follow(1, right, west, east))

    return successors


def seam_layers(rule: Rule, depth: int) -> Iterator[dict[Endpoints, Word]]:
    """Keep one common seam record for each pair of exact endpoint sets at a given depth."""
    initial = tuple(SEEDS)
    frontier: dict[Endpoints, Word] = {(initial, initial): ()}
    successors = seam_successors(rule)
    for _ in range(depth):
        next_frontier: dict[Endpoints, Word] = {}
        for endpoints, past in frontier.items():
            for letter, after in successors(endpoints):
                next_frontier.setdefault(after, past + (letter,))
        frontier = next_frontier
        yield frontier


def seam_closure(rule: Rule) -> dict[Endpoints, Word]:
    """Keep a shortest seam record for each pair reachable at any depth."""
    initial = (tuple(SEEDS), tuple(SEEDS))
    successors = seam_successors(rule)
    shortest = {initial: ()}
    pending = [initial]
    for endpoints in pending:
        for letter, after in successors(endpoints):
            if after not in shortest:
                shortest[after] = shortest[endpoints] + (letter,)
                pending.append(after)
    return shortest


def zero_seam_rows(frontier: dict[Endpoints, Word]) -> dict[int, Word]:
    """Fix the right endpoint to raw state zero and both terminal seam messages to zero."""
    rows: dict[int, Word] = {}
    for (left, right), word in sorted(frontier.items(), key=lambda entry: entry[1]):
        if 0 in right:
            row = sum(1 << state for state in left if to_east(state) == 0)
            if row:
                rows.setdefault(row, word)
    return rows


def basis(rows: dict[int, Word]) -> tuple[list[Word], list[int], list[tuple[int, int, int]]]:
    pivots: dict[int, tuple[int, int]] = {}
    selected_words = []
    selected_rows = []
    for row, word in rows.items():
        unexplained = row
        mask = 1 << len(selected_rows)
        while unexplained:
            position = unexplained.bit_length() - 1
            if position in pivots:
                existing, combination = pivots[position]
                unexplained ^= existing
                mask ^= combination
            else:
                pivots[position] = unexplained, mask
                selected_rows.append(row)
                selected_words.append(word)
                break
    return selected_words, selected_rows, [(p, *pivots[p]) for p in sorted(pivots, reverse=True)]


def experiment() -> None:
    for name, _, rule in RULES:
        for depth, frontier in enumerate(seam_layers(rule, DEPTH), 1):
            rows = zero_seam_rows(frontier)
            _, _, pivots = basis(rows)
            print(f"{name}, depth {depth}: {len(frontier)} joint endpoint pairs, "
                  f"{len(rows)} nonempty zero-seam rows, GF(2) rank {len(pivots)}.")
        closure = seam_closure(rule)
        rows = zero_seam_rows(closure)
        _, _, pivots = basis(rows)
        print(f"{name}, all depths: {len(closure)} joint endpoint pairs, "
              f"{len(rows)} nonempty zero-seam rows, GF(2) rank {len(pivots)}.")


def lean_certificate() -> None:
    print("import CVLab.AdjacentPastRank\n\nnamespace CVLab\n")
    print("set_option maxRecDepth 20000\nset_option maxHeartbeats 80000000\n")
    for _, lean, rule in RULES:
        frontier = list(seam_layers(rule, DEPTH))[-1]
        words, rows, pivots = basis(zero_seam_rows(frontier))
        print(f"private def {lean}Logs : List (List AdjacentSeamLetter) :=")
        entries = ["[" + ",".join(f"({a},{b})" for a, b in word) + "]" for word in words]
        print("  [" + ",\n   ".join(entries) + "]\n")
        print(f"private def {lean}Rows : List Nat :=\n  [" + ",\n   ".join(map(str, rows)) + "]\n")
        print(f"private def {lean}Pivots : List PivotRow :=")
        print("  [" + ",\n   ".join(f"⟨{position}, {row}, {mask}⟩" for position, row, mask in pivots) + "]\n")
        print(f"private theorem {lean}Rows_exact : {lean}Logs.map (adjacentZeroSeamRow {lean}) = {lean}Rows := by")
        print("  decide +kernel\n")
        print(f"private theorem {lean}Pivots_verified : verifyBasis 512 {lean}Rows {lean}Pivots = true := by")
        print("  decide +kernel\n")
        print(f"theorem {lean}_past_linear_features (features : List Nat)")
        print(f"    (reads : AdjacentLinearEndpointReadout {lean} {DEPTH} features) : {len(pivots)} ≤ features.length := by")
        print(f"  exact adjacentRank_of_checked {lean} {DEPTH} {lean}Logs {lean}Pivots (by decide +kernel)")
        print(f"    ({lean}Rows_exact.symm ▸ {lean}Pivots_verified) features reads\n")
        print(f"theorem {lean}_parallel_past_linear_features (copies : Nat) (features : List Nat)")
        print(f"    (reads : ParallelLinearEndpointReadout {lean} {DEPTH} copies features) :")
        print(f"    {len(pivots)} ^ copies ≤ features.length := by")
        print(f"  exact parallelAdjacentRank_of_checked {lean} {DEPTH} {lean}Logs {lean}Pivots (by decide +kernel)")
        print(f"    ({lean}Rows_exact.symm ▸ {lean}Pivots_verified) copies features reads\n")
    print("end CVLab")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="emit the checked depth-nine lower bounds")
    if parser.parse_args().lean:
        lean_certificate()
    else:
        experiment()
