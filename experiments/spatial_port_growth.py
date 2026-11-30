"""Measure raw and trimmed spatial interfaces as the time horizon grows."""

import argparse
from collections.abc import Callable, Iterable

from corner_feedback import RULES
from spatial_cut_conflicts import binary_rank, compare_all_cuts, context_masks, greedy_clique, transpose
from spatial_endpoint_duration import Transfers, members, port_tables


def reachable(initial: int, neighbors: Callable[[int], Iterable[int]]) -> set[int]:
    queue = members(initial)
    seen = set(queue)
    for port in queue:
        for target in neighbors(port):
            if target not in seen:
                seen.add(target)
                queue.append(target)
    return seen


def support(left: int, right: int, tables: Transfers) -> tuple[int, int, int, int]:
    """Forget labels for closure, since an edge needs only one possible label."""
    forwards: dict[int, int] = {}
    backwards: dict[int, list[int]] = {}
    for row in tables:
        for port, targets in row.items():
            forwards[port] = forwards.get(port, 0) | targets
    for port, targets in forwards.items():
        for target in members(targets):
            backwards.setdefault(target, []).append(port)
    starts = reachable(right, lambda p: members(forwards.get(p, 0)))
    finishes = reachable(left, lambda p: backwards.get(p, ()))
    useful = sum(1 << p for p in starts & finishes)
    return len(starts), len(finishes), useful, sum(mask.bit_count() for mask in forwards.values())


def compatibility(lefts: list[int], rights: list[int], useful: int) -> tuple[dict[int, int], list[int]]:
    """Index right contexts by port. A union gives all the matches of one left context."""
    ports = members(useful)
    incidence = {p: bytearray((len(rights) + 7) // 8) for p in ports}
    for index, mask in enumerate(rights):
        for p in members(mask):
            incidence[p][index // 8] |= 1 << (index % 8)
    right_contexts = {p: int.from_bytes(bits, "little") for p, bits in incidence.items()}
    rows = []
    for mask in lefts:
        compatible = 0
        for p in members(mask):
            compatible |= right_contexts[p]
        rows.append(compatible)
    return right_contexts, rows


def conflict_edges(lefts: list[int], rights: list[int], rows: list[int],
                   right_contexts: dict[int, int]) -> dict[int, int]:
    ports = list(right_contexts)
    all_right = (1 << len(rights)) - 1
    incompatible = dict.fromkeys(ports, 0)
    for mask, compatible in zip(lefts, rows, strict=True):
        rejected = all_right ^ compatible
        for p in members(mask):
            incompatible[p] |= rejected
    edges = dict.fromkeys(ports, 0)
    for p, rejected in incompatible.items():
        for q, contains in right_contexts.items():
            if rejected & contains:
                edges[p] |= 1 << q
                edges[q] |= 1 << p
    return edges


def conflicts(lefts: list[int], rights: list[int], useful: int) -> dict[int, int]:
    right_contexts, rows = compatibility(lefts, rights, useful)
    return conflict_edges(lefts, rights, rows, right_contexts)


def greedy_coloring(edges: dict[int, int], remaining: int) -> list[int]:
    palette = []
    while remaining:
        available = remaining
        color = 0
        while available:
            port = min(members(available), key=lambda p: (edges[p] & available).bit_count())
            bit = 1 << port
            color |= bit
            available &= ~(bit | edges[port])
        palette.append(color)
        remaining &= ~color
    return palette


def report_conflicts(left: int, right: int, tables: Transfers, useful: int) -> dict[int, int]:
    # Trimming preserves the existence of a common port of any two contexts.
    lefts = sorted({mask & useful for mask in context_masks(left, transpose(tables))})
    rights = sorted({mask & useful for mask in context_masks(right, tables)})
    right_contexts, rows = compatibility(lefts, rights, useful)
    edges = conflict_edges(lefts, rights, rows, right_contexts)
    clique = greedy_clique(edges, useful)
    palette = greedy_coloring(edges, useful)
    assert len(clique) <= len(palette)
    assert all(not edges[p] & color for color in palette for p in members(color))
    print(f"  {len(lefts)} left and {len(rights)} right trimmed contexts, "
          f"{sum(mask.bit_count() for mask in edges.values()) // 2} conflicts. "
          f"Single-cut color count between {len(clique)} and {len(palette)}.", flush=True)
    print(f"  GF(2) rank of compatibility {binary_rank(rows)}. "
          f"Raw candidate-mask ranks are {binary_rank(lefts)} on the left and {binary_rank(rights)} on the right.", flush=True)
    visited, word = compare_all_cuts(left, right, tables, palette)
    if word is None:
        print(f"  The greedy {len(palette)}-color palette agrees at all cuts over {visited} paired states.", flush=True)
    else:
        print(f"  The greedy palette at all cuts disagrees on {word} after discovering {visited} paired states.", flush=True)
    return edges


def measure(steps: int, check_conflicts: bool) -> None:
    retained = []
    comparisons = []
    combined_edges: dict[int, int] = {}
    for name, _, rule in RULES:
        left, right, tables = port_tables(rule, steps)
        starts, finishes, useful, pairs = support(left, right, tables)
        print(f"{name}, {steps} step(s): {6 * 24 ** (steps - 1)} raw ports, {starts} reachable, "
              f"{finishes} extendable, {useful.bit_count()} useful, {pairs} local endpoint pairs.", flush=True)
        retained.append(useful)
        if check_conflicts:
            edges = report_conflicts(left, right, tables, useful)
            for port, neighbors in edges.items():
                combined_edges[port] = combined_edges.get(port, 0) | neighbors
            comparisons.append((name, left, right, tables, useful))
    print(f"  The useful sets differ on {(retained[0] ^ retained[1]).bit_count()} histories.", flush=True)
    if check_conflicts:
        union = retained[0] | retained[1]
        clique = greedy_clique(combined_edges, union)
        common = greedy_coloring(combined_edges, union)
        print(f"  A shared palette needs between {len(clique)} and {len(common)} colors at one cut.", flush=True)
        for name, left, right, tables, useful in comparisons:
            visited, word = compare_all_cuts(left, right, tables, [mask & useful for mask in common])
            if word is None:
                print(f"  The shared palette agrees for {name} at all cuts over {visited} paired states.", flush=True)
            else:
                print(f"  The shared palette for {name} disagrees on {word}.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("steps", nargs="+", type=int, choices=(1, 2, 3, 4))
    parser.add_argument("--conflicts", action="store_true", help="also enumerate the left and right word contexts")
    args = parser.parse_args()
    for steps in args.steps:
        measure(steps, args.conflicts)
