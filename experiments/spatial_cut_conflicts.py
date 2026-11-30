"""Find two-step boundary histories that cannot share a local gluing code."""

from functools import cache
from itertools import product

from corner_feedback import RULES
from cvlab.life import Rule
from spatial_endpoint_duration import Transfers, advance, members, port_tables


def context_masks(initial: int, table: Transfers) -> dict[int, tuple[int, ...]]:
    words = {initial: ()}
    pending = [initial]
    for pool in pending:
        ports = members(pool)
        for label, step in enumerate(table):
            next_pool = advance(step, ports)
            if next_pool not in words:
                words[next_pool] = words[pool] + (label,)
                pending.append(next_pool)
    return words


def transpose(tables: Transfers) -> Transfers:
    reversed_rows = []
    for table in tables:
        row: dict[int, int] = {}
        for right, options in table.items():
            for left in members(options):
                row[left] = row.get(left, 0) | (1 << right)
        reversed_rows.append(row)
    return reversed_rows


def acceptance_rank(lefts: list[int], rights: list[int]) -> int:
    """Rank over GF(2) of the matrix testing exact compatibility of two contexts."""
    pivots = {}
    for right in rights:
        row = sum(1 << index for index, left in enumerate(lefts) if left & right)
        while row:
            leading = row.bit_length() - 1
            if leading not in pivots:
                pivots[leading] = row
                break
            row ^= pivots[leading]
    return len(pivots)


def minimum_colors(neighbors: dict[int, int], vertices: int) -> int:
    # Every class lies in a component of the complement graph.
    remaining = vertices
    total = 0
    while remaining:
        component = 0
        pending = remaining & -remaining
        while pending:
            component |= pending
            after = 0
            for port in members(pending):
                after |= vertices & ~neighbors[port]
            pending = after & ~component
        remaining &= ~component
        ports = members(component)
        local = [sum(1 << j for j, other in enumerate(ports) if neighbors[p] & (1 << other)) for p in ports]

        @cache
        def independent(mask: int) -> bool:
            return all(not (local[i] & mask) for i in members(mask))

        @cache
        def color(mask: int) -> int:
            if not mask:
                return 0
            best = mask.bit_count()
            first = mask & -mask
            choice = mask
            while choice:
                if (choice & first) and independent(choice):
                    best = min(best, 1 + color(mask ^ choice))
                choice = (choice - 1) & mask
            return best

        total += color((1 << len(ports)) - 1)
    return total


def conflict_clique(rule: Rule) -> tuple[int, int, int, int, list[int], int, int, int]:
    left_boundary, right_boundary, tables = port_tables(rule, 2)
    lefts = context_masks(left_boundary, transpose(tables))
    rights = context_masks(right_boundary, tables)

    reachable = 0
    for possible in rights:
        reachable |= possible
    extends = 0
    for possible in lefts:
        extends |= possible
    useful = reachable & extends

    neighbors = dict.fromkeys(members(useful), 0)
    witnesses = {}
    for left, right in product(lefts, rights):
        if left & right:
            continue
        possible_left, possible_right = left & useful, right & useful
        for port in members(possible_left):
            neighbors[port] |= possible_right
        for port in members(possible_right):
            neighbors[port] |= possible_left
        for p, q in product(members(possible_left), members(possible_right)):
            witnesses.setdefault(tuple(sorted((p, q))), (left, right))

    candidates = useful
    clique = []
    while candidates:
        port = max(members(candidates), key=lambda p: (neighbors[p] & candidates).bit_count())
        clique.append(port)
        candidates &= neighbors[port]
    selected = {witnesses[p, q] for p, q in product(clique, clique) if p < q}
    rank = acceptance_rank(list(lefts), list(rights))
    coloring = minimum_colors(neighbors, useful)
    return useful.bit_count(), len(lefts), len(rights), len(witnesses), clique, len(selected), rank, coloring


if __name__ == "__main__":
    for name, _, rule in RULES:
        useful, left, right, conflicts, clique, certificates, rank, coloring = conflict_clique(rule)
        print(f"{name}: {useful} useful ports, {left} left and {right} right context sets, "
              f"{conflicts} incompatible pairs. A clique of {len(clique)} ports uses {certificates} word pairs. "
              f"The induced graph needs {coloring} colors. The GF(2) compatibility rank is {rank}.")
        print(clique)
