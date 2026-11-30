"""Find two-step boundary histories that cannot share a local gluing code."""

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


def conflict_clique(rule: Rule) -> tuple[int, int, int, int, list[int], int, int]:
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
    return useful.bit_count(), len(lefts), len(rights), len(witnesses), clique, len(selected), rank


if __name__ == "__main__":
    for name, _, rule in RULES:
        useful, left, right, conflicts, clique, certificates, rank = conflict_clique(rule)
        print(f"{name}: {useful} useful ports, {left} left and {right} right context sets, "
              f"{conflicts} incompatible pairs. A clique of {len(clique)} ports uses {certificates} word pairs. "
              f"The GF(2) rank of the compatibility matrix is {rank}.")
        print(clique)
