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


def minimum_coloring(neighbors: dict[int, int], vertices: int) -> list[int]:
    # Every class lies in a component of the complement graph.
    remaining = vertices
    palette: list[int] = []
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
        def color(mask: int) -> tuple[int, ...]:
            if not mask:
                return ()
            best = tuple(1 << i for i in members(mask))
            first = mask & -mask
            choice = mask
            while choice:
                if (choice & first) and independent(choice):
                    proposal = (choice,) + color(mask ^ choice)
                    if len(proposal) < len(best):
                        best = proposal
                choice = (choice - 1) & mask
            return best

        palette.extend(sum(1 << ports[i] for i in members(choice)) for choice in color((1 << len(ports)) - 1))
    return palette


def compare_all_cuts(left: int, right: int, tables: Transfers, useful: int, palette: list[int]) -> int:
    """Compare the trimmed exact recognizer with the same coloring used at every cut."""
    encode = {port: color for color, mask in enumerate(palette) for port in members(mask)}

    def image(mask: int) -> int:
        return sum(1 << color for color in {encode[port] for port in members(mask & useful)})

    trimmed = [{port: targets & useful for port, targets in column.items() if port in encode} for column in tables]
    colored: Transfers = []
    for column in trimmed:
        grouped: dict[int, int] = {}
        for port, targets in column.items():
            key = encode[port]
            grouped[key] = grouped.get(key, 0) | image(targets)
        colored.append(grouped)

    compressed_left = image(left)
    waiting = [(right & useful, image(right))]
    seen = set(waiting)
    for exact, compressed in waiting:
        assert bool(exact & left) == bool(compressed & compressed_left)
        current, codes = members(exact), members(compressed)
        for exact_step, code_step in zip(trimmed, colored, strict=True):
            after = advance(exact_step, current), advance(code_step, codes)
            if after not in seen:
                seen.add(after)
                waiting.append(after)
    return len(waiting)


def greedy_clique(neighbors: dict[int, int], candidates: int) -> list[int]:
    clique = []
    while candidates:
        port = max(members(candidates), key=lambda p: (neighbors[p] & candidates).bit_count())
        clique.append(port)
        candidates &= neighbors[port]
    return clique


def experiment(rule: Rule) -> None:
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
    present = reachable | extends

    neighbors = dict.fromkeys(members(present), 0)
    witnesses = {}
    for left, right in product(lefts, rights):
        if left & right:
            continue
        for port in members(left):
            neighbors[port] |= right
        for port in members(right):
            neighbors[port] |= left
        for p, q in product(members(left & useful), members(right & useful)):
            witnesses.setdefault(tuple(sorted((p, q))), (left, right))

    clique = greedy_clique(neighbors, useful)
    selected = {witnesses[p, q] for p, q in product(clique, clique) if p < q}
    rank = acceptance_rank(list(lefts), list(rights))
    palette = minimum_coloring(neighbors, useful)
    replay = compare_all_cuts(left_boundary, right_boundary, tables, useful, palette)

    # Histories present on only one side share one class per side. Histories
    # occurring on neither side can use either of these two classes.
    extended = palette + [reachable & ~extends, extends & ~reachable]
    assert all(not (neighbors[port] & color) for color in extended for port in members(color))
    full_clique = greedy_clique(neighbors, present)
    assert len(full_clique) == len(extended)

    print(f"{useful.bit_count()} useful ports, {len(lefts)} left and {len(rights)} right context sets, "
          f"{len(witnesses)} incompatible pairs among useful ports. "
          f"A clique of {len(clique)} useful ports uses {len(selected)} word pairs. "
          f"The induced graph needs {len(palette)} colors. The GF(2) compatibility rank is {rank}.")
    print(clique)
    print(f"Using one coloring at every cut preserves the trimmed language across {replay} paired sets.")
    print(f"Across all raw ports, a {len(extended)}-coloring and a {len(full_clique)}-port clique agree.")


if __name__ == "__main__":
    for name, _, rule in RULES:
        print(name)
        experiment(rule)
