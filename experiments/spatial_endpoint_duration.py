"""Measure deterministic spatial recognition when only the final snapshot is public."""

from itertools import product

from corner_feedback import RULES
from cvlab.life import Rule
from four_slot_chain import EAST_REPRESENTATIVE, SEEDS, local_step, to_east, west_message
from spatial_temporal_endpoint import History, direct_endpoints


type Transfers = list[dict[int, int]]


def port_tables(rule: Rule, steps: int) -> tuple[int, int, Transfers]:
    """Build the locally feasible relation from each right history to left histories."""
    letters = tuple(product(range(4), range(6)))
    histories = [((0, west), *rest) for west in range(6) for rest in product(letters, repeat=steps - 1)]
    indices = {history: i for i, history in enumerate(histories)}
    reports = tuple((to_east(state), west_message(state & 7)) for state in range(512))
    tables: Transfers = [{} for _ in range(128)]

    def explore(remaining: int, state: int, west: History, east: History) -> None:
        if remaining == 0:
            row = tables[state // 4]
            right_index = indices[east]
            row[right_index] = row.get(right_index, 0) | (1 << indices[west])
            return

        east_out, west_out = reports[state]
        for east_in, west_in in product(range(6), range(4) if west else (0,)):
            left_history = west + ((west_in, west_out),)
            right_history = east + ((east_out, east_in),)
            after = {local_step(rule, state, drive, west_in, EAST_REPRESENTATIVE[east_in]) for drive in (0, 1)}
            for target in after:
                explore(remaining - 1, target, left_history, right_history)

    assert all(reports[seed][0] == 0 for seed in SEEDS)
    for seed in SEEDS:
        explore(steps, seed, (), ())

    right_boundary = sum(1 << i for i, history in enumerate(histories) if all(west == 0 for _, west in history))
    left_boundary = sum(1 << i for i, history in enumerate(histories) if all(east == 0 for east, _ in history))
    return left_boundary, right_boundary, tables


def members(mask: int) -> list[int]:
    result = []
    while mask:
        low_bit = mask & -mask
        result.append(low_bit.bit_length() - 1)
        mask ^= low_bit
    return result


def advance(transition: dict[int, int], candidates: list[int]) -> int:
    after = 0
    for port in candidates:
        after |= transition.get(port, 0)
    return after


def distinguishable_classes(left_boundary: int, right_boundary: int, tables: Transfers) -> tuple[int, int]:
    states = [right_boundary]
    indices = {right_boundary: 0}
    rows = []
    active = [table for table in tables if table]
    if len(active) < len(tables):
        active.append({})  # Every globally absent letter has the same successor.
    for mask in states:
        inputs = members(mask)
        successors = []
        for transition in active:
            image = advance(transition, inputs)
            if image not in indices:
                indices[image] = len(states)
                states.append(image)
            successors.append(indices[image])
        rows.append(successors)

    classes = [int(bool(mask & left_boundary)) for mask in states]
    while True:
        keys = {}
        refined = [keys.setdefault((classes[i], tuple(classes[end] for end in successors)), len(keys))
                   for i, successors in enumerate(rows)]
        if len(keys) == len(set(classes)):
            return len(states), len(keys)
        classes = refined


def check_two_tiles(rule: Rule, steps: int, left: int, right: int, tables: Transfers) -> None:
    """Compare the two-step transfer with the independent planar reference on all two-tile endpoints."""
    allowed = (((0, 1), (0, 1)),) * steps
    direct = direct_endpoints(rule, (tuple(SEEDS), tuple(SEEDS)), allowed)
    from_right = [advance(table, members(right)) for table in tables]
    transferred = {(a, b) for a, b in product(range(128), repeat=2)
                   if advance(tables[a], members(from_right[b])) & left}
    assert direct == transferred


def compare_two_step() -> None:
    left, lstart, life = port_tables(RULES[0][2], 2)
    right, rstart, high_life = port_tables(RULES[1][2], 2)
    initial = lstart, rstart
    words = {initial: ()}
    waiting = [initial]
    life_only: tuple[int, ...] | None = None
    high_life_only: tuple[int, ...] | None = None
    for a, b in waiting:
        word = words[a, b]
        if life_only is None and (a & left) and not (b & right):
            life_only = tuple(reversed(word))
        if high_life_only is None and (b & right) and not (a & left):
            high_life_only = tuple(reversed(word))
        a_candidates, b_candidates = members(a), members(b)
        for label, (lrow, rrow) in enumerate(zip(life, high_life, strict=True)):
            after = advance(lrow, a_candidates), advance(rrow, b_candidates)
            if after not in words:
                words[after] = word + (label,)
                waiting.append(after)
    print(f"Two-step comparison over {len(waiting)} paired states. Words are listed from left to right.")
    print(f"Shortest Life-only word: {life_only}; shortest HighLife-only word: {high_life_only}.")


def experiment() -> None:
    for steps in (1, 2, 3):
        for name, _, rule in RULES:
            left_boundary, right_boundary, tables = port_tables(rule, steps)
            if steps == 2:
                check_two_tiles(rule, steps, left_boundary, right_boundary, tables)
            reachable, classes = distinguishable_classes(left_boundary, right_boundary, tables)
            print(f"{name}, {steps} step(s): {sum(bool(row) for row in tables)} active symbols, "
                  f"{reachable} reachable candidate sets, {classes} behavioral classes.", flush=True)
    compare_two_step()


if __name__ == "__main__":
    experiment()
