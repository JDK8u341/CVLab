"""Check translated four-slot copies against planar updates and measure their controlled ranks."""

from collections.abc import Callable
from itertools import product

from corner_feedback import CORE, RULES, packed_outputs
from controlled_lift import closed_basis, input_tables
from cvlab.life import Rule, step
from four_slot_frontier import DRIVER, SATELLITES, physical_model
from reachable_corner import SEEDS, scan


COMMANDS = tuple(product((0, 1), repeat=2))


def placed_update(rule: Rule, stride: int) -> Callable[[tuple[int, int], tuple[int, int]], tuple[int, int]]:
    owned = tuple(tuple((x + i * stride, y) for x, y in CORE + SATELLITES) for i in range(2))
    exposed = tuple((DRIVER[0] + i * stride, DRIVER[1]) for i in range(2))
    live_sets = tuple([frozenset(point for index, point in enumerate(tile) if mask & (1 << index))
                       for mask in range(512)] for tile in owned)

    def advance(commands: tuple[int, int], states: tuple[int, int]) -> tuple[int, int]:
        active = live_sets[0][states[0]] | live_sets[1][states[1]] | frozenset(
            point for point, enabled in zip(exposed, commands, strict=True) if enabled)
        after = step(active, rule=rule)
        left, right = (sum((point in after) << i for i, point in enumerate(tile)) for tile in owned)
        return left, right

    return advance


def experiment() -> None:
    for name, _, rule in RULES:
        emit, local = physical_model(rule)
        reached, observed, local_edges = scan(SEEDS, emit, local)
        configurations = list(product(reached, repeat=2))
        index = {pair: i for i, pair in enumerate(configurations)}
        advance = placed_update(rule, stride=4)
        outputs = [emit(a) + 128 * emit(b) for a, b in configurations]
        moves = []
        for a, b in configurations:
            row = []
            for commands in COMMANDS:
                result = advance(commands, (a, b))
                assert result == (local(commands[0], a), local(commands[1], b))
                row.append(index[result])
            moves.append(row)
        _, one_basis, _ = closed_basis(packed_outputs(observed, 7), input_tables(local_edges, range(2)))
        _, two_basis, _ = closed_basis(packed_outputs(outputs, 14), input_tables(moves, range(4)))
        assert len(two_basis) == 2 * len(one_basis)
        print(f"{name}: {len(configurations)} two-tile states, {len(configurations) * len(COMMANDS)} planar updates checked, "
              f"rank {len(one_basis)} on one tile and {len(two_basis)} on two.")

        adjacent = placed_update(rule, stride=3)
        candidates = sorted(product(SEEDS, repeat=2), key=lambda state: (sum(s.bit_count() for s in state), state))
        for state, commands in product(candidates, COMMANDS):
            result = adjacent(commands, state)
            independent = (local(commands[0], state[0]), local(commands[1], state[1]))
            if result != independent:
                print(f"  Adjacent first difference: initial {state}, commands {commands}, "
                      f"planar result {result}, separated result {independent}.")
                break
        else:
            raise AssertionError("No coupling witness found.")


if __name__ == "__main__":
    experiment()
