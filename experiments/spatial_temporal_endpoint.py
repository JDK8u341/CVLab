"""Compare a hidden-history cut search with direct planar endpoint enumeration."""

from functools import cache
from itertools import product

from corner_feedback import RULES
from cvlab.life import Rule
from four_slot_chain import EAST_REPRESENTATIVE, local_step, planar_step, to_east, west_message


type Seam = tuple[int, int]
type History = tuple[Seam, ...]
type Commands = tuple[tuple[tuple[int, ...], ...], ...]


def endpoint_check(rule: Rule, seeds: tuple[tuple[int, ...], ...], allowed: Commands,
                   snapshot: tuple[int, ...]) -> tuple[bool, int]:
    steps = len(allowed)
    possible_ports = tuple(product(product(range(4), range(6)), repeat=steps))
    eastern = tuple(port for port in possible_ports if all(west == 0 for _, west in port))
    maximum = len(eastern)
    for tile in reversed(range(len(snapshot))):
        choices = tuple(time[tile] for time in allowed)

        @cache
        def fits(west: History, east: History) -> bool:
            pool = set(seeds[tile])
            for (west_in, west_out), (east_out, east_in), commands in zip(west, east, choices, strict=True):
                pool = {local_step(rule, state, drive, west_in, EAST_REPRESENTATIVE[east_in])
                        for state in pool
                        if to_east(state) == east_out and west_message(state & 7) == west_out
                        for drive in commands}
            return any(state // 4 == snapshot[tile] for state in pool)

        eastern = tuple(west for west in possible_ports if any(fits(west, east) for east in eastern))
        maximum = max(maximum, len(eastern))
        if not eastern:
            return False, maximum
    return any(all(east == 0 for east, _ in west) for west in eastern), maximum


def direct_endpoints(rule: Rule, seeds: tuple[tuple[int, ...], ...], allowed: Commands) -> set[tuple[int, ...]]:
    states = set(product(*seeds))
    for time in allowed:
        states = {planar_step(rule, state, inputs) for state in states for inputs in product(*time)}
    return {tuple(state // 4 for state in row) for row in states}


def experiment() -> None:
    seeds = ((0, 11), (0, 22), (0, 25))
    commands = (((0, 1), (0,), (1,)), ((0,), (0, 1), (0,)))
    for name, _, rule in RULES:
        endpoints = direct_endpoints(rule, seeds, commands)
        variants = set(endpoints)
        for row in endpoints:
            for i in range(len(row)):
                variants.add(row[:i] + (row[i] ^ 1,) + row[i + 1:])
        largest = 0
        for row in sorted(variants):
            accepts, width = endpoint_check(rule, seeds, commands, row)
            assert accepts == (row in endpoints), (name, row)
            largest = max(largest, width)
        print(f"{name}: compared {len(variants)} two-step queries ({len(endpoints)} accepted); "
              f"largest retained cut set {largest} of {24 ** len(commands)} typed histories.")


if __name__ == "__main__":
    experiment()
