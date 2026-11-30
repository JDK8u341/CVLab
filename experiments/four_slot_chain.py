"""Compare compressed chain messages with direct Life and HighLife planar updates."""

from functools import lru_cache
from itertools import product

from corner_feedback import CORE, RULES
from cvlab.life import Rule, step
from four_slot_frontier import DRIVER, SATELLITES, physical_model
from reachable_corner import SEEDS


CELLS = CORE + SATELLITES
WEST = ((-1, 1), (-1, 2))
EAST = ((3, 0), (3, 1), (3, 2))
EAST_REPRESENTATIVE = (0, 1, 2, 3, 6, 7)


def population(sites: tuple[tuple[int, int], ...], state: int) -> frozenset[tuple[int, int]]:
    return frozenset(site for i, site in enumerate(sites) if state & (1 << i))


def encode(sites: tuple[tuple[int, int], ...], cells: frozenset[tuple[int, int]]) -> int:
    return sum((site in cells) << i for i, site in enumerate(sites))


def to_east(state: int) -> int:
    return (state >> 8 & 1) + 2 * (state >> 6 & 1)


def west_message(raw: int) -> int:
    return (raw & 1) + 2 * ((raw >> 1 & 1) + (raw >> 2 & 1))


@lru_cache(maxsize=None)
def local_step(rule: Rule, state: int, command: int, west: int, east: int) -> int:
    alive = population(CELLS, state) | population(WEST, west) | population(EAST, east)
    if command:
        alive |= {DRIVER}
    return encode(CELLS, step(alive, rule=rule))


def chain_step(rule: Rule, states: tuple[int, ...], commands: tuple[int, ...]) -> tuple[int, ...]:
    left = (0,) + states[:-1]
    right = states[1:] + (0,)
    return tuple(local_step(rule, s, u, to_east(a), EAST_REPRESENTATIVE[west_message(b & 7)])
                 for s, u, a, b in zip(states, commands, left, right, strict=True))


def planar_step(rule: Rule, states: tuple[int, ...], commands: tuple[int, ...]) -> tuple[int, ...]:
    owned = tuple(tuple((x + 3 * i, y) for x, y in CELLS) for i in range(len(states)))
    alive = frozenset(point for tile, state in zip(owned, states, strict=True) for point in population(tile, state))
    alive |= {(DRIVER[0] + 3 * i, DRIVER[1]) for i, command in enumerate(commands) if command}
    after = step(alive, rule=rule)
    return tuple(encode(tile, after) for tile in owned)


def observed_history(rule: Rule, initial: tuple[int, ...], commands: tuple[tuple[int, ...], ...]
                     ) -> tuple[tuple[int, ...], ...]:
    states = initial
    observed = [tuple(s // 4 for s in states)]
    for command in commands:
        states = planar_step(rule, states, command)
        observed.append(tuple(s // 4 for s in states))
    return tuple(observed)


def spatial_history_check(rule: Rule, commands: tuple[tuple[int | None, ...], ...],
                          observed: tuple[tuple[int, ...], ...]) -> bool:
    """Decide histories from sparse seeds using a backward pass over pairs of time columns."""
    tiles = len(observed[0])
    times = len(observed)
    all_columns = tuple(product(range(4), repeat=times))
    suffixes = all_columns
    for tile in reversed(range(tiles)):
        left = tuple(to_east(4 * line[tile - 1]) if tile else 0 for line in observed[:-1])
        right = tuple(4 * line[tile + 1] if tile + 1 < tiles else 0 for line in observed[:-1])

        def feasible(column: tuple[int, ...], after: tuple[int, ...]) -> bool:
            current = tuple(4 * line[tile] + bit for line, bit in zip(observed, column, strict=True))
            if current[0] not in SEEDS:
                return False
            for t in range(times - 1):
                raw = (right[t] + after[t]) & 7 if tile + 1 < tiles else 0
                command = commands[t][tile]
                drives = (0, 1) if command is None else (command,)
                if not any(local_step(rule, current[t], u, left[t], raw) == current[t + 1] for u in drives):
                    return False
            return True

        suffixes = tuple(column for column in all_columns if any(feasible(column, after) for after in suffixes))
        if not suffixes:
            return False
    return bool(suffixes)


def check_histories(rule: Rule) -> None:
    comparisons = 0
    for initial in ((0, 7), (48, 49), (0, 7, 16), (48, 49, 50)):
        size = len(initial)
        commands = ((0,) * size, tuple(i % 2 for i in range(size)))
        observed = observed_history(rule, initial, commands)
        seeds = [tuple(seed for seed in SEEDS if seed // 4 == visible) for visible in observed[0]]
        legal = {observed_history(rule, seed, commands) for seed in product(*seeds)}
        examples = set(legal)
        for time in (1, 2):
            for tile in range(size):
                for bit in (0, 4, 6):
                    variant = [list(row) for row in observed]
                    variant[time][tile] ^= 1 << bit
                    examples.add(tuple(map(tuple, variant)))
        for sample in examples:
            assert spatial_history_check(rule, commands, sample) == (sample in legal)
        comparisons += len(examples)
    twelve = (0, 7, 16) * 4
    commands = ((0,) * len(twelve),) * 2
    assert spatial_history_check(rule, commands, observed_history(rule, twelve, commands))
    drive_witness = observed_history(rule, (36, 0), ((1, 0),))
    variants = tuple(product(*(tuple(seed for seed in SEEDS if seed // 4 == v) for v in drive_witness[0])))
    quiet = {observed_history(rule, seed, ((0, 0),)) for seed in variants}
    unrestricted = quiet | {observed_history(rule, seed, ((1, 0),)) for seed in variants}
    assert drive_witness in unrestricted and drive_witness not in quiet
    for history in unrestricted:
        assert spatial_history_check(rule, ((None, 0),), history)
        assert spatial_history_check(rule, ((0, 0),), history) == (history in quiet)
    print(f"  {comparisons} fixed-drive histories compared with exhaustive starts, "
          "plus a 12-tile history and a drive-hidden example.")


def reachable_two_tiles(rule: Rule) -> tuple[list[tuple[int, int]], list[tuple[int, ...]]]:
    states = list(product(SEEDS, repeat=2))
    indices = {state: i for i, state in enumerate(states)}
    commands = tuple(product(range(2), repeat=2))
    successors = []
    for state in states:
        row = []
        for command in commands:
            target = chain_step(rule, state, command)
            if target not in indices:
                indices[target] = len(states)
                states.append(target)
            row.append(indices[target])
        successors.append(tuple(dict.fromkeys(row)))
    return states, successors


def reach_two_tiles(rule: Rule) -> None:
    states, _ = reachable_two_tiles(rule)
    observations: dict[tuple[int, int], int] = {}
    for a, b in states:
        visible = a // 4, b // 4
        observations[visible] = observations.get(visible, 0) + 1
    print(f"  Two adjacent tiles reach {len(states)} states with {len(observations)} distinct snapshots. "
          f"The largest snapshot class has {max(observations.values())} states.")


def experiment() -> None:
    probes = (0, 7, 16, 48, 64, 128, 256, 384, 511)
    for name, _, rule in RULES:
        for state, command, west, raw in product(range(512), range(2), range(4), range(8)):
            representative = EAST_REPRESENTATIVE[west_message(raw)]
            assert local_step(rule, state, command, west, raw) == local_step(rule, state, command, west, representative)
        east_responses = [local_step(rule, 3, 0, a, 0) for a in range(4)]
        west_responses = [(local_step(rule, 16, 0, 0, a), local_step(rule, 48, 0, 0, a))
                          for a in EAST_REPRESENTATIVE]
        assert len(set(east_responses)) == 4 and len(set(west_responses)) == 6
        print(f"{name}: checked 32768 local inputs, with 4 eastward and 6 westward response classes.", flush=True)
        for copies in (2, 3):
            for states, commands in product(product(probes, repeat=copies), product(range(2), repeat=copies)):
                assert chain_step(rule, states, commands) == planar_step(rule, states, commands)
            print(f"  {copies} tiles: {(2 * len(probes)) ** copies} updates agree with the plane.", flush=True)
        emit, _ = physical_model(rule)
        for seams in range(1, 6):
            commands = (0,) * (seams + 1)
            signals = set()
            for words in product(range(4), repeat=seams):
                states = (48,) + tuple(48 + word for word in words)
                assert all(emit(s) == emit(48) for s in states)
                signals.add(tuple(map(to_east, chain_step(rule, states, commands)[:-1])))
            assert len(signals) == 4 ** seams
            print(f"  {seams} seams: one public snapshot, {len(signals)} different next seam observations.")
        check_histories(rule)
        reach_two_tiles(rule)
    local_step.cache_clear()


if __name__ == "__main__":
    experiment()
