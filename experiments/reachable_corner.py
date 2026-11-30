"""Search a driven corner network from sparse seeds and certify the reachable minimum."""

import argparse
from collections.abc import Callable, Iterable

from corner_feedback import CORE, EDGE, RULES, SIDES, emit_data, emit_refinements, packed_outputs, patch_tables, refinements
from controlled_lift import closed_basis, input_tables, lean_list
from cvlab.life import Rule, local_rule, step


type ReachableGraph = tuple[list[int], list[int], list[list[int]]]


SEEDS = [s for s in range(64) if s.bit_count() <= 3]
COMMANDS = (0, 1)
FAR = (3, 3)
NEAR = (2, 3)


def scan(seeds: Iterable[int], emit: Callable[[int], int], advance: Callable[[int, int], int]) -> ReachableGraph:
    states = list(dict.fromkeys(seeds))
    index = {state: i for i, state in enumerate(states)}
    outputs = []
    rows = []
    while len(rows) < len(states):
        state = states[len(rows)]
        outputs.append(emit(state))
        successors = []
        for u in COMMANDS:
            next_state = advance(u, state)
            if next_state not in index:
                index[next_state] = len(states)
                states.append(next_state)
            successors.append(index[next_state])
        rows.append(successors)
    return states, outputs, rows


def physical_model(rule: Rule, driver: tuple[int, int]) -> tuple[Callable[[int], int], Callable[[int, int], int]]:
    cells = CORE + SIDES
    observed_bits = [cells.index(p) for p in EDGE + SIDES]
    drivers = (frozenset(), frozenset({driver}))

    def emit(s: int) -> int:
        return sum(((s >> position) & 1) << i for i, position in enumerate(observed_bits))

    def advance(u: int, s: int) -> int:
        cells_alive = frozenset(p for i, p in enumerate(cells) if s & (1 << i))
        after = step(cells_alive | drivers[u], rule=rule)
        return sum(1 << i for i, p in enumerate(cells) if p in after)

    return emit, advance


def local_model(rule: Rule) -> tuple[list[int], Callable[[int], int], Callable[[int], int], Callable[[int, int], int]]:
    core_out, core_steps = patch_tables(CORE, SIDES, EDGE, rule)
    code = refinements(core_out, core_steps)[-1]
    reps = [code.index(i) for i in range(max(code) + 1)]
    width = len(reps)

    def encode(s: int) -> int:
        sides, core = divmod(s, 64)
        return code[core] + width * sides

    def emit(s: int) -> int:
        sides, core = divmod(s, width)
        return core_out[reps[core]] + 8 * sides

    def advance(u: int, s: int) -> int:
        sides, core = divmod(s, width)
        right, top = (sides & 1), (sides >> 1)
        face = core_out[reps[core]]
        corner = face >> 2
        new_right = rule(bool(right), ((face >> 1) & 1) + corner + top + u)
        new_top = rule(bool(top), (face & 1) + corner + right)
        return code[core_steps[reps[core]][sides]] + width * (new_right + 2 * new_top)

    return reps, encode, emit, advance


def compare(rule: Rule) -> tuple[ReachableGraph, ReachableGraph, list[int], list[int]]:
    representatives, encode, emit_local, advance_local = local_model(rule)
    raw = scan(SEEDS, *physical_model(rule, FAR))
    small = scan(map(encode, SEEDS), emit_local, advance_local)
    raw_states, raw_output, raw_steps = raw
    local_states, local_output, local_steps = small
    lookup = {state: index for index, state in enumerate(local_states)}
    mapping = [lookup[encode(s)] for s in raw_states]
    assert set(mapping) == set(range(len(local_states)))
    assert all(raw_output[i] == local_output[code] and [mapping[t] for t in raw_steps[i]] == local_steps[code]
               for i, code in enumerate(mapping))
    return raw, small, representatives, mapping


def wire_tables(raw: ReachableGraph, check_cycle: bool = False) -> ReachableGraph:
    states, _, edges = raw
    parts = [frozenset(i for i, out in enumerate(raw[1]) if out // 8 == value) for value in range(4)]

    def read(previous: frozenset[int] | None, value: int) -> frozenset[int]:
        if previous is None:
            return parts[value]
        return frozenset(t for i in previous for t in edges[i] if t in parts[value])

    if check_cycle:
        full = read(read(read(read(None, 0), 1), 0), 0)
        tail = read(read(read(None, 1), 0), 0)
        assert {states[i] for i in full} == {0}
        assert {states[i] for i in tail} == {0, 54}
        assert read(full, 0) == full and read(tail, 0) == tail
        assert not read(full, 1) and {states[i] for i in read(tail, 1)} == {118}

    subsets: list[frozenset[int] | None] = [None]
    index = {None: 0}
    outputs = []
    transitions = []
    while len(transitions) < len(subsets):
        subset = subsets[len(transitions)]
        outputs.append(int(subset is None or bool(subset)))
        row = []
        for symbol in range(4):
            successor = read(subset, symbol)
            if successor not in index:
                index[successor] = len(subsets)
                subsets.append(successor)
            row.append(index[successor])
        transitions.append(row)
    masks = [(1 << len(states)) if subset is None else sum(1 << state for state in subset) for subset in subsets]
    return masks, outputs, transitions


def lean_states(name: str, values: list[int], states: int) -> None:
    print(f"def {name} : List (Fin {states}) := [")
    print(",\n".join("  " + ", ".join(map(str, values[i:i + 16])) for i in range(0, len(values), 16)))
    print("]\n")


def emit_minimum(outputs: list[int], steps: list[list[int]], machine: str,
                 alphabet: tuple[int, ...] = COMMANDS, output_count: int = 32) -> int:
    n = len(outputs)
    print(f"private def table : Tables {n} {len(alphabet)} {output_count} where")
    print("  emissions := #" + lean_list(outputs))
    print("  transitions := #[")
    print(",\n".join("    #" + lean_list(row) for row in input_tables(steps, alphabet)))
    print("  ]\n")
    print(f"private theorem table_checked : table.machine = {machine} :=")
    print("  table.machine_eq _ (by decide +kernel) (by decide +kernel)\n")
    levels = refinements(outputs, steps)
    emit_refinements(levels, n, machine)
    return max(levels[-1]) + 1


def emit_near(name: str, rule_name: str, rule: Rule) -> None:
    states, outputs, steps = scan(SEEDS, *physical_model(rule, NEAR))
    print(f"\nnamespace {name}AdjacentDriver\nopen BoundaryMachine\n")
    print(f"def source := drivenCorner {rule_name} (2,3)\n")
    lean_states("states", states, 256)
    print("theorem search : source.reachableStates drivenSeeds = states := by decide +kernel")
    print("def indexed := source.restrictClosed states (source.reachable_list_closed _ _ search)\n")
    emit_minimum(outputs, steps, "indexed")
    print(f"end {name}AdjacentDriver")


def certificate() -> None:
    raw, small, representatives, mapping = compare(local_rule)
    raw_states, _, _ = raw
    local_states, outputs, steps = small
    n, p = len(raw_states), len(local_states)
    print("/- Generated by experiments/reachable_corner.py --lean. -/")
    print("import CVLab.DrivenCorner\n\nnamespace CVLab.CornerReachable\nopen BoundaryMachine\n")
    print("set_option maxRecDepth 50000\nset_option maxHeartbeats 24000000\nset_option Elab.async false\n")
    emit_data("localRepresentatives", representatives, "(Fin 64)")
    print("def productModel := drivenProduct life (tableCode localRepresentatives)")
    print("def rawModel := drivenCorner life (3,3)\n")
    lean_states("rawStates", raw_states, 256)
    lean_states("productStates", local_states, 184)
    print("theorem raw_search : rawModel.reachableStates drivenSeeds = rawStates := by decide +kernel")
    print("theorem product_search : productModel.reachableStates (drivenSeeds.map cornerLocalCode) = productStates := by decide +kernel\n")
    print("def rawIndexed := rawModel.restrictClosed rawStates (rawModel.reachable_list_closed _ _ raw_search)")
    print("def productIndexed := productModel.restrictClosed productStates (productModel.reachable_list_closed _ _ product_search)\n")
    size = emit_minimum(outputs, steps, "productIndexed")
    emit_data("rawToProduct", mapping, f"(Fin {p})")
    emit_data("productToRaw", [mapping.index(i) for i in range(p)], f"(Fin {n})")
    print(f"private def projectIndex : Fin {n} → Fin {p} := tableCode rawToProduct")
    print(f"private def recallIndex : Fin {p} → Fin {n} := tableCode productToRaw\n")
    print(f"theorem transport_checked : ∀ i : Fin {n},")
    print("    productStates[(projectIndex i).val]'(projectIndex i).isLt = cornerLocalCode rawStates[i] ∧")
    print("    productIndexed.emit (projectIndex i) = rawIndexed.emit i ∧")
    print("    ∀ u, productIndexed.advance u (projectIndex i) = projectIndex (rawIndexed.advance u i) :=")
    print("  by decide +kernel\n")
    print("def restrictedProductEncoding : rawIndexed.Encoding productIndexed where")
    print("  encode := projectIndex")
    print("  emit_preserved i := (transport_checked i).2.1")
    print("  advance_preserved u i := (transport_checked i).2.2 u\n")
    print(f"def rawMinimum : rawIndexed.FiniteBehavior {size} :=")
    print("  restrictedProductEncoding.pullbackBehavior recallIndex (by decide +kernel) behavior\n")
    print("end CVLab.CornerReachable")
    print("\nnamespace CVLab")
    for name, rule_name, rule in RULES:
        emit_near(name, rule_name, rule)
    print("\nend CVLab")


def experiment() -> None:
    for name, _, rule in RULES:
        raw, small, _, _ = compare(rule)
        states, out, edges = small
        rank = len(closed_basis(packed_outputs(out, 5), input_tables(edges, COMMANDS))[-1])
        levels = [len(set(level)) for level in refinements(out, edges)]
        print(f"{name}: {len(SEEDS)} seeds, full table 512 edges, raw reachable {2 * len(raw[0])} edges, "
              f"local quotient reachable {2 * len(states)} edges; behavior {levels}, rank {rank}.")
        other = scan(SEEDS, *physical_model(rule, NEAR))
        print(f"{name} with the driver at {NEAR}: {len(other[0])} reachable states, "
              f"behavior {[len(set(level)) for level in refinements(other[1], other[2])]}.")
        for driver, graph in ((FAR, raw), (NEAR, other)):
            candidates, reports, moves = wire_tables(graph, check_cycle=(driver == FAR))
            classes = [len(set(level)) for level in refinements(reports, moves)]
            print(f"{name} wire factors at {driver}: {len(candidates)} subset states, acceptance classes {classes}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="generate the reachable graph and minimum certificate")
    if parser.parse_args().lean:
        certificate()
    else:
        experiment()
