"""Refine a two-face Life interface and compare it with the closed three-slot network."""

import argparse
from itertools import product

from controlled_boundary import labels
from controlled_lift import closed_basis, input_tables, lean_list
from cvlab.life import Pattern, Rule, highlife_rule, local_rule, step
from two_row_lift import render_basis, render_numbers


CORE = tuple(product(range(2), range(3)))
SIDES = ((2, 2), (1, 3))
EDGE = ((0, 2), (1, 1), (1, 2))
SIDE_INLETS = (((1, 1), (1, 2), (1, 3)), ((0, 2), (1, 2), (2, 2)))
RULES = (("Life", "life", local_rule), ("HighLife", "highLife", highlife_rule))


def masks(sites: tuple[tuple[int, int], ...]) -> list[Pattern]:
    return [frozenset(p for i, p in enumerate(sites) if state & (1 << i))
            for state in range(1 << len(sites))]


def patch_tables(cells: tuple[tuple[int, int], ...], inlet: tuple[tuple[int, int], ...],
                 outlet: tuple[tuple[int, int], ...], rule: Rule) -> tuple[list[int], list[list[int]]]:
    states = masks(cells)
    inputs = masks(inlet)
    owned = frozenset(cells)
    codes = {state: name for name, state in enumerate(states)}
    emissions = [sum(1 << i for i, p in enumerate(outlet) if p in state) for state in states]
    transitions = [[codes[step(state | command, rule=rule) & owned] for command in inputs]
                   for state in states]
    return emissions, transitions


def refinements(emissions: list[int], transitions: list[list[int]]) -> list[list[int]]:
    levels = [labels(emissions)]
    while True:
        previous = levels[-1]
        refined = labels((out, tuple(previous[s] for s in successors))
                         for out, successors in zip(emissions, transitions))
        if previous == refined:
            return levels
        levels.append(refined)


def check_closed_wiring(rule: Rule, core_out: list[int], core_steps: list[list[int]],
                        closed_out: list[int], closed_steps: list[list[int]]) -> None:
    side_steps = [patch_tables((site,), inlet, (site,), rule)[1]
                  for site, inlet in zip(SIDES, SIDE_INLETS)]
    core_states = len(core_out)
    for state, (out, successors) in enumerate(zip(closed_out, closed_steps)):
        control, core = divmod(state, core_states)
        side_states = [(control >> i) & 1 for i in range(len(SIDES))]
        assert out == core_out[core] + (control << len(EDGE))
        reads = dict(zip(EDGE, ((core_out[core] >> i) & 1 for i in range(len(EDGE)))))
        reads.update(zip(SIDES, side_states))
        after = core_steps[core][control]
        for i, (s, inlet, steps) in enumerate(zip(side_states, SIDE_INLETS, side_steps)):
            incoming = sum(reads[p] << j for j, p in enumerate(inlet))
            after += core_states * (steps[s][incoming] << i)
        assert [after] == successors


def packed_outputs(emissions: list[int], bits: int) -> list[int]:
    return [sum(1 << state for state, out in enumerate(emissions) if out & (1 << bit))
            for bit in range(bits)]


def emit_data(name: str, values: list[int], kind: str) -> None:
    print(f"private def {name} : Array {kind} := #[")
    print(",\n".join("  " + ", ".join(map(str, values[i:i + 16])) for i in range(0, len(values), 16)))
    print("]")


def emit_refinements(levels: list[list[int]], state_count: int, physical: str) -> None:
    for depth, level in enumerate(levels):
        size = max(level) + 1
        emit_data(f"level{depth}", level, f"(Fin {size})")
        emit_data(f"reps{depth}", [level.index(code) for code in range(size)], f"(Fin {state_count})")
        print(f"def code{depth} : Fin {state_count} → Fin {size} := tableCode level{depth}")
        print(f"private def rep{depth} : Fin {size} → Fin {state_count} := tableCode reps{depth}")
        print(f"private theorem covers{depth} : ∀ i, code{depth} (rep{depth} i) = i := by decide +kernel")
        print(f"private theorem depth{depth} (a b : Fin {state_count}) :")
        print(f"    code{depth} a = code{depth} b ↔ table.machine.SameUpTo {depth} a b := by")
        if depth == 0:
            print(f"  exact classes_of_keys table.machine.emit code0 rep0 (by decide +kernel) (by decide +kernel) a b")
        else:
            print(f"  apply table.machine.refine_exact {depth - 1} depth{depth - 1} ?_ a b")
            print(f"  exact classes_of_keys (table.machine.refinementKey code{depth - 1}) code{depth} rep{depth}")
            print("    (by decide +kernel) (by decide +kernel)")
        print(f"theorem horizon{depth} : ∃ code : Fin {state_count} → Fin {size},")
        print("    (∀ i, ∃ state, code state = i) ∧")
        print(f"    (∀ a b, code a = code b ↔ ({physical}).SameUpTo {depth} a b) := by")
        print("  rw [← table_checked]")
        print(f"  exact ⟨code{depth}, fun i => ⟨rep{depth} i, covers{depth} i⟩, depth{depth}⟩\n")

    depth = len(levels) - 1
    size = max(levels[-1]) + 1
    print(f"private def reduced : table.machine.FiniteBehavior {size} :=")
    print(f"  finiteBehaviorOfStable table.machine code{depth} rep{depth} covers{depth} {depth} depth{depth}")
    print("    (by decide +kernel)\n")
    print(f"def behavior : ({physical}).FiniteBehavior {size} := by")
    print("  rw [← table_checked]\n  exact reduced\n")
    print(f"theorem exact_code (a b : Fin {state_count}) : code{depth} a = code{depth} b ↔ ({physical}).Equivalent a b := by")
    print("  rw [← table_checked]\n  exact reduced.exactClass a b\n")


def emit_rank(emissions: list[int], transition_rows: list[list[int]], physical: str) -> None:
    seeds = packed_outputs(emissions, 3)
    words, generators, basis = closed_basis(seeds, transition_rows)
    print("private def words : List (Fin 3 × List (Fin 4)) := [")
    print(",\n".join(f"  ({bit}, {lean_list(commands)})" for bit, commands in words))
    print("]")
    render_numbers("generators", generators)
    render_basis("basis", basis)
    print("private def wordTable : WordTables where")
    print("  seeds := #[" + ", ".join(hex(row) for row in seeds) + "]")
    print("  transitions := table.transitions.map (fun row => row.map Fin.val)\n")
    print(f"theorem rank : ∃ basis, ControlledObservationBasis table.machine cornerBit basis {len(basis)} := by")
    print("  have valid : wordTable.Matches table.machine cornerBit := by unfold WordTables.Matches; decide +kernel")
    print("  refine ⟨basis, controlled_basis_of_verified (words := words) (generators := generators)")
    print("    valid ?_ (by decide) ?_ ?_⟩")
    print("  all_goals decide +kernel\n")
    print(f"theorem physical_rank : ∃ basis, ControlledObservationBasis ({physical}) cornerBit basis {len(basis)} := by")
    print("  rw [← table_checked]\n  exact rank\n")


def certificate(name: str, physical: str, cells: tuple[tuple[int, int], ...],
                inputs: tuple[tuple[int, int], ...], outputs: tuple[tuple[int, int], ...], rule: Rule) -> None:
    emissions, transitions = patch_tables(cells, inputs, outputs, rule)
    transition_rows = input_tables(transitions, range(1 << len(inputs)))
    print(f"namespace {name}\n")
    print(f"private def table : Tables {len(emissions)} {len(transition_rows)} {1 << len(outputs)} where")
    print("  emissions := #[" + ", ".join(map(str, emissions)) + "]")
    print("  transitions := #[")
    print(",\n".join("    #" + lean_list(row) for row in transition_rows))
    print("  ]\n")
    print(f"private theorem table_checked : table.machine = {physical} :=")
    print("  table.machine_eq _ (by decide +kernel) (by decide +kernel)\n")
    emit_refinements(refinements(emissions, transitions), len(emissions), physical)
    if inputs:
        emit_rank(emissions, transition_rows, physical)
    print(f"end {name}\n")


def emit_lean(mode: str) -> None:
    print(f"/- Generated by experiments/corner_feedback.py --lean {mode}. -/")
    print("import CVLab.CornerFeedback")
    if mode == "open":
        print("import CVLab.ControlledRank")
    print("\nnamespace CVLab\nopen BoundaryMachine\n")
    print("set_option maxRecDepth 60000\nset_option maxHeartbeats 24000000\nset_option Elab.async false\n")
    if mode == "open":
        print("def cornerBit (index : Fin 3) (output : Fin 8) : Bool := output.val.testBit index.val\n")
    for name, physical, rule in RULES:
        if mode == "open":
            certificate(f"{name}CornerOpen", f"openCorner {physical}", CORE, SIDES, EDGE, rule)
        else:
            certificate(f"{name}CornerClosed", f"closedCorner {physical}", CORE + SIDES, (), EDGE + SIDES, rule)
    print("end CVLab")


def experiment() -> None:
    open_codes = []
    closed_codes = []
    for name, _, rule in RULES:
        emissions, transitions = patch_tables(CORE, SIDES, EDGE, rule)
        opened = refinements(emissions, transitions)
        rank = len(closed_basis(packed_outputs(emissions, 3), input_tables(transitions, range(4)))[-1])
        closed_emissions, closed_steps = patch_tables(CORE + SIDES, (), EDGE + SIDES, rule)
        check_closed_wiring(rule, emissions, transitions, closed_emissions, closed_steps)
        closed = refinements(closed_emissions, closed_steps)
        closed_rank = len(closed_basis(packed_outputs(closed_emissions, 5), input_tables(closed_steps, [0]))[-1])
        paired = {(opened[-1][state % 64], state // 64) for state in range(len(closed_emissions))}
        assert len(paired) == 184
        open_codes.append(opened[-1])
        closed_codes.append(closed[-1])
        print(f"{name}: open {[len(set(level)) for level in opened]}, rank {rank}; "
              f"closed {[len(set(level)) for level in closed]}, rank {closed_rank}; "
              f"{len(paired)} classes in the product of local quotients.")
    assert open_codes[0] == open_codes[1] and closed_codes[0] == closed_codes[1]

    for width, height in ((2, 2), (2, 4), (2, 5), (3, 3), (3, 4)):
        core = tuple(product(range(width), range(height)))
        sides = ((width, height - 1), (width - 1, height))
        edge = ((width - 2, height - 1), (width - 1, height - 2), (width - 1, height - 1))
        for name, _, rule in RULES:
            opened = refinements(*patch_tables(core, sides, edge, rule))
            observed, steps = patch_tables(core + sides, (), edge + sides, rule)
            closed = refinements(observed, steps)
            print(f"{width} × {height} {name}: open {len(set(opened[-1]))} at depth {len(opened)-1}, "
                  f"closed {len(set(closed[-1]))} at depth {len(closed)-1}.")
            if (width, height) == (2, 4):
                after_a, after_b = (steps[steps[s][0]][0] for s in (430, 447))
                if rule is local_rule:
                    assert after_a == after_b and closed[-1][430] == closed[-1][447]
                else:
                    assert observed[after_a] != observed[after_b]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", choices=("open", "closed"), help="generate the selected Lean certificates")
    args = parser.parse_args()
    if args.lean:
        emit_lean(args.lean)
    else:
        experiment()
