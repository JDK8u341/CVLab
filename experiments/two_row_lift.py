"""Measure full and joint-column observation ranks of height-two dead boards."""

import argparse
from itertools import combinations

from controlled_boundary import strip_tables
from cvlab.life import Rule, highlife_rule, local_rule


def insert(basis: dict[int, tuple[int, int]], row: int, witness: int) -> None:
    while row:
        pivot = row.bit_length() - 1
        if pivot not in basis:
            basis[pivot] = (row, witness)
            return
        earlier, proof = basis[pivot]
        row ^= earlier
        witness ^= proof


def basis_of(rows: list[int]) -> dict[int, tuple[int, int]]:
    basis: dict[int, tuple[int, int]] = {}
    for i, row in enumerate(rows):
        insert(basis, row, 1 << i)
    return basis


def project(row: int, width: int, blocks: list[int]) -> int:
    size = 1 << (2 * width)
    bits = [(row >> state) & 1 for state in range(size)]
    for block in blocks:
        bits = [value ^ bits[state & ~block] for state, value in enumerate(bits)]
    return sum(value << state for state, value in enumerate(bits))


def project_family(row: int, width: int, columns: list[int], order: int) -> int:
    states = 1 << (2 * width)
    return sum(project(row, width, list(tested)) << (index * states)
               for index, tested in enumerate(combinations(columns, order)))


def degree_ranks(rows: list[int], width: int, columns: list[int], dimension: int) -> list[int]:
    images = [dimension]
    for count in range(1, width + 1):
        images.append(len(basis_of([project_family(row, width, columns, count) for row in rows])))
    images.append(0)
    return [previous - current for previous, current in zip(images, images[1:])]


def orbit_rows(width: int, rule: Rule) -> tuple[list[list[int]], int]:
    _, successors = strip_tables(width, 2, rule)
    states = list(range(len(successors)))
    levels: list[list[int]] = []
    basis: dict[int, tuple[int, int]] = {}
    while True:
        rows = [sum(1 << i for i, state in enumerate(states) if state & (1 << bit))
                for bit in range(2 * width)]
        before = len(basis)
        for index, row in enumerate(rows, start=len(levels) * len(rows)):
            insert(basis, row, 1 << index)
        levels.append(rows)
        if before == len(basis):
            return levels, len(basis)
        states = [successors[state][0] for state in states]


def reflect_column_rank(levels: list[list[int]], width: int) -> list[int]:
    size = 1 << (2 * width)
    reflected = [
        [state ^ ((1 << column) | (1 << (column + width)))
         if ((state >> column) ^ (state >> (column + width))) & 1 else state
         for state in range(size)]
        for column in range(width)
    ]
    ranks = []
    for column, permutation in enumerate(reflected):
        indicators = []
        for level in levels:
            indicator = level[column] ^ level[column + width]
            if indicators:
                assert indicator & ~indicators[-1] == 0
            indicators.append(indicator)
            for bit, row in enumerate(level):
                swapped = sum(((row >> target) & 1) << state for state, target in enumerate(permutation))
                assert row ^ swapped == (indicator if bit % width == column else 0)
        rank = len(basis_of(indicators))
        assert rank == len(set(indicators) - {0})
        ranks.append(rank)
    return ranks


def render_numbers(name: str, numbers: list[int]) -> None:
    print(f"private def {name} : List Nat := [")
    print(",\n".join("  " + ", ".join(hex(number) for number in numbers[i:i + 4])
                     for i in range(0, len(numbers), 4)))
    print("]\n")


def render_basis(name: str, basis: dict[int, tuple[int, int]]) -> None:
    print(f"private def {name} : List PivotRow := [")
    print(",\n".join(f"  ⟨{p}, {value:#x}, {witness:#x}⟩"
                     for p, (value, witness) in sorted(basis.items(), reverse=True)))
    print("]\n")


def nonlinear_separator(rows: list[int], successors: list[int]) -> tuple[int, int, int, int, int]:
    signatures = [sum(((row >> state) & 1) << i for i, row in enumerate(rows))
                  for state in range(len(successors))]
    for target in sorted(set(successors) - {0}):
        pairs: dict[tuple[int, bool], tuple[int, int]] = {}
        for a, b in combinations(range(len(successors)), 2):
            parity = signatures[a] ^ signatures[b]
            detected = (successors[a] == target) ^ (successors[b] == target)
            if (parity, not detected) in pairs:
                c, d = pairs[parity, not detected]
                return target, c, d, a, b
            pairs[parity, detected] = a, b
    raise ValueError("no four-point separator")


def render_certificate() -> None:
    width = 3
    levels, _ = orbit_rows(width, local_rule)
    horizon = len(levels) - 2
    early = [row for level in levels[:-1] for row in level]
    columns = [(1 << i) | (1 << (width + i)) for i in range(width)]
    projected = [project(row, width, columns) for row in early]
    pairs = [project_family(row, width, columns, 2) for row in early]
    ordinary_basis, projected_basis = basis_of(early), basis_of(projected)
    pair_basis = basis_of(pairs)
    print("/- Generated by experiments/two_row_lift.py --lean. -/")
    print("import CVLab.TwoRowDegree\n\nnamespace CVLab.TwoByThreeClosed\n")
    print("set_option maxRecDepth 60000\nset_option maxHeartbeats 14000000\nset_option Elab.async false\n")
    for time, level in enumerate(levels):
        render_numbers(f"level{time}", level)
        print(f"private theorem level{time}_checked : packedTwoRowLevel life 3 {time} = level{time} := by")
        print("  decide +kernel\n")
    print("private def rows : List Nat := " + " ++ ".join(f"level{t}" for t in range(horizon + 1)) + "\n")
    render_numbers("projected", projected)
    render_numbers("pairProjected", pairs)
    render_basis("basis", ordinary_basis)
    render_basis("jointBasis", projected_basis)
    render_basis("pairBasis", pair_basis)
    print(f"private theorem early_rows : packedTwoRowRows life 3 {horizon} = rows := by")
    for time in reversed(range(horizon)):
        print(f"  rw [packedTwoRowRows_succ life 3 {time}, level{time + 1}_checked]")
    print("  simp only [packedTwoRowRows_zero, level0_checked, rows, List.append_assoc]\n")
    print(f"private theorem early : verifyBasis 64 (packedTwoRowRows life 3 {horizon}) basis = true := by")
    print("  rw [early_rows]\n  decide +kernel\n")
    print(f"private theorem late : verifyBasis 64 (packedTwoRowRows life 3 {horizon + 1}) basis = true := by")
    print(f"  rw [packedTwoRowRows_succ life 3 {horizon}, early_rows, level{horizon + 1}_checked]\n  decide +kernel\n")
    print(f"theorem full_basis : ∃ basis, TruthBasis (OrbitSpan (packedTwoRowStep life 3) packedTwoRowCoord) basis {len(ordinary_basis)} := by")
    print("  exact ⟨basis, truth_basis_of_verified (by decide) early (packedTwoRowRows_plateau early late)⟩\n")
    _, next_states = strip_tables(width, 2, local_rule)
    target, a, b, c, d = nonlinear_separator(early, [states[0] for states in next_states])
    print("/-- The indicated next-board readout has a four-point separator from the full linear orbit. -/")
    print(f"theorem specific_next_outside_orbit : ¬ OrbitSpan (packedTwoRowStep life 3) packedTwoRowCoord")
    print(f"    (fun state => decide (packedTwoRowStep life 3 state = {target})) := by")
    print("  intro member")
    print("  have inRows := (packedTwoRowRows_plateau early late _).mp member")
    print("  rw [early_rows] at inRows")
    print(f"  have parity := rowSpan_preserves_four_point {a} {b} {c} {d} (by decide +kernel) inRows")
    print(f"  have different : ¬ (Bool.xor (decide (packedTwoRowStep life 3 {a} = {target}))")
    print(f"      (decide (packedTwoRowStep life 3 {b} = {target})) =")
    print(f"    Bool.xor (decide (packedTwoRowStep life 3 {c} = {target}))")
    print(f"      (decide (packedTwoRowStep life 3 {d} = {target}))) := by decide +kernel")
    print("  exact different parity\n")
    print(f"theorem joint_basis : ∃ basis, TruthBasis (AllColumnOrbitSpan life 3) basis {len(projected_basis)} := by")
    print(f"  have checked : (packedTwoRowRows life 3 {horizon}).map (projectPackedRow 3) = projected := by")
    print("    rw [early_rows]\n    decide +kernel")
    print("  refine ⟨jointBasis, truth_basis_of_verified (by decide) ?_ (allColumnOrbit_iff_verified early late)⟩")
    print("  rw [checked]\n  decide +kernel\n")
    print(f"theorem pair_basis : ∃ basis, TruthBasis (PairColumnOrbitImage life) basis {len(pair_basis)} := by")
    print(f"  have checked : (packedTwoRowRows life 3 {horizon}).map projectPairPackedRow = pairProjected := by")
    print("    rw [early_rows]\n    decide +kernel")
    print("  refine ⟨pairBasis, truth_basis_of_verified (by decide) ?_ (pairColumnOrbit_iff_verified early late)⟩")
    print("  rw [checked]\n  decide +kernel\n")
    print(f"theorem full_basis_highLife : ∃ basis, TruthBasis (OrbitSpan (packedTwoRowStep highLife 3) packedTwoRowCoord) basis {len(ordinary_basis)} := by")
    print("  rw [packedTwoRowStep_same_rule]\n  exact full_basis\n")
    print(f"theorem joint_basis_highLife : ∃ basis, TruthBasis (AllColumnOrbitSpan highLife 3) basis {len(projected_basis)} := by")
    print("  rw [allColumnOrbit_same_rule]\n  exact joint_basis\n")
    print(f"theorem pair_basis_highLife : ∃ basis, TruthBasis (PairColumnOrbitImage highLife) basis {len(pair_basis)} := by")
    print("  rw [pairColumnOrbit_same_rule]\n  exact pair_basis\n\nend CVLab.TwoByThreeClosed")


def experiment() -> None:
    for width in range(1, 7):
        levels, dimension = orbit_rows(width, local_rule)
        assert (levels, dimension) == orbit_rows(width, highlife_rule)
        rows = [row for level in levels[:-1] for row in level]
        columns = [(1 << i) | (1 << (width + i)) for i in range(width)]
        joint = len(basis_of([project(row, width, columns) for row in rows]))
        cuts = []
        for cut in range(1, width):
            left = sum(columns[:cut])
            right = sum(columns[cut:])
            cuts.append(len(basis_of([project(row, width, [left, right]) for row in rows])))
        orientations = reflect_column_rank(levels, width)
        pure_population = dimension - sum(orientations)
        layers = degree_ranks(rows, width, columns, dimension)
        print(f"Width {width}, height 2: full rank {dimension}, all {width} columns {joint}, "
              f"across each cut {cuts}, reflection ranks {orientations}, "
              f"population-only kernel rank {pure_population}, degree layers {layers}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="generate the width-three Lean certificate")
    if parser.parse_args().lean:
        render_certificate()
    else:
        experiment()
