"""Generate three-step seam-color certificates using a basis under union."""

import argparse
from contextlib import redirect_stdout
from pathlib import Path

from corner_feedback import RULES
from lean_blocks import verify_blocks
from spatial_cut_conflicts import color_image, color_transfers, context_masks, transpose
from spatial_endpoint_duration import Transfers, advance, members, port_tables
from spatial_endpoint_two_step_certificate import array
from spatial_port_growth import conflicts, greedy_coloring, support
from spatial_three_step_certificate import compact_transfers, hex_array


def project_mask(ports: list[int], mask: int) -> int:
    return sum(1 << index for index, port in enumerate(ports) if mask >> port & 1)


def packed_columns(ports: int, transfers: Transfers) -> list[int]:
    return [sum(row.get(p, 0) << (ports * label) for label, row in enumerate(transfers)) for p in range(ports)]


def union_hull(basis: list[int], mask: int) -> int:
    union = 0
    for member in basis:
        if member & mask == member:
            union |= member
            if union == mask:
                break
    return union


def union_basis(pools: dict[int, tuple[int, ...]]) -> list[int]:
    basis = []
    for mask in sorted(pools, key=lambda p: (p.bit_count(), p)):
        if union_hull(basis, mask) != mask:
            basis.append(mask)
    return basis


def emit_palette(port_palette: list[int]) -> None:
    print(f"""import CVLab.Certificates.ThreeStepScopeData
import CVLab.EndpointUnionReplay

namespace CVLab

def threeStepColors : Array Nat :=
  {hex_array(port_palette, 5)}

theorem threeStepColors_size : threeStepColors.size = {len(port_palette)} := rfl

end CVLab""")


def emit_rule(name: str, ports: int, left: int, right: int, raw: Transfers, palette: list[int]) -> None:
    colors = len(palette)
    _, coded = color_transfers(raw, palette)
    coded_left = color_image(palette, left)
    basis = union_basis(context_masks(right, raw))
    next_sets = [[advance(col, members(mask)) for col in raw] for mask in basis]
    targets = sorted(set().union(*map(set, next_sets)))
    image = {p: color_image(palette, p) for p in targets}
    target_index = {p: index for index, p in enumerate(targets)}
    index_width = len(targets).bit_length()
    assert union_hull(basis, right) == right
    assert all(union_hull(basis, mask) == mask for mask in targets)
    for mask, row in zip(basis, next_sets, strict=True):
        coded_pool = color_image(palette, mask)
        assert bool(mask & left) == bool(coded_pool & coded_left)
        assert all(advance(table, members(coded_pool)) == image[target] for table, target in zip(coded, row, strict=True))
    transitions = [sum(target_index[v] << (index_width * label) for label, v in enumerate(row)) for row in next_sets]

    name_file = "Life" if name == "life" else "HighLife"
    print(f"""import CVLab.Certificates.ThreeStep{name_file}
import CVLab.Certificates.ThreeStepColorData

namespace CVLab

set_option maxRecDepth 50000
set_option maxHeartbeats 100000000
set_option Elab.async false

private def table : PortTable := {name}ThreeStepReplay.scope.table
private def left : Nat := {left}
private def right : Nat := {right}
private def codedLeft : Nat := {coded_left}

private def replay : EndpointUnionReplay {len(basis)} {len(targets)} where
  pools := {hex_array(basis, 5)}
  targetPools := {hex_array(targets, 5)}
  targetColors := {hex_array([image[p] for p in targets], 6)}
  indexWidth := {index_width}
  transitions := {hex_array(transitions, 1)}
  rawColumns := {hex_array(packed_columns(ports, raw), 1)}
  codedColumns := {hex_array(packed_columns(colors, coded), 1)}

private def rawCheck (p : Fin {ports}) : Bool :=
  decide (replay.rawColumns[p.val]! = packPortColumn {ports} (portColumn table p)) &&
    (portColumn table p).all fun entry => decide (entry.2 < 2 ^ {ports})
""")
    verify_blocks("rawChecked", "rawCheck", ports, 10)
    print(f"""private def codedCheck (p : Fin {colors}) : Bool :=
  decide (replay.codedColumns[p.val]! = packPortColumn {colors} (coloredColumn {ports} table threeStepColors p))
""")
    verify_blocks("codedChecked", "codedCheck", colors, 4)
    print(f"""private def targetCheck (i : Fin {len(targets)}) : Bool :=
  replay.checkTarget {ports} threeStepColors i
""")
    verify_blocks("targetsChecked", "targetCheck", len(targets), 16)
    print(f"""private def generatorCheck (i : Fin {len(basis)}) : Bool :=
  replay.checkGenerator {ports} threeStepColors left codedLeft i
""")
    verify_blocks("generatorsChecked", "generatorCheck", len(basis), 6)
    print(f"""private theorem boundaryChecked :
    packedEndpointBoundary {ports} (quietLeftBoundary ∘ threeStepIndex.portAt) = left ∧
    packedEndpointBoundary {ports} (quietRightBoundary ∘ threeStepIndex.portAt) = right := by decide +kernel

theorem {name}_three_step_colors_exact (word : List (Fin 128)) :
    let left := packedEndpointBoundary {ports} (quietLeftBoundary ∘ threeStepIndex.portAt)
    let right := packedEndpointBoundary {ports} (quietRightBoundary ∘ threeStepIndex.portAt)
    let model := codedUnionObserver {ports} {name}ThreeStepReplay.scope.table threeStepColors left
    model.emit (model.run (colorImage threeStepColors right) word) = true ↔ QuietPlanarRight {name} 2 word := by
  have raw (p : Fin {ports}) := rawChecked p
  simp only [rawCheck, Bool.and_eq_true, decide_eq_true_eq] at raw
  have allowed (p : Fin {ports}) (l : Fin 128) (m : Nat) (entry : (l,m) ∈ portColumn table p) :
      m < 2 ^ {ports} := of_decide_eq_true (List.all_eq_true.mp (raw p).2 (l,m) entry)
  have coded (p : Fin {colors}) : replay.codedColumns[p.val]! =
      packPortColumn {colors} (portColumn (coloredPortTable {ports} table threeStepColors) p) := by
    rw [coloredPortTable_column]
    exact of_decide_eq_true (codedChecked p)
  have comparison := replay.language {ports} table threeStepColors left right codedLeft allowed
    (fun p => (raw p).1) coded (by decide +kernel) targetsChecked generatorsChecked (by decide +kernel) word
  have physics := {name}ThreeStepMachine_exact word
  dsimp only at physics ⊢
  rw [boundaryChecked.1, boundaryChecked.2] at physics ⊢
  change (codedUnionObserver {ports} table threeStepColors left).emit
    ((codedUnionObserver {ports} table threeStepColors left).run (colorImage threeStepColors right) word) = true ↔ _
  exact (Iff.of_eq (congrArg (· = true) comparison)).trans physics

end CVLab""")


def generate(output: Path) -> None:
    tables = []
    together: dict[int, int] = {}
    common_ports = None
    for _, rule_name, rule in RULES:
        left, right, raw = port_tables(rule, 3)
        _, _, useful, _ = support(left, right, raw)
        assert common_ports is None or common_ports == useful
        common_ports = useful
        ports = members(useful)
        lefts = sorted({mask & useful for mask in context_masks(left, transpose(raw))})
        rights = sorted({mask & useful for mask in context_masks(right, raw)})
        for p, forbidden in conflicts(lefts, rights, useful).items():
            together[p] = together.get(p, 0) | forbidden
        tables.append((rule_name, len(ports), project_mask(ports, left), project_mask(ports, right), compact_transfers(ports, raw)))
    assert common_ports is not None
    palette = [project_mask(members(common_ports), mask) for mask in greedy_coloring(together, common_ports)]
    with (output / "ThreeStepColorData.lean").open("w") as out, redirect_stdout(out):
        emit_palette(palette)
    for rule_name, count, left, right, raw in tables:
        name = "Life" if rule_name == "life" else "HighLife"
        with (output / f"ThreeStepColors{name}.lean").open("w") as out, redirect_stdout(out):
            emit_rule(rule_name, count, left, right, raw, palette)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="directory for the three Lean source files")
    generate(parser.parse_args().directory)
