"""Generate the kernel replay of simultaneous two-step spatial recoloring."""

import argparse

from corner_feedback import RULES
from cvlab.life import Rule
from spatial_cut_conflicts import color_image, color_transfers, context_masks, cut_conflicts, minimum_coloring, transpose
from spatial_endpoint_duration import Transfers, advance, members, port_tables
from spatial_endpoint_two_step_certificate import array, grouped_cases, reachable_graph


def related_graph(rule: Rule, colored: Transfers, initial: int, final: int) -> tuple[int, list[int], list[int], list[list[int]]]:
    _, _, raw_moves, _, levels = reachable_graph(rule)
    classes = levels[-1]
    count = len(set(classes))
    representatives = [classes.index(code) for code in range(count)]
    pairs = [(classes[0], initial)]
    indices = {pairs[0]: 0}
    rows = []
    for code, colored_mask in pairs:
        rep = representatives[code]
        assert bool(colored_mask & final) == bool(levels[0][rep])
        present = members(colored_mask)
        row = []
        for table, target in zip(colored, raw_moves[rep], strict=True):
            after = classes[target], advance(table, present)
            if after not in indices:
                indices[after] = len(pairs)
                pairs.append(after)
            row.append(indices[after])
        rows.append(row)
    return count, [a for a, _ in pairs], [b for _, b in pairs], rows


def verify_blocks(name: str, check: str, count: int, size: int) -> None:
    blocks = (count + size - 1) // size
    for block in range(blocks):
        start = block * size
        width = min(size, count - start)
        print(f"""private theorem {name}{block} : ∀ i : Fin {width},
    {check} ⟨{start} + i.val, by have := i.isLt; omega⟩ := by
  decide +kernel
""")
    print(f"""private theorem {name} (state : Fin {count}) : {check} state := by""")
    # The shared block theorem takes a Boolean check. Use decide here for
    # equalities, while the checked bodies above reduce the original check.
    print(f"""  apply of_decide_eq_true
  refine endpoint_verify_blocks (blockSize := {size}) (by decide)
    (fun s : Fin {count} => decide ({check} s)) ?_ state
  intro ⟨b, bounded⟩""")
    print("\n".join(grouped_cases("b", blocks)))
    for block in range(blocks):
        print("  · intro offset inside")
        if (block + 1) * size > count:
            print(f"    change {size * block} + offset.val < {count} at inside")
        print(f"    exact decide_eq_true ({name}{block} ⟨offset.val, by omega⟩)")
    print()


def emit(name: str, rule: Rule) -> None:
    left, right, tables = port_tables(rule, 2)
    lefts = context_masks(left, transpose(tables))
    rights = context_masks(right, tables)
    reachable, extends, neighbors, _ = cut_conflicts(lefts, rights)
    palette = minimum_coloring(neighbors, reachable & extends)
    _, colored = color_transfers(tables, palette)
    colors = len(palette)
    west, east = color_image(palette, left), color_image(palette, right)
    classes, states, masks, moves = related_graph(rule, colored, east, west)
    nodes = len(masks)
    width = nodes.bit_length()
    cache = [sum(table.get(code, 0) << (label * colors) for label, table in enumerate(colored)) for code in range(colors)]
    rule_file = "Life" if name == "life" else "HighLife"
    print(f"""import CVLab.Certificates.TwoStepSpatial{rule_file}Graph
import CVLab.EndpointColorReplay

namespace CVLab

open BoundaryMachine

set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
set_option Elab.async false

def {name}TwoStepColors : Array Nat :=
  {array(palette, 4)}

def {name}ColoredTwoStepTable : PortTable :=
  coloredPortTable 144 {name}TwoStepSamples.columns {name}TwoStepColors

private def west : Nat := {west}
private def east : Nat := {east}

private def cachedColumns : Array Nat := #[
   """ + ",\n   ".join(map(hex, cache)) + "\n  ]\n")
    print(f"""private def graph : ColoredEndpointGraph {nodes} {classes} where
  masks := {array(masks, 10)}
  states := {array(states)}
  width := {width}
  targets := #[
   """ + ",\n   ".join(hex(sum(target << (width * label) for label, target in enumerate(row))) for row in moves) + "\n  ]\n")
    print(f"""private def cacheCheck (c : Fin {colors}) : Prop :=
  cachedColumns[c.val]! = packPortColumn {colors} (coloredColumn 144 {name}TwoStepSamples.columns {name}TwoStepColors c)

private instance (c : Fin {colors}) : Decidable (cacheCheck c) := by
  unfold cacheCheck
  infer_instance
""")
    verify_blocks("cacheChecked", "cacheCheck", colors, 3)
    print(f"""private def rowCheck (i : Fin {nodes}) : Prop :=
  (graph.matchesCached {colors} cachedColumns i && graph.matchesReference {name}TwoStepRecognizer west i) = true

private instance (i : Fin {nodes}) : Decidable (rowCheck i) := by
  unfold rowCheck
  infer_instance
""")
    verify_blocks("rowChecked", "rowCheck", nodes, 8)
    print(f"""private theorem recipe_checked : ∀ code : Fin {colors},
    cachedColumns[code.val]! = packPortColumn {colors} (portColumn {name}ColoredTwoStepTable code) := by
  intro code
  rw [{name}ColoredTwoStepTable, coloredPortTable_column]
  exact cacheChecked code

private theorem boundary_checked :
    colorImage {name}TwoStepColors (packedEndpointBoundary 144 twoStepLeftBoundary) = west ∧
    colorImage {name}TwoStepColors (packedEndpointBoundary 144 twoStepRightBoundary) = east := by
  decide +kernel

theorem {name}_two_step_colors_exact (word : List (Fin 128)) :
    let model := packedEndpointMachine {colors} {name}ColoredTwoStepTable
      (colorImage {name}TwoStepColors (packedEndpointBoundary 144 twoStepLeftBoundary))
    model.emit (model.run (colorImage {name}TwoStepColors (packedEndpointBoundary 144 twoStepRightBoundary)) word) = true ↔
      TwoStepPlanarRight {name} word := by
  have checked (i : Fin {nodes}) := rowChecked i
  simp only [rowCheck, Bool.and_eq_true] at checked
  have agrees := graph.sameLanguage {colors} cachedColumns {name}ColoredTwoStepTable west east {name}TwoStepRecognizer
    (coloredPortTable_bounded 144 {name}TwoStepSamples.columns {name}TwoStepColors) recipe_checked
    (by decide +kernel) (fun i => (checked i).1) (fun i => (checked i).2) {name}TwoStepStart 0
    (by decide +kernel) (by decide +kernel) word
  dsimp only
  rw [boundary_checked.1, boundary_checked.2, agrees]
  exact {name}_two_step_recognizer_exact word

end CVLab""")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rule", choices=("life", "highLife"))
    args = parser.parse_args()
    emit(args.rule, RULES[args.rule == "highLife"][2])
