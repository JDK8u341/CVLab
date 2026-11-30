"""Generate short word witnesses for the three-step cut-color lower bound."""

import argparse
from itertools import combinations, product

from corner_feedback import RULES
from cvlab.life import Rule
from lean_blocks import verify_blocks
from spatial_cut_conflicts import context_masks, greedy_clique, transpose
from spatial_endpoint_automaton import grouped_list
from spatial_endpoint_duration import Transfers, members, port_tables
from spatial_endpoint_two_step_certificate import array
from spatial_port_growth import compatibility, conflict_edges, support
from spatial_three_color_certificate import packed_columns, project_mask
from spatial_three_step_certificate import compact_transfers, hex_array


def witnesses(left: int, right: int, transfers: Transfers, width: int) -> tuple[
    list[int], list[tuple[tuple[int, ...], int]], list[tuple[tuple[int, ...], int]], list[tuple[int, int]]
]:
    left_words = context_masks(left, transpose(transfers))
    right_words = context_masks(right, transfers)
    lefts, rights = list(left_words), list(right_words)
    useful = (1 << width) - 1
    index, compat = compatibility(lefts, rights, useful)
    edges = conflict_edges(lefts, rights, compat, index)
    clique = sorted(greedy_clique(edges, useful))
    clique_mask = sum(1 << p for p in clique)
    pair_number = {pair: j for j, pair in enumerate(combinations(clique, 2))}
    best: dict[tuple[int, int], tuple[int, int, int]] = {}
    all_right = (1 << len(rights)) - 1

    # The context enumeration is breadth first. Use the shortest rejecting
    # right word containing each port for every possible left witness.
    for i, a in enumerate(lefts):
        fixed = members(a & clique_mask)
        if not fixed:
            continue
        absent = all_right ^ compat[i]
        for target in clique:
            candidates = index[target] & absent
            if candidates:
                j = (candidates & -candidates).bit_length() - 1
                measure = len(left_words[a]) + len(right_words[rights[j]]), i, j
                for source in fixed:
                    pair = min(source, target), max(source, target)
                    if pair not in best or measure < best[pair]:
                        best[pair] = measure
    assert best.keys() == pair_number.keys()

    # One disjoint pair of context masks certifies every pair across their
    # intersection with the clique. Cover the clique using these rectangles.
    rectangles = {}
    for i, j in sorted({(i, j) for _, i, j in best.values()}):
        assert not lefts[i] & rights[j]
        rectangles[i, j] = sum(1 << pair_number[min(p, q), max(p, q)]
                               for p, q in product(members(lefts[i] & clique_mask),
                                                   members(rights[j] & clique_mask)))
    pending = (1 << len(pair_number)) - 1
    selected = []
    while pending:
        pair = max(rectangles, key=lambda rect: (rectangles[rect] & pending).bit_count())
        cover = rectangles.pop(pair) & pending
        assert cover
        pending ^= cover
        selected.append(pair)

    on_left, on_right = (sorted({pair[i] for pair in selected}) for i in (0, 1))
    index_left = {p: i for i, p in enumerate(on_left)}
    index_right = {p: i for i, p in enumerate(on_right)}
    return (clique, [(left_words[lefts[i]][::-1], lefts[i]) for i in on_left],
            [(right_words[rights[j]], rights[j]) for j in on_right],
            [(index_left[i], index_right[j]) for i, j in selected])


def emit(rule_name: str, rule: Rule) -> None:
    name = "Life" if rule_name == "life" else "HighLife"
    west, east, transfer = port_tables(rule, 3)
    _, _, useful, _ = support(west, east, transfer)
    ports = members(useful)
    count = len(ports)
    west, east = project_mask(ports, west), project_mask(ports, east)
    table = compact_transfers(ports, transfer)
    clique, left, right, pairs = witnesses(west, east, table, count)
    n, l, r = len(clique), len(left), len(right)
    inverse = {p: i for i, p in enumerate(clique)}
    obs_array = lambda rows: grouped_list([f"({list(word)},{hex(mask)})" for word, mask in rows], "#[", "]", 3)
    print(f"""import CVLab.Certificates.ThreeStep{name}
import CVLab.EndpointCutClique

namespace CVLab.ThreeStepCut{name}

open BoundaryMachine

set_option maxRecDepth 35000
set_option maxHeartbeats 80000000
set_option Elab.async false

private def table : PortTable := {rule_name}ThreeStepReplay.scope.table
private def west : Nat := {hex(west)}
private def east : Nat := {hex(east)}

private def columns : Array Nat :=
  {hex_array(packed_columns(count, table), 1)}

private def leftWitnesses : Array (List (Fin 128) × Nat) :=
  {obs_array(left)}

private def rightWitnesses : Array (List (Fin 128) × Nat) :=
  {obs_array(right)}

private def pairIndices : List (Fin {l} × Fin {r}) :=
  {grouped_list([f"({i},{j})" for i, j in pairs], "[", "]", 9)}

private def pairs : List (Nat × Nat) :=
  pairIndices.map fun (i,j) => (leftWitnesses[i.val]!.2,rightWitnesses[j.val]!.2)

private def clique : Nat := {hex(sum(1 << p for p in clique))}
private def ports : Array (Fin {count}) := {array(clique)}
private def atPort (i : Fin {n}) : Fin {count} := ports[i.val]!
private def inverse : Array (Fin {n}) := {array([inverse.get(p, 0) for p in range(count)])}

private def columnCheck (p : Fin {count}) : Bool :=
  decide (columns[p.val]! = packPortColumn {count} (portColumn table p))
""")
    verify_blocks("checkedColumn", "columnCheck", count, 12)
    print(f"""private def leftCheck (i : Fin {l}) : Bool :=
  decide (cutBackward {count} columns west leftWitnesses[i.val]!.1 = leftWitnesses[i.val]!.2)
""")
    verify_blocks("checkedLeft", "leftCheck", l, 4)
    print(f"""private def rightCheck (i : Fin {r}) : Bool :=
  decide (cutForward {count} columns east rightWitnesses[i.val]!.1 = rightWitnesses[i.val]!.2)
""")
    verify_blocks("checkedRight", "rightCheck", r, 8)
    print(f"""private def cliqueCheck (i : Fin {n}) : Bool := checkCutCliqueRow pairs clique (atPort i).val
""")
    verify_blocks("checkedClique", "cliqueCheck", n, 10)
    print(f"""private def onLeft := EndpointLeftContext table (quietLeftBoundary ∘ threeStepIndex.portAt)
private def onRight := EndpointRightContext table (quietRightBoundary ∘ threeStepIndex.portAt)

private theorem boundaryChecked :
    packedEndpointBoundary {count} (quietLeftBoundary ∘ threeStepIndex.portAt) = west ∧
    packedEndpointBoundary {count} (quietRightBoundary ∘ threeStepIndex.portAt) = east := by decide +kernel

private theorem witnesses_valid (w : Nat × Nat) (present : w ∈ pairs) :
    w.1 &&& w.2 = 0 ∧
      ∃ left right, (∀ p : Fin {count}, w.1.testBit p.val = true ↔ onLeft left p) ∧
        (∀ p : Fin {count}, w.2.testBit p.val = true ↔ onRight right p) := by
  have check : pairs.all (fun w => decide (w.1 &&& w.2 = 0)) = true := by decide +kernel
  refine ⟨of_decide_eq_true (List.all_eq_true.mp check w present), ?_⟩
  obtain ⟨⟨a,b⟩,_,rfl⟩ := List.mem_map.mp present
  have cached (p : Fin {count}) : columns[p.val]! = packPortColumn {count} (portColumn table p) :=
    of_decide_eq_true (checkedColumn p)
  refine ⟨leftWitnesses[a.val]!.1,rightWitnesses[b.val]!.1,fun p => ?_,fun p => ?_⟩
  · have exact := cutBackward_exact table columns cached (quietLeftBoundary ∘ threeStepIndex.portAt)
      leftWitnesses[a.val]!.1 p
    rw [boundaryChecked.1, of_decide_eq_true (checkedLeft a)] at exact
    exact exact
  · have exact := cutForward_exact table columns cached (quietRightBoundary ∘ threeStepIndex.portAt)
      rightWitnesses[b.val]!.1 p
    rw [boundaryChecked.2, of_decide_eq_true (checkedRight b)] at exact
    exact exact

theorem lower {{classes : Nat}} (encode : Fin {count} → Fin classes)
    (preserves : ExactCutCode onLeft onRight encode) : {n} ≤ classes := by
  apply exactCutCode_clique_lower onLeft onRight encode atPort preserves
  refine cutClique_conflicts onLeft onRight pairs atPort clique (by decide +kernel) ?_ witnesses_valid checkedClique
  intro a b equal
  have decoded : ∀ i : Fin {n}, inverse[(atPort i).val]! = i := by decide +kernel
  rw [← decoded a, ← decoded b, equal]

end CVLab.ThreeStepCut{name}""")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rule", choices=("life", "highLife"))
    args = parser.parse_args()
    emit(args.rule, RULES[args.rule == "highLife"][2])
