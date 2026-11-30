"""Generate a factored three-step certificate on the histories that can occur along a chain."""

import argparse
from functools import cache
from itertools import product

from corner_feedback import RULES
from cvlab.life import Rule
from four_slot_chain import EAST_REPRESENTATIVE, local_step, to_east, west_message
from lean_blocks import verify_blocks
from spatial_cut_conflicts import context_masks
from spatial_endpoint_automaton import grouped_list
from spatial_endpoint_duration import Transfers, members, port_tables
from spatial_endpoint_two_step_certificate import array, sample_middle
from spatial_port_growth import support


def scope(rule: Rule) -> tuple[int, list[int], Transfers]:
    left, right, transfers = port_tables(rule, 3)
    _, _, useful, _ = support(left, right, transfers)
    forward = 0
    for pool in context_masks(right, transfers):
        forward |= pool
    return forward, members(useful), transfers


def hex_array(rows: list[int], width: int = 8) -> str:
    return grouped_list([hex(value) for value in rows], "#[", "]", width)


def emit_scope(rule: Rule) -> None:
    forward, ports, _ = scope(rule)
    right_ports = members(forward)
    count, total = len(ports), len(right_ports)
    positions = {port: index for index, port in enumerate(ports)}
    width = count.bit_length()
    packed = sum(positions.get(p, count) << (width * p) for p in range(6 * 24 ** 2))
    print(f"""import CVLab.ThreeStepReplay

namespace CVLab

open BoundaryMachine

set_option maxRecDepth 40000
set_option maxHeartbeats 60000000

def threeStepForward : Nat := {hex(forward)}

private def rightPorts : Array (QuietPort 2) :=
  {array(right_ports)}

def threeStepForwardAt (i : Fin {total}) : QuietPort 2 := rightPorts[i.val]!

def threeStepIndex : QuietPortIndex 2 {count} where
  ports := {array(ports)}
  positionWidth := {width}
  positions := {hex(packed)}

theorem threeStepForward_cases (raw : QuietPort 2) (present : threeStepForward.testBit raw.val = true) :
    ∃ i : Fin {total}, threeStepForwardAt i = raw := by
  have packed : packStateSet (List.ofFn threeStepForwardAt) = threeStepForward := by decide +kernel
  rw [← packed, packStateSet_bit] at present
  obtain ⟨p,given,eq⟩ := present
  obtain ⟨i,fromList⟩ := List.mem_ofFn.mp given
  exact ⟨i,fromList.trans (Fin.ext eq)⟩

theorem threeStepIndex_inverse : ∀ i : Fin {count},
    threeStepIndex.lookup (threeStepIndex.portAt i) = some i := by
  decide +kernel

theorem threeStepIndex_forward : ∀ i : Fin {count},
    threeStepForward.testBit (threeStepIndex.portAt i).val = true := by
  decide +kernel

theorem threeStepForward_starts (p : QuietPort 2) (boundary : quietRightBoundary p = true) :
    threeStepForward.testBit p.val = true := by
  have zeros := (quietRightBoundary_exact p).mp boundary
  have first : quietPrefix (quietPrefix p) = 0 := by
    have known := zeros (0 : Fin 1).castSucc.castSucc
    rw [quietHistory_prefix (later := 1), quietHistory_prefix (later := 0)] at known
    exact known
  have second : (quietLast (quietPrefix p)).2 = 0 := by
    have known := zeros (Fin.last 1).castSucc
    simpa only [quietHistory_prefix, quietHistory_last] using known
  have third : (quietLast p).2 = 0 := by
    simpa only [quietHistory_last] using zeros (Fin.last 2)
  have rebuilt : quietAppend (quietAppend (0 : QuietPort 0) ((quietLast (quietPrefix p)).1,0))
      ((quietLast p).1,0) = p := by
    have inner : quietAppend (0 : QuietPort 0) ((quietLast (quietPrefix p)).1,0) = quietPrefix p := by
      calc
        _ = quietAppend (quietPrefix (quietPrefix p)) (quietLast (quietPrefix p)) := by
          rw [first, ← (show ((quietLast (quietPrefix p)).1,0) = quietLast (quietPrefix p) from Prod.ext rfl second.symm)]
        _ = _ := quietAppend_parts _
    rw [inner]
    have letter : ((quietLast p).1,0) = quietLast p := Prod.ext rfl third.symm
    rw [letter]
    exact quietAppend_parts p
  have base : ∀ a b : Fin 4, threeStepForward.testBit
      (quietAppend (quietAppend (0 : QuietPort 0) (a,0)) (b,0)).val = true := by decide +kernel
  exact rebuilt ▸ base _ _
""")
    print(f"""private def leftCheck (i : Fin {total}) : Bool :=
  !quietLeftBoundary (threeStepForwardAt i) || (threeStepIndex.lookup (threeStepForwardAt i)).isSome
""")
    verify_blocks("leftChecked", "leftCheck", total, 16)
    print("""theorem threeStepIndex_ends (p : QuietPort 2) (reach : threeStepForward.testBit p.val = true)
    (boundary : quietLeftBoundary p = true) : (threeStepIndex.lookup p).isSome = true := by
  obtain ⟨i,rfl⟩ := threeStepForward_cases p reach
  have yes := leftChecked i
  simpa only [leftCheck, boundary, Bool.not_true, Bool.false_or] using yes

end CVLab""")


def local_cache(rule: Rule, forward: int) -> tuple[list[list[tuple[int, int]]], list[int], list[int]]:
    middle = sample_middle(rule)
    requested = [0] * 512

    @cache
    def step(state: int, west: int, east: int, drive: int) -> int:
        return local_step(rule, state, drive, west, EAST_REPRESENTATIVE[east])

    @cache
    def second_pool(port: int) -> tuple[tuple[int, int], ...]:
        east, incoming = port // 6 % 4, port % 6
        samples = []
        for state, sent in middle[port // 24]:
            if to_east(state) != east:
                continue
            requested[state] |= 1 << incoming
            for west, drive in product(range(4), range(2)):
                samples.append((step(state, west, incoming, drive), 24 * sent + 6 * west + west_message(state & 7)))
        return tuple(dict.fromkeys(samples))

    for port in members(forward):
        for state, _ in second_pool(port // 24):
            if to_east(state) == port // 6 % 4:
                requested[state] |= 1 << (port % 6)
    values = [sum(step(state, w, e, d) << (9 * (12 * w + 2 * e + d))
                  for e, w, d in product(members(inputs), range(4), range(2)))
              for state, inputs in enumerate(requested)]
    return middle, requested, values


def compact_transfers(ports: list[int], transfers: Transfers) -> Transfers:
    positions = {port: index for index, port in enumerate(ports)}
    useful = sum(1 << port for port in ports)
    return [{positions[port]: sum(1 << positions[target] for target in members(mask & useful))
             for port, mask in row.items() if port in positions and mask & useful} for row in transfers]


def emit_physical(name: str, rule: Rule) -> None:
    forward, ports, transfers = scope(rule)
    middle, requested, values = local_cache(rule, forward)
    count, total = len(ports), forward.bit_count()
    compact = compact_transfers(ports, transfers)
    columns = [[] for _ in ports]
    for label, row in enumerate(compact):
        for port, mask in row.items():
            columns[port].append(f"({label},{hex(mask)})")

    print(f"""import CVLab.Certificates.ThreeStepScopeData

namespace CVLab

set_option maxRecDepth 50000
set_option maxHeartbeats 95000000
set_option Elab.async false

def {name}ThreeStepReplay : ThreeStepReplay {count} where
  first := #[
   """ + ",\n   ".join(grouped_list([f"({s},{p})" for s, p in row], "[", "]", 9) for row in middle))
    print("  ]")
    print(f"""  cache := {{
    requested := {array(requested, 24)}
    values := {hex_array(values, 5)}
  }}
  scope := {{
    forward := threeStepForward
    index := threeStepIndex
    table := #[
     """ + ",\n     ".join(grouped_list(row, "[", "]", 5) for row in columns) + "\n    ]\n  }\n")

    print(f"""private theorem first_exact : ∀ p : Fin 6,
    {name}ThreeStepReplay.first[p.val]! = middleSamples {name} p := by
  decide +kernel

private def cacheCheck (state : Fin 512) : Bool := {name}ThreeStepReplay.cache.checkRow {name} state
""")
    verify_blocks("cacheChecked", "cacheCheck", 512, 16)
    print(f"""private def columnCheck (i : Fin {total}) : Bool := {name}ThreeStepReplay.check (threeStepForwardAt i)
""")
    verify_blocks("columnChecked", "columnCheck", total, 8)
    print(f"""private theorem physicalColumn (p : QuietPort 2) (present : threeStepForward.testBit p.val = true) :
    {name}ThreeStepReplay.scope.checkColumn p (quietTileSamples {name} 2 p) = true := by
  obtain ⟨i,rfl⟩ := threeStepForward_cases p present
  exact {name}ThreeStepReplay.checkedColumn {name} first_exact cacheChecked _ (columnChecked i)

theorem {name}ThreeStepTransfers_exact (left right : Fin {count}) (label : Fin 128) :
    (readLabelMask (labelMasks (portColumn {name}ThreeStepReplay.scope.table right)) label).testBit left.val = true ↔
      SpatialTileEndpoint {name} (· ∈ fourSlotSeeds) (fun _ _ => True)
        (quietHistory 2 (threeStepIndex.portAt left)) (quietHistory 2 (threeStepIndex.portAt right)) label :=
  {name}ThreeStepReplay.scope.physical_edge {name} threeStepIndex_inverse threeStepIndex_forward
    physicalColumn left right label

theorem {name}ThreeStepMachine_exact (word : List (Fin 128)) :
    let model := packedEndpointMachine {count} {name}ThreeStepReplay.scope.table
      (packedEndpointBoundary {count} (quietLeftBoundary ∘ threeStepIndex.portAt))
    model.emit (model.run (packedEndpointBoundary {count} (quietRightBoundary ∘ threeStepIndex.portAt)) word) = true ↔
      QuietPlanarRight {name} 2 word :=
  {name}ThreeStepReplay.scope.physical_language {name} threeStepIndex_inverse threeStepIndex_forward
    threeStepForward_starts threeStepIndex_ends physicalColumn word

end CVLab""")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", choices=("scope", "life", "highLife"))
    args = parser.parse_args()
    if args.source == "scope":
        emit_scope(RULES[0][2])
    else:
        emit_physical(args.source, RULES[args.source == "highLife"][2])
