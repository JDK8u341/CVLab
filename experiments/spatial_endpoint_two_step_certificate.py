"""Generate Lean certificates for the two-step spatial endpoint recognizers."""

import argparse
from itertools import product
from functools import cache

from corner_feedback import RULES
from cvlab.life import Rule
from four_slot_chain import EAST_REPRESENTATIVE, SEEDS, local_step, west_message
from spatial_endpoint_automaton import grouped_list
from spatial_endpoint_duration import advance, members, port_tables


def sample_middle(rule: Rule) -> list[list[tuple[int, int]]]:
    samples = [[(local_step(rule, state, drive, 0, east), west_message(state & 7))
                for state, drive in product(SEEDS, (0, 1))] for east in EAST_REPRESENTATIVE]
    return [list(reversed(dict.fromkeys(reversed(rows)))) for rows in samples]


def array(values: list[int], width: int = 16) -> str:
    return grouped_list(list(map(str, values)), "#[", "]", width)


def grouped_cases(binder: str, count: int) -> list[str]:
    groups = [" ∨ ".join(f"{binder} = {i}" for i in range(begin, min(begin + 6, count)))
              for begin in range(0, count, 6)]
    return [f"  have alternatives : " + " ∨\n    ".join(groups) + " := by omega",
            "  rcases alternatives with " + " | ".join(["rfl"] * count)]


def emit_physical(name: str, rule: Rule) -> None:
    middle = sample_middle(rule)
    raw = sorted({state for column in middle for state, _ in column})
    locate = {state: i for i, state in enumerate(raw)}
    _, _, relations = port_tables(rule, 2)

    print("import CVLab.TwoStepSpatialTable\n\nnamespace CVLab\n")
    print("open BoundaryMachine\nset_option maxRecDepth 50000\nset_option maxHeartbeats 110000000\n")
    print("set_option Elab.async false\n")
    print(f"def {name}TwoStepSamples : TwoStepSamplesCertificate where")
    print("  middle := #[")
    print("   " + ",\n   ".join(grouped_list([f"({a},{b})" for a, b in row], "[", "]", 9) for row in middle))
    print("  ]\n  finish := #[")
    finish_rows = [array([local_step(rule, state, drive, west, east) // 4
                          for west, east, drive in product(range(4), EAST_REPRESENTATIVE, (0, 1))]) for state in raw]
    print("   " + ",\n   ".join(finish_rows))
    print("  ]\n  index := " + array([locate.get(i, 0) for i in range(512)], 24))
    columns = [[] for _ in range(144)]
    for label, row in enumerate(relations):
        for port, mask in sorted(row.items()):
            columns[port].append(f"({label},{mask})")
    print("  columns := #[\n   " + ",\n   ".join(grouped_list(c, "[", "]", 6) for c in columns) + "\n  ]\n")
    print(f"""private theorem middle_exact (i : Fin 6) :
    middleSamples {name} i = {name}TwoStepSamples.middle[i.val]! :=
  (by decide +kernel : ∀ i : Fin 6, middleSamples {name} i = {name}TwoStepSamples.middle[i.val]!) i

private def states : List (Fin 512) := {raw}

private theorem middle_covers (i : Fin 6) (row : MiddleSample) (present : row ∈ {name}TwoStepSamples.middle[i.val]!) :
    row.1 ∈ states := by
  have checked : ∀ p : Fin 6, ({name}TwoStepSamples.middle[p.val]!).all (fun row => decide (row.1 ∈ states)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (checked i) row present)
""")
    blocks = [raw[j:j + 4] for j in range(0, len(raw), 4)]
    for block, subs in enumerate(blocks):
        print(f"""private theorem finish{block} : ({subs} : List (Fin 512)).all
    (finishReadRow {name} {name}TwoStepSamples.finish {name}TwoStepSamples.index) = true := by
  decide +kernel
""")
    print(f"""private theorem finish_exact (row : MiddleSample) (seen : ∃ inp : Fin 6, row ∈ {name}TwoStepSamples.middle[inp.val]!) :
    finishReadRow {name} {name}TwoStepSamples.finish {name}TwoStepSamples.index row.1 = true := by
  obtain ⟨inp, hit⟩ := seen
  have found := middle_covers inp row hit
  have split : states = {" ++ ".join(str(b) for b in blocks)} := rfl
  have all : states.all (finishReadRow {name} {name}TwoStepSamples.finish {name}TwoStepSamples.index) = true := by
    rw [split]
    simp only [List.all_append, {", ".join(f"finish{i}" for i in range(len(blocks)))}, Bool.true_and]
  exact List.all_eq_true.mp all _ found
""")
    for block in range(24):
        print(f"""private theorem columns{block} : ∀ low : Fin 6,
    {name}TwoStepSamples.checkedColumn ⟨{6 * block} + low.val, by have := low.isLt; omega⟩ = true := by
  decide +kernel
""")
    print(f"private theorem columns_exact : ∀ port, {name}TwoStepSamples.checkedColumn port = true := by")
    print("  apply twoStepVerifyBlocks\n  intro ⟨b, bounded⟩")
    print("\n".join(grouped_cases("b", 24)))
    for block in range(24):
        print(f"  · exact columns{block}")
    print(f"""
theorem {name}TwoStepTransfers_exact (left right : TwoStepPort) (snapshot : Fin 128) :
    (readLabelMask (labelMasks (portColumn {name}TwoStepSamples.columns right)) snapshot).testBit left.val = true ↔
      SpatialTileEndpoint {name} (· ∈ fourSlotSeeds) (fun _ _ => True)
        (twoStepHistory left) (twoStepHistory right) snapshot :=
  {name}TwoStepSamples.exactColumn {name} middle_exact finish_exact columns_exact left right snapshot

theorem {name}TwoStepMachine_exact (word : List (Fin 128)) :
    let model := packedEndpointMachine 144 {name}TwoStepSamples.columns (packedEndpointBoundary 144 twoStepLeftBoundary)
    model.emit (model.run (packedEndpointBoundary 144 twoStepRightBoundary) word) = true ↔ TwoStepPlanarRight {name} word :=
  {name}TwoStepSamples.machine_exact {name} middle_exact finish_exact columns_exact word

end CVLab""")


def reachable_graph(rule: Rule) -> tuple[int, list[int], list[list[int]], list[tuple[int, ...]], list[list[int]]]:
    left, right, transfers = port_tables(rule, 2)
    masks = [right]
    indices = {right: 0}
    paths = [()]
    transitions = []
    for i, mask in enumerate(masks):
        candidates = members(mask)
        row = []
        for label, table in enumerate(transfers):
            after = advance(table, candidates)
            if after not in indices:
                indices[after] = len(masks)
                masks.append(after)
                paths.append(paths[i] + (label,))
            row.append(indices[after])
        transitions.append(row)
    levels = [[int(bool(mask & left)) for mask in masks]]
    while True:
        keys = {}
        old = levels[-1]
        new = [keys.setdefault((old[i], tuple(old[j] for j in row)), len(keys))
               for i, row in enumerate(transitions)]
        if len(keys) == len(set(old)):
            break
        levels.append(new)
    return left, masks, transitions, paths, levels


def probes_for(representatives: list[int], levels: list[list[int]], moves: list[list[int]]) -> list[tuple[int, ...]]:
    @cache
    def witness(a: int, b: int) -> tuple[int, ...]:
        first = next(i for i, level in enumerate(levels) if level[a] != level[b])
        if first == 0:
            return ()
        prior = levels[first - 1]
        label = next(j for j, (x,y) in enumerate(zip(moves[a], moves[b], strict=True)) if prior[x] != prior[y])
        return (label,) + witness(moves[a][label], moves[b][label])

    @cache
    def report(start: int, word: tuple[int, ...]) -> int:
        if not word:
            return levels[0][start]
        return report(moves[start][word[0]], word[1:])

    available = sorted({witness(a, b) for j, a in enumerate(representatives) for b in representatives[j+1:]})
    profiles: list[tuple[int, ...]] = [()] * len(representatives)
    chosen = []
    while len(set(profiles)) < len(representatives):
        word = max(available, key=lambda w: len({profile + (report(a, w),)
                                                for profile, a in zip(profiles, representatives, strict=True)}))
        chosen.append(word)
        available.remove(word)
        new_profiles = [profile + (report(a, word),) for profile, a in zip(profiles, representatives, strict=True)]
        assert len(set(new_profiles)) > len(set(profiles))
        profiles = new_profiles
    return chosen


def emit_graph(name: str, rule: Rule) -> None:
    left, masks, transitions, paths, levels = reachable_graph(rule)
    codes = levels[-1]
    classes = len(set(codes))
    representatives = [codes.index(i) for i in range(classes)]
    probes = probes_for(representatives, levels, transitions)
    starts = [paths[i] for i in representatives]
    count = len(masks)
    physical_file = "TwoStepSpatialLife" if name == "life" else "TwoStepSpatialHighLife"
    print(f"""import CVLab.Certificates.{physical_file}
import CVLab.IndexedEndpointGraph

namespace CVLab

open BoundaryMachine

set_option maxRecDepth 50000
set_option maxHeartbeats 110000000
set_option Elab.async false

def {name}TwoStepGraph : IndexedEndpointGraph {count} {classes} where
  masks := {array(masks, 5)}
  width := {count.bit_length()}
  codes := {array(codes)}
  representatives := {array(representatives)}
  targets := #[
   """.rstrip())
    digits = count.bit_length()
    numeric_rows = [hex(sum(target << (digits * label) for label, target in enumerate(row))) for row in transitions]
    print("   " + ",\n   ".join(numeric_rows) + "\n  ]\n")
    print(f"""private def leftMask : Nat := {left}

private theorem leftMask_checked : packedEndpointBoundary 144 twoStepLeftBoundary = leftMask := by
  decide +kernel

private theorem rightMask_checked : {name}TwoStepGraph.mask 0 = packedEndpointBoundary 144 twoStepRightBoundary := by
  decide +kernel

private def checks (state : Fin {count}) : Bool :=
  {name}TwoStepGraph.rowMatches 144 {name}TwoStepSamples.columns state &&
    {name}TwoStepGraph.rowStable leftMask state
""")
    block_size = 6
    blocks = (count + block_size - 1) // block_size
    for b in range(blocks):
        print(f"""private theorem computed{b} : ∀ i : Fin {min(block_size, count - b*block_size)},
    checks ⟨{block_size*b} + i.val, by have := i.isLt; omega⟩ = true := by
  decide +kernel

private theorem block{b} (offset : Fin {block_size}) (inside : {block_size*b} + offset.val < {count}) :
    checks ⟨_, inside⟩ = true := by
  exact computed{b} ⟨offset.val, by omega⟩
""")
    print(f"private theorem checked (state : Fin {count}) : checks state = true := by")
    print(f"  apply endpoint_verify_blocks (blockSize := {block_size}) (by decide)")
    print("  intro ⟨b, bounded⟩")
    print("\n".join(grouped_cases("b", blocks)))
    for b in range(blocks):
        print(f"  · exact block{b}")
    print(f"""
def {name}TwoStepRecognizer : BoundaryMachine (Fin {classes}) (Fin 128) Bool :=
  {name}TwoStepGraph.compressed leftMask

def {name}TwoStepStart : Fin {classes} := {name}TwoStepGraph.code 0

theorem {name}_two_step_recognizer_exact (word : List (Fin 128)) :
    {name}TwoStepRecognizer.emit ({name}TwoStepRecognizer.run {name}TwoStepStart word) = true ↔
      TwoStepPlanarRight {name} word := by
  have tracks (state : Fin {count}) := checked state
  simp only [checks, Bool.and_eq_true] at tracks
  have accepts := {name}TwoStepGraph.compressed_correct 144 {name}TwoStepSamples.columns leftMask
    (packedEndpointBoundary 144 twoStepRightBoundary) (by decide +kernel) (by decide +kernel)
    (fun i => (tracks i).1) (fun i => (tracks i).2)
    0 rightMask_checked word
  rw [← leftMask_checked] at accepts
  change {name}TwoStepRecognizer.emit ({name}TwoStepRecognizer.run {name}TwoStepStart word) = _ at accepts
  exact (Iff.of_eq (congrArg (· = true) accepts)).trans ({name}TwoStepMachine_exact word)

private def enters : Array (List (Fin 128)) :=
  {grouped_list([str(list(word)) for word in starts], "#[", "]", 12)}

private def probes : List (List (Fin 128)) :=
  {grouped_list([str(list(probe)) for probe in probes], "[", "]", 12)}

private theorem profiles_distinct :
    ((List.finRange {classes}).map (fun i => recognitionProfiles {name}TwoStepRecognizer {name}TwoStepStart
      probes enters[i.val]!)).Nodup := by
  apply distinct_profiles_of_codes
  decide +kernel

theorem {name}_two_step_minimum (model : BoundaryMachine (Fin states) (Fin 128) Bool) (start : Fin states)
    (exactLanguage : ∀ word, model.emit (model.run start word) = true ↔ TwoStepPlanarRight {name} word) :
    {classes} ≤ states := by
  refine recognition_lower_bound_of_profiles {name}TwoStepRecognizer {name}TwoStepStart
    (fun i => enters[i.val]!) probes profiles_distinct model start ?_
  intro word
  exact Bool.eq_iff_iff.mpr ((exactLanguage word).trans ({name}_two_step_recognizer_exact word).symm)

end CVLab""")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rule", choices=[lean for _, lean, _ in RULES])
    parser.add_argument("--graph", action="store_true", help="emit quotient and minimality instead of local transitions")
    arguments = parser.parse_args()
    chosen = next(rule for _, lean, rule in RULES if lean == arguments.rule)
    (emit_graph if arguments.graph else emit_physical)(arguments.rule, chosen)
