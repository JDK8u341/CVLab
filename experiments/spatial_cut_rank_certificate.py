"""Select a certified GF(2) cut-rank minor of the two-step planar language."""

import argparse

from corner_feedback import RULES
from cvlab.life import Rule
from lean_blocks import verify_blocks
from spatial_cut_conflicts import context_masks, transpose
from spatial_endpoint_automaton import grouped_list
from spatial_endpoint_duration import port_tables


def triangular(rows: list[int]) -> list[tuple[int, int, int]]:
    basis = {}
    for i, value in enumerate(rows):
        combination = 1 << i
        while value:
            leading = value.bit_length() - 1
            if leading not in basis:
                basis[leading] = (value, combination)
                break
            row, mask = basis[leading]
            value ^= row
            combination ^= mask
    return [(bit, *basis[bit]) for bit in sorted(basis, reverse=True)]


def sample(rule: Rule, width: int) -> tuple[list[tuple[int, ...]], list[tuple[int, ...]], list[int]]:
    left, right, tables = port_tables(rule, 2)
    prefixes = list(context_masks(right, tables).items())
    suffixes = context_masks(left, transpose(tables))
    rows = {mask: sum(1 << i for i, (p, _) in enumerate(prefixes) if p & mask) for mask in suffixes}
    chosen = []
    reduced = []
    for left_mask, row in rows.items():
        # A row passes this test exactly when it extends the span of the earlier
        # selected rows. The pivot columns then give a nonsingular minor.
        trial = triangular(reduced + [row])
        if len(trial) == len(reduced) + 1:
            reduced.append(row)
            chosen.append(left_mask)
            if len(chosen) == width:
                columns = [i for i, _, _ in trial]
                packed = [sum(((value >> bit) & 1) << j for j, bit in enumerate(columns)) for value in reduced]
                assert len(triangular(packed)) == width
                return [prefixes[i][1] for i in columns], [suffixes[m][::-1] for m in chosen], packed
    raise ValueError(f"unable to find an independent {width} by {width} minor")


def emit(name: str, rule: Rule) -> None:
    width = 64
    prefixes, suffixes, rows = sample(rule, width)
    mat = triangular(rows)
    filename = "Life" if name == "life" else "HighLife"
    prefix_code = grouped_list([str(list(word)) for word in prefixes], "#[", "]", 8)
    suffix_code = grouped_list([str(list(word)) for word in suffixes], "#[", "]", 8)
    row_code = grouped_list([hex(n) for n in rows], "#[", "]", 6)
    basis = grouped_list([f"⟨{p},{hex(r)},{hex(w)}⟩" for p, r, w in mat], "[", "]", 3)
    print(f"""import CVLab.Certificates.TwoStepSpatial{filename}Graph
import CVLab.CutObservationRank

namespace CVLab

set_option maxRecDepth 24000
set_option maxHeartbeats 45000000
set_option Elab.async false

def {name}CutRankPrefixes : Array (List (Fin 128)) :=
  {prefix_code}

private def suffixes : Array (List (Fin 128)) :=
  {suffix_code}

private def rows : Array Nat :=
  {row_code}

private def basis : List PivotRow :=
  {basis}

private def language (word : List (Fin 128)) : Bool :=
  {name}TwoStepRecognizer.emit ({name}TwoStepRecognizer.run {name}TwoStepStart word)

private def rowCheck (i : Fin {width}) : Bool :=
  decide (cutObservationRow language (fun p : Fin {width} => {name}CutRankPrefixes[p.val]!) suffixes[i.val]! = rows[i.val]!)
""")
    verify_blocks("rowsChecked", "rowCheck", width, 4)
    print(f"""private theorem rank_checked : verifyBasis {width}
    ((List.ofFn (fun i : Fin {width} => suffixes[i.val]!)).map
      (cutObservationRow language (fun p : Fin {width} => {name}CutRankPrefixes[p.val]!))) basis = true := by
  have exact (i : Fin {width}) := of_decide_eq_true (rowsChecked i)
  change ∀ i : Fin {width}, cutObservationRow language (fun p => {name}CutRankPrefixes[p.val]!) suffixes[i.val]! =
    rows[i.val]! at exact
  rw [show ((List.ofFn (fun i : Fin {width} => suffixes[i.val]!)).map
      (cutObservationRow language (fun p : Fin {width} => {name}CutRankPrefixes[p.val]!))) =
        List.ofFn (fun i : Fin {width} => rows[i.val]!) from by
      apply List.ext_getElem
      · simp
      · intro i first second
        simp only [List.getElem_map, List.getElem_ofFn]
        exact exact ⟨i, by simpa using second⟩]
  decide +kernel

/-- Any linear readout for the two-step planar language needs at least 64 features
on this finite sample, even for an arbitrary nonlinear feature encoder. -/
theorem {name}_two_step_cutRank_lower (observed : List (Fin 128) → Bool)
    (physical : ∀ word, observed word = true ↔ TwoStepPlanarRight {name} word)
    (features : List Nat)
    (reads : ∀ suffix : List (Fin 128), rowSpan {width} features
      (cutObservation observed (fun p : Fin {width} => {name}CutRankPrefixes[p.val]!) suffix)) :
    {width} ≤ features.length := by
  have same : observed = language := by
    funext w
    exact Bool.eq_iff_iff.mpr ((physical w).trans ({name}_two_step_recognizer_exact w).symm)
  have count : basis.length = {width} := rfl
  rw [same] at reads
  rw [← count]
  exact cutRank_le_linearReadout language _ _ basis features rank_checked (fun suffix _ => reads suffix)

end CVLab""")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rule", choices=("life", "highLife"))
    args = parser.parse_args()
    emit(args.rule, RULES[args.rule == "highLife"][2])
