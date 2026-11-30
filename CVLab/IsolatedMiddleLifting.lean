import CVLab.IsolatedMiddleOutputs
import CVLab.MiddleRowReachability
import CVLab.RankDimension

namespace CVLab

theorem middleRowState_isolated_reachable {width : Nat} (state : MiddleRowState width) :
    ∃ lower upper : Int → Bool, ∀ (rule : Rule), (rule = life ∨ rule = highLife) →
      step rule (separatedRows lower upper) =
        middleRows (fun _ => false) (readBits state.val) (fun _ => false) := by
  let word := List.ofFn fun i : Fin width => state.val.testBit i.val
  obtain ⟨lower,upper,_,_,reached⟩ := synthIsolatedMiddleRows_correct word
  refine ⟨lower,upper,fun rule supported => ?_⟩
  rw [reached rule supported, isolatedMiddle_as_threeRows, finiteRowWord_mask state]

/-- Observe the next lower-row site after a quiet snapshot. The possible initially isolated
    rows have L+2 sites, leaving exactly L observed interior columns. -/
def isolatedMiddleRead (rule : Rule) {interior : Nat} (site : Fin interior) :
    Observation (MiddleRowState (interior+2)) := fun state =>
  step rule (middleRows (fun _ => false) (readBits state.val) (fun _ => false)) ((site.val : Int)+1,0)

private def isolatedObservationProbe {interior : Nat} (site : Fin interior) : MiddleRowState (interior+2) :=
  ⟨packBits (fun i => decide (site.val ≤ i ∧ i ≤ site.val+2)) 0 (interior+2), packBits_bound _ _⟩

private theorem isolatedObservationProbe_detects (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {interior : Nat} (a b : Fin interior) :
    isolatedMiddleRead rule b (isolatedObservationProbe a) = decide (a = b) := by
  rw [isolatedMiddleRead, (isolatedMiddle_visible_next rule supported _ _).1]
  have probeBit (i : Nat) (inside : i < interior + 2) :
      readBits (isolatedObservationProbe a).val (i : Int) = decide (a.val ≤ i ∧ i ≤ a.val+2) := by
    simp [isolatedObservationProbe, readBits_nat, testBit_packBits, inside]
  have west : (b.val : Int)+1-1 = (b.val : Int) := by omega
  have middle : (b.val : Int)+1 = ((b.val+1 : Nat) : Int) := by omega
  have east : (b.val : Int)+1+1 = ((b.val+2 : Nat) : Int) := by omega
  simp only [erodeRow, rowLiveTriple, west, east]
  rw [probeBit b.val (by have := b.isLt; omega)]
  have center : readBits (isolatedObservationProbe a).val ((b.val : Int)+1) =
      decide (a.val ≤ b.val+1 ∧ b.val+1 ≤ a.val+2) := by
    rw [middle]
    exact probeBit (b.val+1) (by have := b.isLt; omega)
  rw [center, probeBit (b.val+2) (by have := b.isLt; omega)]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true_iff, decide_eq_true_eq, Fin.ext_iff]
  omega

private def isolatedPivot (rule : Rule) {interior : Nat} (i : Fin interior) : PivotRow :=
  ⟨(isolatedObservationProbe i).val, tabulate (isolatedMiddleRead rule i),0⟩

private theorem isolatedPivots_triangular (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {interior : Nat} (items : List (Fin interior)) (distinct : items.Nodup) :
    triangular (2^(interior+2)) (items.map (isolatedPivot rule)) = true := by
  induction items with
  | nil => rfl
  | cons head tail ih =>
    have separation := List.pairwise_cons.mp distinct
    have fits : (isolatedPivot rule head).pivot < 2^(interior+2) := (isolatedObservationProbe head).isLt
    have onDiagonal : (isolatedPivot rule head).row.testBit (isolatedPivot rule head).pivot = true := by
      change rowObservation (2^(interior+2)) (tabulate (isolatedMiddleRead rule head))
        (isolatedObservationProbe head) = true
      rw [tabulate_observation, isolatedObservationProbe_detects rule supported]
      simp
    have beyond : (tail.map (isolatedPivot rule)).all
        (fun q => !q.row.testBit (isolatedPivot rule head).pivot) = true := by
      apply List.all_eq_true.mpr
      intro q included
      obtain ⟨i,found,rfl⟩ := List.mem_map.mp included
      change (!(rowObservation (2^(interior+2)) (tabulate (isolatedMiddleRead rule i))
        (isolatedObservationProbe head))) = true
      rw [tabulate_observation, isolatedObservationProbe_detects rule supported]
      simp [separation.1 i found]
    simp only [List.map_cons, triangular, Bool.and_eq_true_iff, decide_eq_true_eq]
    exact ⟨⟨⟨fits,onDiagonal⟩,beyond⟩,ih separation.2⟩

/-- For the quiet reachable family, observing every interior column one step later
    has GF(2) dimension exactly equal to the number of interior columns. -/
theorem isolatedMiddle_linear_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (interior : Nat) :
    (∃ features : List Nat, features.length = interior ∧ ∀ site : Fin interior,
      rowSpan (2^(interior+2)) features (isolatedMiddleRead rule site)) ∧
    ∀ features : List Nat,
      (∀ site : Fin interior, rowSpan (2^(interior+2)) features (isolatedMiddleRead rule site)) →
        interior ≤ features.length := by
  constructor
  · refine ⟨(List.finRange interior).map (fun i => tabulate (isolatedMiddleRead rule i)), by simp, ?_⟩
    intro i
    exact .generator ⟨tabulate (isolatedMiddleRead rule i),List.mem_map.mpr ⟨i,mem_finRange i,rfl⟩,
      (tabulate_observation _).symm⟩
  · intro features reads
    let basis := (List.finRange interior).map (isolatedPivot rule)
    have triangles : triangular (2^(interior+2)) basis = true :=
      isolatedPivots_triangular rule supported _ (finRange_distinct _)
    have lower := rank_le_linear_features (2^(interior+2)) basis features triangles
    have allRows (row : PivotRow) (listed : row ∈ basis) :
        rowSpan (2^(interior+2)) features (rowObservation (2^(interior+2)) row.row) := by
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp listed
      change rowSpan (2^(interior+2)) features (rowObservation _ (tabulate (isolatedMiddleRead rule i)))
      rw [tabulate_observation]
      exact reads i
    simpa [basis] using lower allRows

end CVLab
