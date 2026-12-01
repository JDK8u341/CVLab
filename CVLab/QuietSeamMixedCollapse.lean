import CVLab.QuietSeamMixedBank
import CVLab.Stack

namespace CVLab.CausalColumnSeam.SecondCut

open QuietProbe (coverage coverage_iff)

private theorem later_row_clear (high : Bool) (line : Int → Bool) (rows : Int → Row) (y : Int)
    (cleared : ∀ j, y-1 ≤ j → j ≤ y+1 → QuietProbe.clearAt high (fun z => embedRow (rows z)) j = true) :
    clear high (window line y) (window rows y) = true := by
  apply (clear_exact high line rows y).mpr
  intro x ahead
  have windowClear : agreeWithin 1 (x,y) (step (probeRule high) (seed line rows)) emptyConfig := by
    intro p bounds
    rw [seed_paste]
    apply QuietProbe.first_quiet
    · omega
    · exact cleared p.2 (by omega) (by omega)
  change step (probeRule high) (step (probeRule high) (seed line rows)) (x,y) = false
  rw [step_local _ windowClear,step_empty _ (by cases high <;> decide)]
  rfl

/-- A late slot whose backward interval fits when the cut is moved one
    generation earlier. The observed time and cell are unchanged. -/
structure Promotable (span : Nat) where
  request : QuietProbe.Observation span
  leftFits : request.delay+1 ≤ request.center
  rightFits : request.center+(request.delay+1) < span

def Promotable.earlier (slot : Promotable span) : QuietProbe.Observation span :=
  ⟨slot.request.center,slot.request.delay+1,slot.request.live,slot.leftFits,slot.rightFits⟩

theorem Promotable.physical_iff (slot : Promotable span) (high : Bool) (origin : Int) (line : Int → Bool)
    (rows : Int → Row)
    (cleared : ∀ j, slot.earlier.inCone origin j → QuietProbe.clearAt high (fun z => embedRow (rows z)) j = true) :
    firstPhysical slot.earlier high origin line rows ↔ physical slot.request high origin line rows := by
  have later : ∀ j, slot.request.inCone origin j → clear high (window line j) (window rows j) = true := by
    intro j inside
    apply later_row_clear
    intro z lo hi
    apply cleared
    unfold QuietProbe.Observation.inCone at inside ⊢
    simp only [earlier,Int.natCast_add,Int.natCast_one]
    omega
  unfold firstPhysical QuietProbe.Observation.physical physical
  rw [and_iff_right cleared,and_iff_right later]
  rw [← east_exact _ _ _ (fun _ => false),← seed_paste]
  simp only [earlier]
  have time : slot.request.delay+1+1 = 2+slot.request.delay := by omega
  have column : ((slot.request.delay+1 : Nat) : Int)+1 = 2+(slot.request.delay : Int) := by omega
  rw [time,column]

def solveFirst (high : Bool) (origin : Int) (line : Int → Bool) (queries : List (QuietProbe.Observation span)) : Bool :=
  hasScore (scan (firstChecks high origin line queries) span)

theorem solveFirst_exact (high : Bool) (origin : Int) (line : Int → Bool) (queries : List (QuietProbe.Observation span)) :
    solveFirst high origin line queries = true ↔ ∃ rows, ∀ q ∈ queries, firstPhysical q high origin line rows := by
  rw [solveFirst,hasScore_scan]
  constructor
  · rintro ⟨stream,h⟩
    let rows := placeRows origin span stream
    have same := run_congr (firstChecks high origin line queries) span _ _ (sample_placed origin span stream)
    exact ⟨rows,fun q mem => (firstPhysical_exact q high origin line rows).mpr
      ((runFirst_exact high origin line queries _).mp (same.symm ▸ h) q mem)⟩
  · rintro ⟨rows,h⟩
    exact ⟨sampledRows origin rows,(runFirst_exact high origin line queries _).mpr
      (fun q mem => (firstPhysical_exact q high origin line rows).mp (h q mem))⟩

/-- The scalar search is sufficient when every late slot's wider, earlier
    clearance interval is covered by the original early slots. -/
theorem mixed_eq_first_of_cover (early : List (QuietProbe.Observation span)) (late : List (Promotable span))
    (cover : ∀ slot ∈ late, ∀ i, slot.earlier.lo ≤ i → i ≤ slot.earlier.hi → coverage early i = true)
    (high : Bool) (origin : Int) (line : Int → Bool) :
    (MixedBank.mk early (late.map Promotable.request)).accepts high origin line =
      solveFirst high origin line (early ++ late.map Promotable.earlier) := by
  apply Bool.eq_iff_iff.mpr
  rw [MixedBank.accepts_exact,solveFirst_exact]
  apply exists_congr
  intro rows
  have reductions (old : ∀ q ∈ early, firstPhysical q high origin line rows) (slot : Promotable span) (mem : slot ∈ late) :
      firstPhysical slot.earlier high origin line rows ↔ physical slot.request high origin line rows := by
    apply slot.physical_iff
    apply (slot.earlier.quantify_cone origin (fun j => QuietProbe.clearAt high (fun z => embedRow (rows z)) j = true)).mpr
    intro i lo hi
    obtain ⟨q,atEarly,bounds⟩ := (coverage_iff early i).mp (cover slot mem i lo hi)
    exact (old q atEarly).1 _ ((q.inCone_index origin i).mpr bounds)
  change ((∀ q ∈ early, firstPhysical q high origin line rows) ∧
    (∀ q ∈ late.map Promotable.request, physical q high origin line rows)) ↔ _
  simp only [List.mem_append,List.forall_mem_map]
  constructor
  · rintro ⟨old,extra⟩ q mem
    rcases mem with inEarly|inLate
    · exact old q inEarly
    · obtain ⟨slot,h,rfl⟩ := List.mem_map.mp inLate
      exact (reductions old slot h).mpr (extra slot h)
  · intro all
    have old : ∀ q ∈ early, firstPhysical q high origin line rows := fun q mem => all q (.inl mem)
    exact ⟨old,fun slot mem => (reductions old slot mem).mp (all _ (.inr (List.mem_map.mpr ⟨slot,mem,rfl⟩)))⟩

end CVLab.CausalColumnSeam.SecondCut
