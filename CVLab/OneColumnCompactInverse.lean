import CVLab.OneColumnReadoutParity
import CVLab.OneColumnRunSurvival

namespace CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns.Inverse

/-- A long-time witness can specify its two endpoints without materializing
    the input rows. -/
inductive Seed where
  | empty
  | finite (origin : Int) (input : List Bool)
  | interval (lo hi : Int)

def Seed.line : Seed → Line
  | .empty => BlankWestRuns.empty
  | .finite origin input => tape origin input
  | .interval lo hi => BlankWestRuns.interval lo hi

def startAt (origin : Int) (time padding : Nat) : Int :=
  origin-(time : Int)+(padding : Int)

def endAt (origin : Int) (height time padding : Nat) : Int :=
  origin+(height : Int)+(time : Int)-1-(padding : Int)

def paddingPairs (budget : Nat) : List (Nat × Nat) :=
  (List.range (budget+1)).flatMap fun left => (List.range (budget+1-left)).map (left,·)

theorem paddingPairs_exact (budget left right : Nat) :
    (left,right) ∈ paddingPairs budget ↔ left+right ≤ budget := by
  simp only [paddingPairs,List.mem_flatMap,List.mem_range,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨a,fits,b,short,rfl,rfl⟩
    omega
  · intro bound
    exact ⟨left,by omega,right,by omega,rfl,rfl⟩

theorem paddingPairs_length_le (budget : Nat) :
    (paddingPairs budget).length ≤ (budget+1)*(budget+1) := by
  unfold paddingPairs
  rw [List.length_flatMap]
  simp only [List.length_map,List.length_range]
  have sumBound (indices : List Nat) :
      (indices.map (fun left => budget+1-left)).sum ≤ indices.length*(budget+1) := by
    induction indices with
    | nil => simp
    | cons left rest prior =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      have bound : budget+1-left ≤ budget+1 := Nat.sub_le _ _
      omega
  simpa only [List.length_range] using sumBound (List.range (budget+1))

private def pairs (height : Nat) : List (Nat × Nat) := paddingPairs (height+14)

private theorem pairs_exact (height left right : Nat) :
    (left,right) ∈ pairs height ↔ left+right ≤ height+14 :=
  paddingPairs_exact (height+14) left right

def candidateCount (height : Nat) : Nat := (pairs height).length

theorem candidateCount_le (height : Nat) : candidateCount height ≤ (height+15)*(height+15) :=
  paddingPairs_length_le (height+14)

private def intervalCheck (time : Nat) (origin : Int) (requests : List Check) (choice : Nat × Nat) : Bool :=
  checkRows (phasePredict time (startAt origin time choice.1) (endAt origin requests.length time choice.2))
    origin requests

private def wideCheck (time : Nat) (origin : Int) (requests : List Check) : Option Seed :=
  if checkRows (empty,empty) origin requests then some .empty
  else ((pairs requests.length).find? (intervalCheck time origin requests)).map fun (left,right) =>
    .interval (startAt origin time left) (endAt origin requests.length time right)


/-- The padded solver covers short times. At long times at most one live
    terminal can contribute, so only two bounded gap indices are searched. -/
def solveCompact (time : Nat) (origin : Int) (requests : List Check) : Option Seed :=
  if 2*time ≤ requests.length+27 then
    (solve time requests).map (.finite (origin-(time : Int)))
  else wideCheck time origin requests

def Large (time : Nat) (piece : Piece) : Prop :=
  2*(time : Int)-3 ≤ piece.hi-piece.lo+1

private theorem small_dark (lower time : Nat) (ordered : lower ≤ time)
    (piece : Piece) (small : ¬ Large lower piece)
    (row : Int) (offset : Fin 2) : piece.output time row offset = false := by
  unfold Piece.output
  rw [predict_exact,short_run_empty_sharp time _ _ (by unfold Large at small; omega)]
  cases offset using Fin.cases <;> rfl

theorem unique_large (frame : Frame low high) (time : Nat)
    (width : high-low+1+5 < 4*(time : Int))
    {a b : Piece} (first : a ∈ frame.pieces) (second : b ∈ frame.pieces)
    (largeA : Large time a) (largeB : Large time b) : a = b := by
  by_cases same : a = b
  · exact same
  · have endsA := frame.contained a first
    have endsB := frame.contained b second
    have spaced := pair_separated frame.separated first second same
    unfold Large at largeA largeB
    unfold Piece.Before at spaced
    rcases spaced with forward|backward <;> omega

theorem all_dark (lower time : Nat) (ordered : lower ≤ time) (pieces : List Piece)
    (short : ∀ piece ∈ pieces, ¬ Large lower piece) (row : Int) (offset : Fin 2) :
    listOutput pieces time row offset = false := by
  apply Bool.eq_false_iff.mpr
  rintro lit
  obtain ⟨piece,member,shows⟩ := List.any_eq_true.mp lit
  rw [small_dark lower time ordered piece (short piece member)] at shows
  cases shows

theorem only_large (frame : Frame low high) (lower time : Nat)
    (width : high-low+1+5 < 4*(lower : Int)) (ordered : lower ≤ time)
    (piece : Piece) (listed : piece ∈ frame.pieces) (large : Large lower piece) (row : Int) (offset : Fin 2) :
    listOutput frame.pieces time row offset = piece.output time row offset := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro lit
    obtain ⟨other,member,shows⟩ := List.any_eq_true.mp lit
    by_cases big : Large lower other
    · have same := unique_large frame lower width listed member large big
      simpa only [same] using shows
    · rw [small_dark lower time ordered other big] at shows
      cases shows
  · intro lit
    exact List.any_eq_true.mpr ⟨piece,listed,lit⟩

theorem track_pair (time : Nat) (pieces : List Piece) (valid : pieces.Pairwise Piece.Before)
    (tracks : Line × Line)
    (reads : ∀ row offset, listOutput pieces time row offset = paired tracks.1 tracks.2 row offset) :
    run time empty (listSeed pieces) = tracks := by
  apply Prod.ext <;> funext y
  · exact (listOutput_exact pieces valid time y 0).symm.trans (reads y 0)
  · exact (listOutput_exact pieces valid time y 1).symm.trans (reads y 1)

private theorem wideCheck_complete (time : Nat) (origin : Int) (requests : List Check)
    (long : requests.length+27 < 2*time) (fits : Fits time origin requests) :
    (wideCheck time origin requests).isSome = true := by
  obtain ⟨input,solved⟩ := Option.isSome_iff_exists.mp ((solve_exact time requests origin).mpr fits)
  obtain ⟨length,accepted⟩ := solve_witness time requests input solved origin
  let low := origin-(time : Int)
  let frame := compile low input
  have width : low+((input.length-1 : Nat) : Int)-low+1 ≤ (requests.length : Int)+2*(time : Int) := by
    omega
  rw [← compile_seed] at accepted
  change checkRows (run time empty (listSeed frame.pieces)) origin requests = true at accepted
  unfold wideCheck
  split
  · rfl
  · rename_i needsLight
    have someLarge : ∃ a ∈ frame.pieces, Large time a := by
      apply Classical.byContradiction
      intro missing
      have noLight := track_pair time frame.pieces frame.separated (empty,empty) (by
        intro y offset
        rw [all_dark time time (Nat.le_refl _) frame.pieces (fun p member big => missing ⟨p,member,big⟩)]
        cases offset using Fin.cases <;> rfl)
      rw [noLight] at accepted
      exact needsLight accepted
    obtain ⟨piece,listed,large⟩ := someLarge
    have retained := track_pair time frame.pieces frame.separated
      (predict time piece.lo piece.hi) (only_large frame time time (by omega) (Nat.le_refl _) piece listed large)
    rw [retained, predict_exact] at accepted
    obtain ⟨loBound,hiBound⟩ := frame.contained piece listed
    have hiLimit : piece.hi ≤ origin+(requests.length : Int)+(time : Int)-1 := by dsimp [low] at hiBound; omega
    let left := (piece.lo-low).toNat
    let right := (origin+(requests.length : Int)+(time : Int)-1-piece.hi).toNat
    have padded : left+right ≤ requests.length+14 := by
      unfold Large at large
      dsimp [left,right,low] at *
      omega
    have snappedLo : startAt origin time left = piece.lo := by dsimp [startAt,left,low] at *; omega
    have snappedHi : endAt origin requests.length time right = piece.hi := by dsimp [endAt,right]; omega
    have canChoose : intervalCheck time origin requests (left,right) = true := by
      simp only [intervalCheck,snappedLo,snappedHi,phasePredict_exact]
      exact accepted
    rw [Option.isSome_map',List.find?_isSome]
    exact ⟨(left,right),(pairs_exact _ _ _).mpr padded,canChoose⟩

private theorem wideCheck_sound (time : Nat) (origin : Int) (requests : List Check)
    (seed : Seed) (solved : wideCheck time origin requests = some seed) :
    checkRows (run time empty seed.line) origin requests = true := by
  unfold wideCheck at solved
  split at solved
  · rename_i passes
    rcases Option.some.inj solved with rfl
    rw [show Seed.line .empty = empty from rfl,empty_fixed]
    exact passes
  · obtain ⟨⟨left,right⟩,chosen,rfl⟩ := Option.map_eq_some'.mp solved
    have passed := List.find?_some chosen
    unfold intervalCheck at passed
    rwa [phasePredict_exact] at passed

theorem solveCompact_replays (time : Nat) (origin : Int) (requests : List Check) (seed : Seed)
    (solved : solveCompact time origin requests = some seed) :
    checkRows (run time empty seed.line) origin requests = true := by
  unfold solveCompact at solved
  split at solved
  · obtain ⟨input,chosen,rfl⟩ := Option.map_eq_some'.mp solved
    exact (solve_witness time requests input chosen origin).2
  · exact wideCheck_sound time origin requests seed solved

theorem solveCompact_exact (time : Nat) (origin : Int) (requests : List Check) :
    (solveCompact time origin requests).isSome = true ↔ Fits time origin requests := by
  constructor
  · intro yes
    obtain ⟨seed,picked⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨seed.line,solveCompact_replays time origin requests seed picked⟩
  · intro fits
    unfold solveCompact
    split
    · rw [Option.isSome_map']
      exact (solve_exact time requests origin).mpr fits
    · rename_i large
      exact wideCheck_complete time origin requests (by omega) fits

theorem solveCompact_physical (high : Bool) (column : Int) (time : Nat) (origin : Int)
    (requests : List Check) :
    (solveCompact time origin requests).isSome = true ↔ PhysicalFits high column time origin requests :=
  (solveCompact_exact time origin requests).trans (fits_iff_physical high column time origin requests)

theorem solveCompact_replays_planar (high : Bool) (column : Int) (time : Nat) (origin : Int)
    (requests : List Check) (seed : Seed) (solved : solveCompact time origin requests = some seed) :
    checkRows (physicalTracks high (installs column seed.line) column time) origin requests = true := by
  have eastBlank (p : Point) (outside : column+1 < p.1) : installs column seed.line p = false :=
    if_neg (by omega)
  have westBlank (y : Int) : installs column seed.line (column,y) = false :=
    if_neg (by simp; omega)
  rw [tracks_exact high _ column time eastBlank westBlank]
  simpa only [installs,if_pos rfl] using solveCompact_replays time origin requests seed solved


theorem grow_four (time : Nat) (positive : 0 < time) (lo hi : Int) (fits : lo+1 ≤ hi) :
    run (time+4) empty (interval (lo-4) (hi+4)) = run time empty (interval lo hi) := by
  have clock : time+4 = 1+(4+(time-1)) := by omega
  have core := run_add 4 (time-1) (interval (lo-4+1) (hi+4-1)) (interval (lo-4+1) (hi+4-1))
  rw [interval_step_four _ _ (by omega),
    show lo-4+1+4 = lo+1 by omega,show hi+4-1-4 = hi-1 by omega] at core
  rw [clock,run_add 1 (4+(time-1)),first_interval,core]
  have shorter := run_add 1 (time-1) empty (interval lo hi)
  rw [first_interval,show 1+(time-1) = time by omega] at shorter
  exact shorter.symm

private theorem intervalCheck_grow (time : Nat) (origin : Int) (requests : List Check)
    (long : requests.length+27 < 2*time) (choice : Nat × Nat)
    (listed : choice ∈ pairs requests.length) :
    intervalCheck (time+4) origin requests choice = intervalCheck time origin requests choice := by
  rcases choice with ⟨left,right⟩
  have total := (pairs_exact requests.length left right).mp listed
  have first : startAt origin (time+4) left = startAt origin time left-4 := by unfold startAt; omega
  have last : endAt origin requests.length (time+4) right = endAt origin requests.length time right+4 := by
    unfold endAt
    omega
  have fits : startAt origin time left+1 ≤ endAt origin requests.length time right := by
    unfold startAt endAt
    omega
  unfold intervalCheck
  simp only [phasePredict_exact,first,last]
  rw [grow_four _ (by omega) _ _ fits]

theorem solveCompact_period_four (time : Nat) (origin : Int) (requests : List Check)
    (long : requests.length+27 < 2*time) :
    (solveCompact (time+4) origin requests).isSome = (solveCompact time origin requests).isSome := by
  unfold solveCompact
  rw [if_neg (by omega),if_neg (by omega)]
  unfold wideCheck
  split
  · rfl
  · simp only [Option.isSome_map']
    apply Bool.eq_iff_iff.mpr
    simp only [List.find?_isSome]
    exact ⟨fun ⟨choice,listed,accepted⟩ =>
      ⟨choice,listed,(intervalCheck_grow time origin requests long choice listed).symm.trans accepted⟩,
      fun ⟨choice,listed,accepted⟩ =>
      ⟨choice,listed,(intervalCheck_grow time origin requests long choice listed).trans accepted⟩⟩

/-- For sufficiently late times, the entire fixed-height feasible language
    repeats with period four in both physical rules. -/
theorem physical_period_four (high : Bool) (column : Int) (time : Nat) (origin : Int) (requests : List Check)
    (long : requests.length+27 < 2*time) :
    PhysicalFits high column (time+4) origin requests ↔ PhysicalFits high column time origin requests := by
  rw [← solveCompact_physical high column (time+4),← solveCompact_physical high column time,
    solveCompact_period_four time origin requests long]


theorem physical_period_blocks (high : Bool) (column : Int) (time cycles : Nat) (origin : Int)
    (requests : List Check) (long : requests.length+27 < 2*time) :
    PhysicalFits high column (time+4*cycles) origin requests ↔ PhysicalFits high column time origin requests := by
  induction cycles with
  | zero => simp
  | succ cycles prior =>
    rw [show time+4*(cycles+1) = time+4*cycles+4 by omega]
    exact (physical_period_four high column (time+4*cycles) origin requests (by omega)).trans prior

/-- Two rows can tell apart late times of the same parity. -/
def phaseSeparator : List Check :=
  [fun pair => !pair.1 && !pair.2, fun pair => pair.1 && pair.2]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem phaseSeparator_base :
    (solveCompact 17 0 phaseSeparator).isSome = true ∧ (solveCompact 19 0 phaseSeparator).isSome = false := by
  decide +kernel

theorem period_two_fails (high : Bool) (column : Int) (cycles : Nat) :
    PhysicalFits high column (17+4*cycles) 0 phaseSeparator ∧
      ¬ PhysicalFits high column (19+4*cycles) 0 phaseSeparator := by
  rw [physical_period_blocks high column 17 cycles 0 phaseSeparator (by decide),
    physical_period_blocks high column 19 cycles 0 phaseSeparator (by decide),
    ← solveCompact_physical high column 17,← solveCompact_physical high column 19,
    phaseSeparator_base.1,phaseSeparator_base.2]
  decide

end CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns.Inverse
