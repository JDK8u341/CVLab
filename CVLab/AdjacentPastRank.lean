import CVLab.AdjacentPast
import CVLab.PackedWireLanguage
import CVLab.TensorRank

namespace CVLab

open BoundaryMachine

/-- For each possible left endpoint, ask whether the right endpoint can be empty
and whether the current seam report is zero on both sides. -/
def adjacentZeroSeamEndpoint (rule : Rule) (past : List AdjacentSeamLetter) (left : Fin 512) : Prop :=
  adjacentPastPossible rule past (left,0) ∧ adjacentSeamReport (left,0) = (0,0)

def adjacentZeroSeamRow (rule : Rule) (past : List AdjacentSeamLetter) : Nat :=
  if (0 : Fin 512) ∈ adjacentPastRight rule past then
    packStateSet ((adjacentPastLeft rule past).filter (adjacentPastLeftReport (0,0)))
  else 0

set_option exponentiation.threshold 512 in
theorem adjacentZeroSeamRow_bound (rule : Rule) (past : List AdjacentSeamLetter) :
    adjacentZeroSeamRow rule past < 2 ^ 512 := by
  unfold adjacentZeroSeamRow
  split
  · exact packStateSet_bound _
  · exact Nat.two_pow_pos 512

private theorem emptyRightSeam_zero : chainEastCounts (chainRawToWest 0) = 0 := by decide +kernel

theorem adjacentZeroSeamRow_exact (rule : Rule) (past : List AdjacentSeamLetter) (left : Fin 512) :
    rowObservation 512 (adjacentZeroSeamRow rule past) left = true ↔ adjacentZeroSeamEndpoint rule past left := by
  unfold adjacentZeroSeamEndpoint
  rw [adjacentPastPossible_iff]
  have localReport : adjacentSeamReport (left,0) = (0,0) ↔ chainToEast left = 0 := by
    simp only [adjacentSeamReport, Prod.mk.injEq, emptyRightSeam_zero, and_true]
  rw [localReport]
  by_cases yes : (0 : Fin 512) ∈ adjacentPastRight rule past
  · rw [adjacentZeroSeamRow, if_pos yes]
    simp only [rowObservation, packStateSet_bit, List.mem_filter,
      adjacentPastLeftReport, decide_eq_true_eq, Prod.fst, Prod.snd, yes, and_true]
    refine ⟨?_, fun found => ⟨left, found, rfl⟩⟩
    rintro ⟨state, found, code⟩
    exact Fin.ext code ▸ found
  · simp [adjacentZeroSeamRow, rowObservation, yes]

/-- Each feature has a fixed Boolean weight for each endpoint query. An encoder
may choose the feature values arbitrarily for a log, and the readout xors the
chosen feature rows. -/
def AdjacentLinearEndpointReadout (rule : Rule) (depth : Nat) (features : List Nat) : Prop :=
  ∀ past, past.length = depth → (∃ state, adjacentZeroSeamEndpoint rule past state) →
    rowSpan 512 features (rowObservation 512 (adjacentZeroSeamRow rule past))

theorem adjacentRank_of_checked (rule : Rule) (depth : Nat) (logs : List (List AdjacentSeamLetter))
    (basis : List PivotRow)
    (lengths : logs.all (fun past => past.length == depth) = true)
    (verified : verifyBasis 512 (logs.map (adjacentZeroSeamRow rule)) basis = true)
    (features : List Nat) (reads : AdjacentLinearEndpointReadout rule depth features) :
    basis.length ≤ features.length := by
  have triangularChecked : triangular 512 basis = true := by
    simp only [verifyBasis, Bool.and_eq_true] at verified
    exact verified.1.1
  apply rank_le_linear_features _ _ _ triangularChecked
  intro pivot found
  have source := (verifyBasis_span verified (rowObservation 512 pivot.row)).mpr
    (.generator ⟨pivot.row, List.mem_map.mpr ⟨pivot, found, rfl⟩, rfl⟩)
  apply rowSpan_trans ?_ source
  intro row inRows
  obtain ⟨past, present, rfl⟩ := List.mem_map.mp inRows
  by_cases reachable : ∃ state, adjacentZeroSeamEndpoint rule past state
  · exact reads past (beq_iff_eq.mp (List.all_eq_true.mp lengths past present)) reachable
  · have empty : rowObservation 512 (adjacentZeroSeamRow rule past) = zeroObservation := by
      funext state
      cases seen : rowObservation 512 (adjacentZeroSeamRow rule past) state
      · rfl
      · exact False.elim (reachable ⟨state, (adjacentZeroSeamRow_exact rule past state).mp seen⟩)
    rw [empty]
    exact .zero

/-- Each copy has its own seam log, and a joint query requires all local endpoints. -/
def parallelZeroSeamEndpoint (rule : Rule) :
    (logs : List (List AdjacentSeamLetter)) → Fin (512 ^ logs.length) → Prop
  | [], _ => True
  | past :: rest, state =>
    parallelZeroSeamEndpoint rule rest (tensorLeft (n := 512 ^ rest.length) (m := 512) state) ∧
      adjacentZeroSeamEndpoint rule past (tensorRight (n := 512 ^ rest.length) (m := 512) state)

def parallelZeroSeamRow (rule : Rule) : List (List AdjacentSeamLetter) → Nat
  | [] => 1
  | past :: rest => tensorRow (512 ^ rest.length) 512 (parallelZeroSeamRow rule rest) (adjacentZeroSeamRow rule past)

theorem parallelZeroSeamRow_exact (rule : Rule) (logs : List (List AdjacentSeamLetter))
    (state : Fin (512 ^ logs.length)) :
    rowObservation (512 ^ logs.length) (parallelZeroSeamRow rule logs) state = true ↔
      parallelZeroSeamEndpoint rule logs state := by
  induction logs with
  | nil =>
    have fits : state.val < 1 := state.isLt
    have value : state.val = 0 := by omega
    simp [parallelZeroSeamRow, parallelZeroSeamEndpoint, rowObservation, value]
  | cons past rest ih =>
    change rowObservation ((512 ^ rest.length) * 512)
      (tensorRow (512 ^ rest.length) 512 (parallelZeroSeamRow rule rest) (adjacentZeroSeamRow rule past)) state = true ↔ _
    rw [tensorRow_observation]
    simp only [tensorObservation, Bool.and_eq_true, ih, adjacentZeroSeamRow_exact, parallelZeroSeamEndpoint]

private theorem tensorRows_are_parallel (rule : Rule) (localLogs : List (List AdjacentSeamLetter)) (copies : Nat)
    (row : Nat) (listed : row ∈ tensorPowerRows 512 (localLogs.map (adjacentZeroSeamRow rule)) copies) :
    ∃ logs : List (List AdjacentSeamLetter), logs.length = copies ∧
      (∀ past ∈ logs, past ∈ localLogs) ∧ parallelZeroSeamRow rule logs = row := by
  induction copies generalizing row with
  | zero =>
    have eq : row = 1 := List.mem_singleton.mp listed
    exact ⟨[], rfl, by simp, eq.symm⟩
  | succ copies ih =>
    obtain ⟨previous, seen, mapped⟩ := List.mem_flatMap.mp listed
    obtain ⟨last, here, rfl⟩ := List.mem_map.mp mapped
    obtain ⟨past, member, rfl⟩ := List.mem_map.mp here
    obtain ⟨rest, length, legal, eq⟩ := ih previous seen
    refine ⟨past :: rest, by simp only [List.length_cons, length], ?_, ?_⟩
    · intro log found
      rcases List.mem_cons.mp found with rfl | more
      · exact member
      · exact legal log more
    · simp only [parallelZeroSeamRow, length, eq]

def ParallelLinearEndpointReadout (rule : Rule) (depth copies : Nat) (features : List Nat) : Prop :=
  ∀ logs : List (List AdjacentSeamLetter), logs.length = copies →
    (∀ past ∈ logs, past.length = depth) →
    (∃ state : Fin (512 ^ logs.length), parallelZeroSeamEndpoint rule logs state) →
    rowSpan (512 ^ copies) features (rowObservation (512 ^ copies) (parallelZeroSeamRow rule logs))

theorem parallelAdjacentRank_of_checked (rule : Rule) (depth : Nat) (localLogs : List (List AdjacentSeamLetter))
    (basis : List PivotRow)
    (lengths : localLogs.all (fun past => past.length == depth) = true)
    (verified : verifyBasis 512 (localLogs.map (adjacentZeroSeamRow rule)) basis = true)
    (copies : Nat) (features : List Nat) (reads : ParallelLinearEndpointReadout rule depth copies features) :
    basis.length ^ copies ≤ features.length := by
  apply tensorPower_linear_features _ _ _ verified copies features
  intro row listed
  obtain ⟨logs, rfl, chosen, rfl⟩ := tensorRows_are_parallel rule localLogs copies row listed
  by_cases reachable : ∃ state, parallelZeroSeamEndpoint rule logs state
  · exact reads logs rfl (fun past present => beq_iff_eq.mp (List.all_eq_true.mp lengths past (chosen past present))) reachable
  · have empty : rowObservation (512 ^ logs.length) (parallelZeroSeamRow rule logs) = zeroObservation := by
      funext state
      cases seen : rowObservation (512 ^ logs.length) (parallelZeroSeamRow rule logs) state
      · rfl
      · exact False.elim (reachable ⟨state, (parallelZeroSeamRow_exact rule logs state).mp seen⟩)
    rw [empty]
    exact .zero

end CVLab
