import CVLab.ReachableFeedback

namespace CVLab.BoundaryMachine

/-- Each row records a seed or a predecessor with a smaller row index. -/
structure ReachCertificateRow (State Input : Type) where
  state : State
  origin : Option (Nat × Input)

variable {State Output : Type} {inputs : Nat} [DecidableEq State]
variable (machine : BoundaryMachine State (Fin inputs) Output)
variable (seeds : List State)
variable (table : Array (ReachCertificateRow State (Fin inputs)))
variable (locate : State → Option Nat)

def ReachCertificateContains (state : State) : Bool :=
  match (locate state).bind (fun i => table[i]?) with
  | none => false
  | some row => decide (row.state = state)

private theorem checkedReachContains (state : State)
    (found : ReachCertificateContains table locate state = true) : state ∈ table.toList.map ReachCertificateRow.state := by
  unfold ReachCertificateContains at found
  cases location : locate state with
  | none => simp [location] at found
  | some i =>
    rw [location] at found
    change (match table[i]? with | none => false | some row => decide (row.state = state)) = true at found
    cases entry : table[i]? with
    | none => simp [entry] at found
    | some row =>
      have reports : row.state = state := by simpa only [entry, decide_eq_true_eq] using found
      exact List.mem_map.mpr ⟨row, Array.mem_toList.mpr (Array.mem_of_getElem? entry), reports⟩

private def checkReachRow (i : Nat) (row : ReachCertificateRow State (Fin inputs)) : Bool :=
  (match row.origin with
    | none => decide (row.state ∈ seeds)
    | some (index, command) =>
      decide (index < i) && match table[index]? with
        | none => false
        | some prior => decide (machine.advance command prior.state = row.state)) &&
  (List.finRange inputs).all (fun command => ReachCertificateContains table locate (machine.advance command row.state))

@[nospecialize] def checkReachCertificate : Bool :=
  seeds.all (ReachCertificateContains table locate) &&
    (List.range table.size).all fun i =>
      match table[i]? with
      | none => false
      | some row => checkReachRow machine seeds table locate i row

/-- A checked table is exactly the reachable set. The lookup function is checked at every use. -/
theorem reachCertificate_exact (checked : checkReachCertificate machine seeds table locate = true) (state : State) :
    state ∈ table.toList.map ReachCertificateRow.state ↔ machine.ReachFrom seeds state := by
  simp only [checkReachCertificate, Bool.and_eq_true] at checked
  obtain ⟨hasSeeds, every⟩ := checked
  have tests (i : Nat) (row : ReachCertificateRow State (Fin inputs)) (entry : table[i]? = some row) :
      checkReachRow machine seeds table locate i row = true := by
    have size := (Array.getElem?_eq_some_iff.mp entry).choose
    have checked := List.all_eq_true.mp every i (List.mem_range.mpr size)
    simpa only [entry] using checked
  constructor
  · have everyReached : ∀ (i : Nat) (row : ReachCertificateRow State (Fin inputs)),
        table[i]? = some row → machine.ReachFrom seeds row.state := by
      intro i
      induction i using Nat.strongRecOn with
      | ind i earlier =>
        intro row entry
        have parent := tests i row entry
        simp only [checkReachRow, Bool.and_eq_true] at parent
        have ancestry := parent.1
        cases reference : row.origin with
        | none =>
          have member : row.state ∈ seeds := by simpa only [reference, decide_eq_true_eq] using ancestry
          exact ⟨row.state, member, [], rfl⟩
        | some pair =>
          obtain ⟨j, command⟩ := pair
          simp only [reference, Bool.and_eq_true, decide_eq_true_eq] at ancestry
          cases previous : table[j]? with
          | none => simp [previous] at ancestry
          | some ancestor =>
            have advances : machine.advance command ancestor.state = row.state := by
              simpa only [previous, decide_eq_true_eq] using ancestry.2
            exact advances ▸ reachFrom_next (earlier j ancestry.1 _ previous) command
    intro present
    obtain ⟨row, member, rfl⟩ := List.mem_map.mp present
    obtain ⟨i, entry⟩ := Array.mem_iff_getElem?.mp (Array.mem_toList.mp member)
    exact everyReached i row entry
  · apply machine.reachFrom_invariant seeds (· ∈ table.toList.map ReachCertificateRow.state)
    · intro seed given
      exact checkedReachContains table locate seed (List.all_eq_true.mp hasSeeds seed given)
    · intro state present command
      obtain ⟨row, member, rfl⟩ := List.mem_map.mp present
      obtain ⟨i, entry⟩ := Array.mem_iff_getElem?.mp (Array.mem_toList.mp member)
      have accepts := tests i row entry
      simp only [checkReachRow, Bool.and_eq_true] at accepts
      exact checkedReachContains table locate _ (List.all_eq_true.mp accepts.2 command (mem_finRange command))

end CVLab.BoundaryMachine
