import CVLab.SeamTreeTransfer
import CVLab.SeamParityObstruction

namespace CVLab.ContiguousSeam.CountTransfer

/-- Any inconsistent list of branch messages has an inconsistent
    subfamily with at most one excluded witness for each endpoint state. -/
theorem branch_conflict_core (accepts : Pair → Bool) (messages : List Message)
    (impossible : ¬ ∃ p, accepts p = true ∧ ∀ m ∈ messages, readMessage m p = true) :
    ∃ core : List Message, core.length ≤ 4 ∧ (∀ m ∈ core, m ∈ messages) ∧
      ¬ ∃ p, accepts p = true ∧ ∀ m ∈ core, readMessage m p = true := by
  have perState (p : Pair) (allowed : accepts p = true) : ∃ m ∈ messages, readMessage m p = false := by
    apply Classical.byContradiction
    intro no
    apply impossible
    refine ⟨p,allowed,?_⟩
    intro m present
    cases value : readMessage m p
    · exact (no ⟨m,present,value⟩).elim
    · rfl
  let witness (p : Pair) : Option Message :=
    if allowed : accepts p = true then some (Classical.choose (perState p allowed)) else none
  let core := seedOptions.filterMap witness
  refine ⟨core,List.length_filterMap_le _ _,?_,?_⟩
  · intro m included
    obtain ⟨p,_,chosen⟩ := List.mem_filterMap.mp included
    by_cases allowed : accepts p = true
    · have selected : Classical.choose (perState p allowed) = m := by
        simpa only [witness,dif_pos allowed,Option.some.injEq] using chosen
      rw [← selected]
      exact (Classical.choose_spec (perState p allowed)).1
    · simp only [witness,dif_neg allowed] at chosen
      contradiction
  · rintro ⟨p,allowed,passes⟩
    let m := Classical.choose (perState p allowed)
    have covered : p ∈ seedOptions := by
      rcases p with ⟨a,b⟩
      cases a <;> cases b <;> decide
    have listed : m ∈ core := List.mem_filterMap.mpr ⟨p,covered,by simp only [witness,dif_pos allowed,m]⟩
    have value := passes m listed
    rw [(Classical.choose_spec (perState p allowed)).2] at value
    contradiction

/-- All branches use one even-count triple. Each child rejects one
    distinct far endpoint of this bijective elementary edge. -/
def excludingBranches : List Pair → Branches
  | [] => .empty
  | rejected::rest =>
    .add [evenCount] (.node (fun p => decide (p ≠ rejected)) .empty) (excludingBranches rest)

def exclusionJunction (rejected : List Pair) : Junction :=
  .node (fun _ => true) (excludingBranches rejected)

theorem all_four_exclusions_conflict : (exclusionJunction seedOptions).feasible = false := by
  decide +kernel

theorem deleting_any_exclusion_resolves (p : Pair) :
    (exclusionJunction (seedOptions.erase p)).feasible = true := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> decide +kernel

end CVLab.ContiguousSeam.CountTransfer
