import CVLab.HighLifeSeparatorSummary
import CVLab.HighLifeRowWiring
import CVLab.MiddleRowInterface

namespace CVLab.HighLifeRowBlocks.Clause.SummaryCapacity

def matrixBit (w : Fin (2^(l*r))) (i : Fin l) (j : Fin r) : Bool :=
  w.val.testBit (i.val*r+j.val)

@[nospecialize] def clauses (w : Fin (2^(l*r))) : List (Clause (Fin (l+r))) :=
  (List.finRange l).flatMap fun i => (List.finRange r).filterMap fun j =>
    if matrixBit w i j then some (.arrow (i.castAdd r) (j.natAdd l)) else none

/-- Set exactly one left name true and exactly one right name false.
    Any directed edge capable of rejecting the request is now unique. -/
def query (i : Fin l) (j : Fin r) : Fin (l+r) → Bool :=
  Fin.addCases (fun u => u == i) (fun v => v != j)

private theorem separate (w : Fin (2^(l*r))) (i : Fin l) (j : Fin r) :
    (clauses w).all (eval (query i j)) = true ↔ matrixBit w i j = false := by
  have members (c : Clause (Fin (l+r))) :
      c ∈ clauses w ↔ ∃ u : Fin l, ∃ v : Fin r,
        matrixBit w u v = true ∧ c = .arrow (u.castAdd r) (v.natAdd l) := by
    simp only [clauses,List.mem_flatMap,List.mem_filterMap,mem_finRange,true_and]
    constructor
    · rintro ⟨u,v,conditional⟩
      split at conditional
      · exact ⟨u,v,by assumption,(Option.some.inj conditional).symm⟩
      · contradiction
    · rintro ⟨u,v,yes,rfl⟩
      exact ⟨u,v,by simp [yes]⟩
  constructor
  · intro valid
    apply Bool.eq_false_iff.mpr
    intro wrong
    have term := List.all_eq_true.mp valid _ ((members _).mpr ⟨i,j,wrong,rfl⟩)
    simp [eval,query] at term
  · intro quiet
    apply List.all_eq_true.mpr
    intro c found
    obtain ⟨u,v,edge,rfl⟩ := (members c).mp found
    by_cases left : u = i
    · by_cases right : v = j
      · subst u v
        simp [quiet] at edge
      · simp [eval,query,right]
    · simp [eval,query,left]

def boundary (w : Fin (2^(l*r))) : Summary (l+r) := summarize (clauses w) id

theorem boundary_read (w : Fin (2^(l*r))) (i : Fin l) (j : Fin r) :
    (boundary w).check (query i j) = true ↔ matrixBit w i j = false := by
  rw [Summary.check_exact,boundary,summarize_models,← separate w i j]
  constructor
  · rintro ⟨full,good,same⟩
    exact (funext same : full = query i j) ▸ good
  · exact fun check => ⟨query i j,check,fun _ => rfl⟩

def fabric (w : Fin (2^(l*r))) (fallback : Fin (l+r)) : Fabric (Fin (l+r)) :=
  ⟨fallback,(clauses w).toArray⟩

theorem fabric_query (w : Fin (2^(l*r))) (fallback : Fin (l+r)) (i : Fin l) (j : Fin r) :
    ((fabric w fallback).history.all
      (fun obs => obs.accepts (fabric w fallback).name (query i j))) = (boundary w).check (query i j) := by
  rw [(fabric w fallback).accepts_exact]
  apply Bool.eq_iff_iff.mpr
  exact (separate w i j).trans (boundary_read w i j).symm

/-- An arbitrary decoder must distinguish all bipartite edge masks.
    No assumptions on arithmetic, locality, or linearity of the decoder are used. -/
theorem capacity (l r count : Nat) :
    (∃ (encode : Fin (2^(l*r)) → Fin count) (answer : Fin count → (Fin (l+r) → Bool) → Bool),
      ∀ w (i : Fin l) (j : Fin r),
        answer (encode w) (query i j) = (boundary w).check (query i j)) ↔
      2^(l*r) ≤ count := by
  constructor
  · rintro ⟨encode,answer,reads⟩
    apply finCode_card_le encode
    intro x y same
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases inside : k < l*r
    · have pos : 0 < r := by cases r <;> simp_all
      let i : Fin l := ⟨k/r,(Nat.div_lt_iff_lt_mul pos).mpr inside⟩
      let j : Fin r := ⟨k%r,Nat.mod_lt _ pos⟩
      have index : i.val*r+j.val = k := by
        change k/r*r+k%r = k
        rw [Nat.mul_comm]
        exact Nat.div_add_mod k r
      have found : (boundary x).check (query i j) = (boundary y).check (query i j) := by
        rw [← reads x i j,← reads y i j,same]
      have agrees := (boundary_read x i j).symm.trans
        ((by rw [found] : (boundary x).check (query i j) = true ↔
          (boundary y).check (query i j) = true).trans (boundary_read y i j))
      simp only [matrixBit,index] at agrees
      cases hx : x.val.testBit k <;> cases hy : y.val.testBit k <;> simp_all
    · have le := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt inside)
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt le)).trans
        (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le y.isLt le)).symm
  · intro enough
    let encode := fun w : Fin (2^(l*r)) => Fin.castLE enough w
    let answer := fun (key : Fin count) (value : Fin (l+r) → Bool) =>
      if valid : key.val < 2^(l*r) then (boundary (⟨key.val,valid⟩ : Fin (2^(l*r)))).check value else false
    refine ⟨encode,answer,fun w i j => ?_⟩
    have within : (encode w).val < 2^(l*r) := w.isLt
    simp only [answer,dif_pos within]
    rfl

end CVLab.HighLifeRowBlocks.Clause.SummaryCapacity
