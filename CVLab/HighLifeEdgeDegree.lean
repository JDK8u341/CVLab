import CVLab.HighLifeBatchedParity
import CVLab.FiniteSeedDegree

namespace CVLab.UniformRows.PackedParity

open BooleanInteraction

/-- Read the surviving positions in their physical order after omitting two. -/
def keptSlot {n : Nat} (lo hi : Fin n) (order : lo.val < hi.val) (small : Fin (n-2)) : Fin n :=
  ⟨if small.val < lo.val then small.val else if small.val+1 < hi.val then small.val+1 else small.val+2,by
    have fits := small.isLt
    split
    · omega
    · split <;> omega⟩

def twoBlank {n : Nat} (lo hi : Fin n) (order : lo.val < hi.val) (i : Fin n) : Option (Fin (n-2)) :=
  if apart : i ≠ lo ∧ i ≠ hi then
    some ⟨if i.val < lo.val then i.val else if i.val < hi.val then i.val-1 else i.val-2,by
      have fits := i.isLt
      have a : i.val ≠ lo.val := fun eq => apart.1 (Fin.ext eq)
      have b : i.val ≠ hi.val := fun eq => apart.2 (Fin.ext eq)
      have last := hi.isLt
      split
      · omega
      · split <;> omega⟩
  else none

private theorem selected_then_kept {n : Nat} (lo hi i : Fin n) (order : lo.val < hi.val)
    (apart : i ≠ lo ∧ i ≠ hi) :
    (twoBlank lo hi order i).map (keptSlot lo hi order) = some i := by
  simp only [twoBlank,dif_pos apart,Option.map_some]
  apply congrArg some
  apply Fin.ext
  have first : i.val ≠ lo.val := fun eq => apart.1 (Fin.ext eq)
  have second : i.val ≠ hi.val := fun eq => apart.2 (Fin.ext eq)
  simp only [keptSlot,Fin.val_mk]
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

def pairSlice {n : Nat} (lo hi : Fin n) (order : lo.val < hi.val)
    (f : (Fin n → Bool) → Bool) (input : Fin (n-2) → Bool) : Bool :=
  f fun i => (twoBlank lo hi order i).elim false input

private theorem pairSlice_reindex {n : Nat} (lo hi : Fin n) (order : lo.val < hi.val)
    (f : (Fin n → Bool) → Bool) (input : Fin n → Bool) :
    pairSlice lo hi order f (input ∘ keptSlot lo hi order) = f (masked [hi,lo] input) := by
  apply congrArg f
  funext i
  by_cases apart : i ≠ lo ∧ i ≠ hi
  · have kept := selected_then_kept lo hi i order apart
    have notMasked : ¬ (i = hi ∨ i = lo) := fun either => either.elim apart.2 apart.1
    simp only [masked,List.mem_cons,List.not_mem_nil,or_false,if_neg notMasked]
    change (twoBlank lo hi order i).elim false (input ∘ keptSlot lo hi order) = input i
    cases picked : twoBlank lo hi order i with
    | none => simp [picked] at kept
    | some j =>
      have atI : keptSlot lo hi order j = i := by simpa [picked] using kept
      simp [atI]
  · have atEnd : i ∈ [hi,lo] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      by_cases same : i = lo
      · exact Or.inr same
      · exact Or.inl (Classical.byContradiction (fun other => apart ⟨same,other⟩))
    simp only [pairSlice,twoBlank,dif_neg apart,Option.elim_none,masked,if_pos atEnd]

theorem pair_even_degree {n : Nat} (lo hi : Fin n) (order : lo.val < hi.val) (f : (Fin n → Bool) → Bool)
    (even : seedCoefficient (pairSlice lo hi order f) = false) :
    SlotDegree (State := fun _ : Fin n => Bool) (n-3) (fun input => f (masked [hi,lo] input)) := by
  have bound := reindex (keptSlot lo hi order) (even_seed_degree (n-2) _ even)
  have eq : (fun input => pairSlice lo hi order f (input ∘ keptSlot lo hi order)) =
      (fun input => f (masked [hi,lo] input)) := funext (pairSlice_reindex lo hi order f)
  change SlotDegree (n-2-1) (fun input => pairSlice lo hi order f (input ∘ keptSlot lo hi order)) at bound
  rw [eq,show n-2-1 = n-3 by omega] at bound
  exact bound

def degreeCandidateParity {time : Nat} (lo hi : Fin (2*time+1)) (order : lo.val < hi.val) : Bool :=
  certificate time (2*time+1-2) (twoBlank lo hi order)

theorem degreeCandidateParity_exact {time : Nat} (lo hi : Fin (2*time+1)) (order : lo.val < hi.val) :
    degreeCandidateParity lo hi order = seedCoefficient (pairSlice lo hi order (windowReadout true time)) :=
  certificate_semantics _ _ _

/-- Checking four zero coefficients is sufficient to rule out every
    interaction using all but two original positions. -/
theorem degree_of_zero_candidates (time : Nat) (large : 2 ≤ time)
    (even : ∀ i j : Fin (2*time+1), (i.val = 0 ∨ i.val = 1) → (j.val = 2*time ∨ j.val = 2*time-1) →
      ∀ order : i.val < j.val, degreeCandidateParity i j order = false) :
    SlotDegree (State := fun _ : Fin (2*time+1) => Bool) (2*time-2) (windowReadout true time) := by
  apply high_degree_of_edge_slices time _ large
  intro i j left right
  have order : i.val < j.val := by omega
  have bound := pair_even_degree i j order (windowReadout true time)
    ((degreeCandidateParity_exact i j order).symm.trans (even i j left right order))
  simpa only [show 2*time+1-3 = 2*time-2 by omega] using bound

private theorem degree_partial_reindex {α β : Type} (pick : α → Option β) {k : Nat}
    {f : (α → Bool) → Bool} (degree : SlotDegree (State := fun _ : α => Bool) k f) :
    SlotDegree (State := fun _ : β => Bool) k (fun input => f fun x => (pick x).elim false input) := by
  induction degree with
  | zero => exact .zero
  | generator one =>
    obtain ⟨uses,size,depends⟩ := one
    refine .generator ⟨uses.filterMap pick,Nat.le_trans (List.length_filterMap_le ..) size,?_⟩
    intro a b same
    apply depends
    intro i listed
    cases selected : pick i with
    | none => rfl
    | some j =>
      change a j = b j
      exact same j (List.mem_filterMap.mpr ⟨i,listed,selected⟩)
  | add _ _ left right => exact .add left right

theorem zero_candidates_of_degree (time : Nat) (large : 2 ≤ time)
    (small : SlotDegree (State := fun _ : Fin (2*time+1) => Bool) (2*time-2) (windowReadout true time)) :
    ∀ i j : Fin (2*time+1), ∀ order : i.val < j.val, degreeCandidateParity i j order = false := by
  intro i j order
  let sliced := pairSlice i j order (windowReadout true time)
  have degree : SlotDegree (State := fun _ : Fin (2*time+1-2) => Bool) (2*time-2) sliced :=
    degree_partial_reindex (twoBlank i j order) small
  have positive : 0 < 2*time+1-2 := by omega
  rw [degreeCandidateParity_exact]
  cases check : seedCoefficient sliced with
  | false => rfl
  | true => exact (((full_seed_degree _ positive sliced).mp check).2 _ (by omega) degree).elim

end CVLab.UniformRows.PackedParity
