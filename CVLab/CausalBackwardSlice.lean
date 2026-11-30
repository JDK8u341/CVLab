import CVLab.SparseCausalProgram
import Std.Data.TreeSet.Lemmas

namespace CVLab

abbrev CausalSiteSet := Std.TreeSet SpacetimeSite

structure CausalSlice where
  inputs : CausalSiteSet
  checks : List SpacetimeSite

private def CausalSlice.require (later : CausalSlice) (check : SpacetimeSite) : CausalSlice :=
  if later.inputs.contains (causalOutput check) then
    ⟨(later.inputs.erase (causalOutput check)).insertMany (causalReads check),check :: later.checks⟩
  else later

/-- Keep precisely those assignments encountered in the backward scan that
    write a currently demanded value. Multiple outputs share one scan. -/
def sliceCausalSchedule (checks : List SpacetimeSite) (outputs : CausalSiteSet) : CausalSlice :=
  checks.reverse.foldl CausalSlice.require ⟨outputs,[]⟩

private theorem sliceCausalSchedule_cons (check : SpacetimeSite) (tail : List SpacetimeSite)
    (outputs : CausalSiteSet) :
    sliceCausalSchedule (check :: tail) outputs = (sliceCausalSchedule tail outputs).require check := by
  simp [sliceCausalSchedule,List.reverse_cons,List.foldl_append]

theorem sliceCausalSchedule_sublist (checks : List SpacetimeSite) (outputs : CausalSiteSet) :
    (sliceCausalSchedule checks outputs).checks.Sublist checks := by
  induction checks with
  | nil => exact .slnil
  | cons check tail ih =>
    rw [sliceCausalSchedule_cons]
    unfold CausalSlice.require
    split
    · exact .cons₂ check ih
    · exact .cons check ih

theorem sliceCausalSchedule_inputs_bound (checks : List SpacetimeSite) (outputs : CausalSiteSet) :
    (sliceCausalSchedule checks outputs).inputs.size ≤
      outputs.size + 8*(sliceCausalSchedule checks outputs).checks.length := by
  induction checks with
  | nil => simp [sliceCausalSchedule]
  | cons check tail ih =>
    rw [sliceCausalSchedule_cons]
    unfold CausalSlice.require
    split
    · rename_i selected
      let previous := (sliceCausalSchedule tail outputs).inputs
      have positive : 0 < previous.size := by
        apply Nat.pos_of_ne_zero
        intro empty
        have isEmpty : previous.isEmpty = true := by simp [Std.TreeSet.isEmpty_eq_size_eq_zero,empty]
        exact (Std.TreeSet.isEmpty_iff_forall_not_mem.mp isEmpty (causalOutput check)) selected
      have size : ((previous.erase (causalOutput check)).insertMany (causalReads check)).size ≤
          previous.size-1+9 := by
        have bound := Std.TreeSet.size_insertMany_list_le
          (t := previous.erase (causalOutput check)) (l := causalReads check)
        rwa [Std.TreeSet.size_erase,if_pos selected,show (causalReads check).length = 9 from rfl] at bound
      simp only [List.length_cons]
      change previous.size ≤ outputs.size + 8*(sliceCausalSchedule tail outputs).checks.length at ih
      change ((previous.erase (causalOutput check)).insertMany (causalReads check)).size ≤ _
      omega
    · exact ih

private theorem readCausalValues_after {rule : Rule} (encoding : LocalPolynomialRule rule)
    (boundary : Trace) (previous : SparseCausalValues) (check site : SpacetimeSite) :
    readCausalValues boundary (runCausalCheck encoding boundary previous check) site =
      if site = causalOutput check then
        step rule (layer (readCausalValues boundary previous) check.1) check.2
      else readCausalValues boundary previous site := by
  have sound := encoding.sound (layer (readCausalValues boundary previous) check.1) check.2
  unfold runCausalCheck
  rw [readCausalValues_insert]
  exact congrArg (fun value => if site = causalOutput check then value else readCausalValues boundary previous site) sound

private theorem sliceInput_erase_insert (inputs : CausalSiteSet) (check site : SpacetimeSite) :
    site ∈ (inputs.erase (causalOutput check)).insertMany (causalReads check) ↔
      (site ≠ causalOutput check ∧ site ∈ inputs) ∨ site ∈ causalReads check := by
  simp only [Std.TreeSet.mem_insertMany_list,Std.TreeSet.mem_erase,Std.compare_eq_iff_eq,List.contains_iff_mem]
  constructor
  · rintro (⟨hne,inside⟩ | reads)
    · exact Or.inl ⟨fun same => hne (Std.compare_eq_iff_eq.mpr same.symm),inside⟩
    · exact Or.inr reads
  · rintro (⟨hne,inside⟩ | reads)
    · exact Or.inl ⟨fun cmp => hne (Std.compare_eq_iff_eq.mp cmp).symm,inside⟩
    · exact Or.inr reads

/-- Syntactic liveness is enough to preserve the queried outputs. The two
    executions may start with different tables and agree only on the inputs
    found by the backward scan. -/
theorem sliceCausalSchedule_sound {rule : Rule} (encoding : LocalPolynomialRule rule)
    (checks : List SpacetimeSite) (outputs : CausalSiteSet) (boundaryA boundaryB : Trace)
    (beforeA beforeB : SparseCausalValues)
    (same : ∀ site ∈ (sliceCausalSchedule checks outputs).inputs,
      readCausalValues boundaryA beforeA site = readCausalValues boundaryB beforeB site) :
    ∀ site ∈ outputs,
      readCausalValues boundaryA (checks.foldl (runCausalCheck encoding boundaryA) beforeA) site =
      readCausalValues boundaryB ((sliceCausalSchedule checks outputs).checks.foldl
        (runCausalCheck encoding boundaryB) beforeB) site := by
  induction checks generalizing beforeA beforeB with
  | nil => exact same
  | cons check tail ih =>
    rw [sliceCausalSchedule_cons] at same ⊢
    unfold CausalSlice.require at same ⊢
    simp only [List.foldl_cons]
    split at same <;> rename_i selected
    · rw [if_pos selected]
      simp only [List.foldl_cons]
      apply ih
      intro site listed
      rw [readCausalValues_after,readCausalValues_after]
      by_cases writes : site = causalOutput check
      · rw [if_pos writes,if_pos writes]
        apply step_agrees_causalReads rule check
        intro input needed
        exact same input ((sliceInput_erase_insert _ _ _).mpr (Or.inr needed))
      · rw [if_neg writes,if_neg writes]
        exact same site ((sliceInput_erase_insert _ _ _).mpr (Or.inl ⟨writes,listed⟩))
    · rw [if_neg selected]
      apply ih
      intro site listed
      have different : site ≠ causalOutput check := by
        rintro rfl
        exact selected listed
      rw [readCausalValues_after,if_neg different]
      exact same site listed

def sparseCausalSlice (checks outputs : List SpacetimeSite) : CausalSlice :=
  sliceCausalSchedule (sparseCausalSchedule checks) (Std.TreeSet.ofList outputs)

def sparseCausalObserve {rule : Rule} (encoding : LocalPolynomialRule rule)
    (checks outputs : List SpacetimeSite) (boundary : Trace) : Trace :=
  let relevant := (sparseCausalSlice checks outputs).checks
  readCausalValues boundary (relevant.foldl (runCausalCheck encoding boundary) ∅)

theorem sparseCausalObserve_congr {rule : Rule} (encoding : LocalPolynomialRule rule)
    (checks outputs : List SpacetimeSite) (boundaryA boundaryB : Trace)
    (same : ∀ site ∈ (sparseCausalSlice checks outputs).inputs, boundaryA site = boundaryB site)
    (site : SpacetimeSite) (observed : site ∈ outputs) :
    sparseCausalTrace encoding checks boundaryA site =
      sparseCausalObserve encoding checks outputs boundaryB site := by
  unfold sparseCausalTrace sparseCausalObserve sparseCausalSlice
  refine sliceCausalSchedule_sound encoding (sparseCausalSchedule checks) (Std.TreeSet.ofList outputs)
    boundaryA boundaryB ∅ ∅ ?_ site ?_
  · intro input listed
    simpa [readCausalValues,Std.TreeMap.getElem?_emptyc] using same input listed
  · exact Std.TreeSet.mem_ofList.mpr (List.contains_iff_mem.mpr observed)

theorem sparseCausalObserve_sound {rule : Rule} (encoding : LocalPolynomialRule rule)
    (checks outputs : List SpacetimeSite) (boundary : Trace) (site : SpacetimeSite) (observed : site ∈ outputs) :
    sparseCausalObserve encoding checks outputs boundary site = sparseCausalTrace encoding checks boundary site :=
  (sparseCausalObserve_congr encoding checks outputs boundary boundary (fun _ _ => rfl) site observed).symm

end CVLab
