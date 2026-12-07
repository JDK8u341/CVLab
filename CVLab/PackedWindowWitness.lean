import CVLab.PackedWindow

namespace CVLab

/-- Find a path through packed reachability pools and return the
overlapping symbols of one accepted word. -/
def windowPackedSolve {columns : Nat} {Label : Type} (edge : TypedColumnWindowConstraint columns Label)
    (mask : Nat) : List Label → Option (WindowPair columns × List (Fin columns))
  | [] =>
    ((windowPairs columns).find? (fun q => mask.testBit (windowPairIndex q).val)).map (fun q => (q,[]))
  | label::rest => do
    let (next,tail) ← windowPackedSolve edge (windowPackedAdvance edge mask label) rest
    let first ← (List.finRange columns).find? (fun a =>
      mask.testBit (windowPairIndex (a,next.1)).val && edge a next.1 next.2 label)
    pure ((first,next.1),next.2::tail)

theorem windowPackedSolve_correct {columns : Nat} {Label : Type} (edge : TypedColumnWindowConstraint columns Label)
    (mask : Nat) (word : List Label) :
    match windowPackedSolve edge mask word with
    | none => ∀ q : WindowPair columns, (windowPackedRun edge mask word).testBit (windowPairIndex q).val ≠ true
    | some (start,tail) => mask.testBit (windowPairIndex start).val = true ∧
        ∃ finish, WindowPath edge start word tail finish := by
  induction word generalizing mask with
  | nil =>
    rw [windowPackedSolve]
    cases found : (windowPairs columns).find? (fun q => mask.testBit (windowPairIndex q).val) with
    | none =>
      intro q
      exact List.find?_eq_none.mp found q (windowPairs_complete q)
    | some start =>
      exact ⟨List.find?_some (p := fun q => mask.testBit (windowPairIndex q).val) found,⟨start,.done start⟩⟩
  | cons label rest ih =>
    have step := ih (windowPackedAdvance edge mask label)
    cases found : windowPackedSolve edge (windowPackedAdvance edge mask label) rest with
    | none =>
      rw [found] at step
      rw [windowPackedSolve,found]
      exact step
    | some result =>
      obtain ⟨⟨b,c⟩,tail⟩ := result
      rw [found] at step
      obtain ⟨source,finish,path⟩ := step
      let predecessor := fun a : Fin columns => mask.testBit (windowPairIndex (a,b)).val && edge a b c label
      cases parent : (List.finRange columns).find? predecessor with
      | none =>
        obtain ⟨a,inPool,accepted⟩ := (windowPackedAdvance_bit edge mask label (b,c)).mp source
        exact False.elim (List.find?_eq_none.mp parent a (mem_finRange a) (by simp [predecessor,inPool,accepted]))
      | some a =>
        have verified : predecessor a = true := List.find?_some parent
        have good := Bool.and_eq_true_iff.mp verified
        have direct : windowPackedSolve edge mask (label::rest) = some ((a,b),c::tail) := by
          simp only [windowPackedSolve,found,Option.bind_some]
          change (List.find? predecessor _).bind _ = _
          rw [parent]
          rfl
        rw [direct]
        exact ⟨good.1,⟨finish,.extend good.2 path⟩⟩

end CVLab
