import CVLab.OddSupportDegree

namespace CVLab

namespace BooleanInteraction

variable {α β : Type}

theorem degree_mono {f : (α → Bool) → Bool} {a b : Nat}
    (degree : SlotDegree (State := fun _ : α => Bool) a f) (le : a ≤ b) :
    SlotDegree (State := fun _ : α => Bool) b f := by
  induction degree with
  | zero => exact .zero
  | generator one =>
    obtain ⟨xs,size,depends⟩ := one
    exact .generator ⟨xs,Nat.le_trans size le,depends⟩
  | add _ _ ih₁ ih₂ => exact .add ih₁ ih₂

private theorem degree_product_generator {f g : (α → Bool) → Bool} {a b : Nat} (xs : List α)
    (small : xs.length ≤ a) (depends : DependsOnSlots (State := fun _ : α => Bool) xs f)
    (degree : SlotDegree (State := fun _ : α => Bool) b g) :
    SlotDegree (State := fun _ : α => Bool) (a+b) (fun x => f x && g x) := by
  induction degree with
  | zero =>
    have same : (fun x => f x && zeroObservation x) = zeroObservation := by
      funext x; exact Bool.and_false _
    rw [same]
    exact .zero
  | generator one =>
    obtain ⟨ys,size,known⟩ := one
    exact .generator ⟨xs++ys,by simp only [List.length_append]; omega,fun u v agrees =>
      congr (congrArg Bool.and (depends _ _ (fun i mem => agrees i (List.mem_append_left _ mem))))
        (known _ _ (fun i mem => agrees i (List.mem_append_right _ mem)))⟩
  | @add g h _ _ ig ih =>
    have same : (fun x => f x && addObservation g h x) =
        addObservation (fun x => f x && g x) (fun x => f x && h x) := by
      funext x
      simp only [addObservation,Bool.and_xor_distrib_left]
    rw [same]
    exact .add ig ih

theorem degree_product {f g : (α → Bool) → Bool} {a b : Nat}
    (left : SlotDegree (State := fun _ : α => Bool) a f)
    (right : SlotDegree (State := fun _ : α => Bool) b g) :
    SlotDegree (State := fun _ : α => Bool) (a+b) (fun x => f x && g x) := by
  induction left with
  | zero => exact .zero
  | generator one =>
    obtain ⟨xs,size,depends⟩ := one
    exact degree_product_generator xs size depends right
  | @add f h _ _ ih₁ ih₂ =>
    have same : (fun x => addObservation f h x && g x) =
        addObservation (fun x => f x && g x) (fun x => h x && g x) := by
      funext x
      simp only [addObservation,Bool.and_xor_distrib_right]
    rw [same]
    exact .add ih₁ ih₂

theorem degree_xor {f g : (α → Bool) → Bool} {a b : Nat}
    (left : SlotDegree (State := fun _ : α => Bool) a f)
    (right : SlotDegree (State := fun _ : α => Bool) b g) :
    SlotDegree (State := fun _ : α => Bool) (max a b) (fun x => Bool.xor (f x) (g x)) :=
  .add (degree_mono left (Nat.le_max_left ..)) (degree_mono right (Nat.le_max_right ..))

def syntaxDegree : BooleanPolynomial α → Nat
  | .const _ => 0
  | .var _ => 1
  | .add f g => max (syntaxDegree f) (syntaxDegree g)
  | .mul f g => syntaxDegree f+syntaxDegree g

theorem eval_degree (formula : BooleanPolynomial α) :
    SlotDegree (State := fun _ : α => Bool) (syntaxDegree formula) (fun x => formula.eval x) := by
  induction formula with
  | const bit => exact .generator ⟨[],Nat.le_refl _,fun _ _ _ => rfl⟩
  | var i => exact .generator ⟨[i],Nat.le_refl _,fun _ _ agrees => agrees i List.mem_cons_self⟩
  | add f g hf hg => exact degree_xor hf hg
  | mul f g hf hg => exact degree_product hf hg

theorem reindex (address : α → β) {f : (α → Bool) → Bool} {k : Nat}
    (degree : SlotDegree (State := fun _ : α => Bool) k f) :
    SlotDegree (State := fun _ : β => Bool) k (fun b => f (fun i => b (address i))) := by
  induction degree with
  | zero => exact .zero
  | generator term =>
    obtain ⟨supports,size,exactOn⟩ := term
    exact .generator ⟨supports.map address,by simpa only [List.length_map] using size,
      fun a b shares => exactOn _ _ (fun i keep => shares _ (List.mem_map.mpr ⟨i,keep,rfl⟩))⟩
  | add _ _ ihL ihR => exact .add ihL ihR

theorem reindex_iff [Inhabited α] (address : α → β)
    (separate : ∀ a b, address a = address b → a = b) (f : (α → Bool) → Bool) (k : Nat) :
    SlotDegree (State := fun _ : β => Bool) k (fun b => f (fun i => b (address i))) ↔
      SlotDegree (State := fun _ : α => Bool) k f := by
  classical
  constructor
  · intro degree
    let copy (j : β) : α := if h : ∃ i, address i = j then Classical.choose h else default
    have onto (i : α) : copy (address i) = i := by
      have here : ∃ j, address j = address i := ⟨i,rfl⟩
      unfold copy
      rw [dif_pos here]
      exact separate _ _ (Classical.choose_spec here)
    simpa only [onto] using reindex copy degree
  · exact reindex address

def termSupport {n : Nat} (mask : BitVec n) : List (Fin n) :=
  (List.finRange n).filter (OddSupport.readBits mask)

def termsEval {n : Nat} (terms : List (BitVec n)) (input : Fin n → Bool) : Bool :=
  terms.foldr (fun term sum => Bool.xor ((termSupport term).all input) sum) false

theorem terms_degree {n : Nat} (terms : List (BitVec n)) (k : Nat)
    (bound : terms.all (fun term => decide ((termSupport term).length ≤ k)) = true) :
    SlotDegree (State := fun _ : Fin n => Bool) k (termsEval terms) := by
  induction terms with
  | nil => exact .zero
  | cons term rest ih =>
    obtain ⟨large,other⟩ := Bool.and_eq_true_iff.mp bound
    have uses : DependsOnSlots (State := fun _ : Fin n => Bool) (termSupport term)
        (fun state => (termSupport term).all state) := by
      intro a b same
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true]
      constructor
      · intro yes i h
        exact (same i h).symm.trans (yes i h)
      · intro yes i h
        exact (same i h).trans (yes i h)
    exact .add (.generator ⟨termSupport term,of_decide_eq_true large,uses⟩) (ih other)

theorem probe_lower {n : Nat} (f : (Fin n → Bool) → Bool) (slots : List (Fin n))
    (unique : slots.Nodup) (observed : slotDifferences (slots.map booleanChange) f (fun _ => false) = true)
    (degree : Nat) (short : degree < slots.length) : ¬ SlotDegree (State := fun _ : Fin n => Bool) degree f := by
  intro candidate
  have one : ((slots.map booleanChange).map SlotChange.slot).Nodup := by simpa [List.map_map,Function.comp_def,booleanChange] using unique
  have found := slotDegree_annihilated candidate _ one (by simpa only [List.length_map] using short)
  rw [found] at observed
  cases observed

def ExactDegree (k : Nat) (f : (α → Bool) → Bool) : Prop :=
  SlotDegree (State := fun _ : α => Bool) k f ∧
    ∀ d < k, ¬ SlotDegree (State := fun _ : α => Bool) d f

theorem exact_reindex [Inhabited α] (address : α → β)
    (separate : ∀ a b, address a = address b → a = b) {f : (α → Bool) → Bool} {k : Nat}
    (degree : ExactDegree k f) :
    ExactDegree k (fun b => f (fun i => b (address i))) :=
  ⟨reindex address degree.1,fun d smaller low =>
    degree.2 d smaller ((reindex_iff address separate f d).mp low)⟩

end BooleanInteraction
end CVLab
