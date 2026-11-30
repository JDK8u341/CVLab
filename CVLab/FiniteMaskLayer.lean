import CVLab.JointQuietTransitions

namespace CVLab

/-- A certificate may keep a family of representative pools. Each actual
    pool need only contain one representative with the same depth. -/
structure MaskLayer where
  size : Nat
  pool : Nat → Nat

def MaskIncluded (states : Nat) (smaller larger : Nat) : Prop :=
  ∀ i : Fin states, smaller.testBit i.val = true → larger.testBit i.val = true

def MaskLayer.Covers (layer : MaskLayer) (states mask : Nat) : Prop :=
  ∃ i < layer.size, MaskIncluded states (layer.pool i) mask

def MaskLayer.Follows {Label : Type} (prior next : MaskLayer) (states : Nat)
    (advance : Nat → Label → Nat) : Prop :=
  ∀ i < prior.size, ∀ label, next.Covers states (advance (prior.pool i) label)

theorem MaskLayer.advance_cover {Label : Type} {states : Nat} (advance : Nat → Label → Nat)
    (monotone : ∀ a b label, MaskIncluded states a b → MaskIncluded states (advance a label) (advance b label))
    {prior next : MaskLayer} (follows : prior.Follows next states advance) {mask : Nat}
    (covered : prior.Covers states mask) (label : Label) : next.Covers states (advance mask label) := by
  obtain ⟨i,inside,included⟩ := covered
  obtain ⟨j,valid,sub⟩ := follows i inside label
  exact ⟨j,valid,fun q bitSet => monotone _ _ _ included q (sub q bitSet)⟩

def maskLayerStepCheck {states alphabet : Nat} (rows : Fin alphabet → Fin states → Nat)
    (prior next : MaskLayer) (pick : Nat → Nat) (support : Nat → List (Fin states)) (i : Nat) : Bool :=
  (List.finRange alphabet).all fun label =>
    let key := alphabet*i+label.val
    let j := pick key
    let sources := support key
    let required := next.pool j
    let provided := selectMaskUnion sources (2^states-1) (rows label)
    (j < next.size) && sources.all (fun source => (prior.pool i).testBit source.val) &&
      ((required &&& provided) == required)

/-- Local certificates may list only the source states needed to cover the
    next representative, while the search itself can use the whole pool. -/
theorem maskLayerStepCheck_sound {states alphabet : Nat} (rows : Fin alphabet → Fin states → Nat)
    (prior next : MaskLayer) (pick : Nat → Nat) (support : Nat → List (Fin states))
    (checked : CheckRange (maskLayerStepCheck rows prior next pick support) 0 prior.size) :
    prior.Follows next states (fun pool label => selectMaskUnion (List.finRange states) pool (rows label)) := by
  intro i inside label
  have verified := checked i inside
  simp only [Nat.zero_add] at verified
  have tests := List.all_eq_true.mp verified label (mem_finRange label)
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq] at tests
  obtain ⟨⟨bound,sources⟩,provided⟩ := tests
  refine ⟨_,bound,?_⟩
  intro q needed
  have known := maskSubset_bits provided q.val needed
  obtain ⟨source,found,_,on⟩ := (selectMaskUnion_bit _ _ _ _).mp known
  exact (selectMaskUnion_bit _ _ _ _).mpr
    ⟨source,mem_finRange _,List.all_eq_true.mp sources _ found,on⟩

theorem maskLayerCoversAt {Label : Type} {states : Nat} (advance : Nat → Label → Nat)
    (monotone : ∀ a b label, MaskIncluded states a b → MaskIncluded states (advance a label) (advance b label))
    (layers : Nat → MaskLayer) (start depth : Nat) (initial : (layers 0).Covers states start)
    (closure : ∀ d < depth, (layers d).Follows (layers (d+1)) states advance) :
    ∀ word : List Label, word.length = depth → (layers depth).Covers states (word.foldl advance start) := by
  induction depth with
  | zero =>
    intro word length
    simp only [List.length_eq_zero_iff.mp length]
    exact initial
  | succ depth ih =>
    intro word length
    have nonempty : word ≠ [] := by rintro rfl; simp at length
    have ends := List.dropLast_concat_getLast nonempty
    have shorter : word.dropLast.length = depth := by simp [length]
    have thenCover := ih (fun n h => closure n (Nat.lt_succ_of_lt h)) word.dropLast shorter
    have addOne := MaskLayer.advance_cover advance monotone (closure depth (Nat.lt_succ_self _)) thenCover
      (word.getLast nonempty)
    have together : (layers (depth+1)).Covers states
        ((word.dropLast ++ [word.getLast nonempty]).foldl advance start) := by
      simpa only [List.foldl_append,List.foldl_cons,List.foldl_nil] using addOne
    rwa [ends] at together

def maskLayerSuffixCheck {states : Nat} (rear : MaskLayer) (incidence : Fin states → Nat) (j : Nat) : Bool :=
  rear.pool j == packBits (fun i => if bound : i < states then (incidence ⟨i,bound⟩).testBit j else false) 0 states

def maskLayerPrefixCheck {states : Nat} (front rear : MaskLayer) (incidence : Fin states → Nat) (i : Nat) : Bool :=
  selectMaskUnion (List.finRange states) (front.pool i) incidence == 2^rear.size-1

theorem maskLayerMeetChecks_sound {states : Nat} (front rear : MaskLayer) (incidence : Fin states → Nat)
    (suffixes : CheckRange (maskLayerSuffixCheck rear incidence) 0 rear.size)
    (prefixes : CheckRange (maskLayerPrefixCheck front rear incidence) 0 front.size) :
    ∀ a b, front.Covers states a → rear.Covers states b →
      ∃ i : Fin states, a.testBit i.val = true ∧ b.testBit i.val = true := by
  rintro a b ⟨i,hi,fromLeft⟩ ⟨j,hj,fromRight⟩
  have verified := prefixes i hi
  rw [Nat.zero_add] at verified
  have matchAll := beq_iff_eq.mp verified
  have inside : (2^rear.size-1).testBit j = true := by
    simp [Nat.testBit_two_pow_sub_one,hj]
  rw [← matchAll] at inside
  obtain ⟨k,_,active,agrees⟩ := (selectMaskUnion_bit _ _ _ _).mp inside
  refine ⟨k,fromLeft k active,fromRight k ?_⟩
  have rightVerified := suffixes j hj
  rw [Nat.zero_add] at rightVerified
  have bit := congrArg (fun p : Nat => p.testBit k.val) (beq_iff_eq.mp rightVerified)
  dsimp only at bit
  rw [bit,testBit_packBits]
  simpa only [Nat.zero_le,true_and,Nat.zero_add,k.isLt,if_true,dif_pos] using agrees

end CVLab
