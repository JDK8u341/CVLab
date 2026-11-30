import CVLab.FiniteBoard
import CVLab.WindowPreimage

namespace CVLab

def windowPairIndex {columns : Nat} (p : WindowPair columns) : Fin (columns*columns) :=
  ⟨columns*p.1.val+p.2.val, by
    have below := Nat.add_lt_add_left p.2.isLt (columns*p.1.val)
    rw [← Nat.mul_succ] at below
    exact Nat.lt_of_lt_of_le below (Nat.mul_le_mul_left columns p.1.isLt)⟩

def windowPairDecode {columns : Nat} (i : Fin (columns*columns)) : WindowPair columns :=
  have pos : 0 < columns := by
    cases columns with
    | zero => exact False.elim (Nat.not_lt_zero _ i.isLt)
    | succ n => exact Nat.zero_lt_succ n
  (⟨i.val/columns, (Nat.div_lt_iff_lt_mul pos).mpr i.isLt⟩, ⟨i.val%columns, Nat.mod_lt _ pos⟩)

@[simp] theorem windowPairIndex_decode {columns : Nat} (i : Fin (columns*columns)) :
    windowPairIndex (windowPairDecode i) = i :=
  Fin.ext (Nat.div_add_mod i.val columns)

@[simp] theorem windowPairDecode_index {columns : Nat} (p : WindowPair columns) :
    windowPairDecode (windowPairIndex p) = p := by
  have pos := Nat.zero_lt_of_lt p.1.isLt
  have bound := p.2.isLt
  apply Prod.ext <;> apply Fin.ext
  · change (columns*p.1.val+p.2.val)/columns = p.1.val
    rw [Nat.mul_add_div pos,Nat.div_eq_of_lt bound,Nat.add_zero]
  · change (columns*p.1.val+p.2.val)%columns = p.2.val
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt bound]

def windowPoolFull (columns : Nat) : Nat := 2^(columns*columns)-1

/-- Pack all outgoing states of one typed transition. Only the final column
    varies, since the old last column is the new first column. -/
def windowEdgeMask {columns : Nat} {Label : Type} (edge : TypedColumnWindowConstraint columns Label)
    (label : Label) (source : Fin (columns*columns)) : Nat :=
  let old := windowPairDecode source
  let tails := packBits (fun i =>
    if bound : i < columns then edge old.1 old.2 ⟨i,bound⟩ label else false) 0 columns
  tails <<< (columns*old.2.val)

theorem windowEdgeMask_bit {columns : Nat} {Label : Type} (edge : TypedColumnWindowConstraint columns Label)
    (label : Label) (source target : WindowPair columns) :
    (windowEdgeMask edge label (windowPairIndex source)).testBit (windowPairIndex target).val =
      ((source.2 == target.1) && edge source.1 source.2 target.2 label) := by
  simp only [windowEdgeMask,windowPairDecode_index,Nat.testBit_shiftLeft,testBit_packBits,
    Nat.zero_le,Nat.zero_add,true_and]
  change (decide (columns*source.2.val ≤ columns*target.1.val+target.2.val) && _) = _
  rcases Nat.lt_trichotomy source.2.val target.1.val with earlier | same | later
  · have order : columns*source.2.val+columns ≤ columns*target.1.val := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left columns earlier
    have targetOutside : ¬ columns*target.1.val+target.2.val-columns*source.2.val < columns := by omega
    have unequal : source.2 ≠ target.1 := fun eq => Nat.ne_of_lt earlier (congrArg Fin.val eq)
    have noMatch : (source.2 == target.1) = false :=
      Bool.eq_false_iff.mpr (fun eq => unequal (beq_iff_eq.mp eq))
    simp [windowPairIndex,targetOutside,noMatch]
  · have equal : source.2 = target.1 := Fin.ext same
    have atBit : columns*target.1.val+target.2.val-columns*target.1.val = target.2.val := by omega
    simp [windowPairIndex,equal,atBit,target.2.isLt]
  · have order : columns*target.1.val+columns ≤ columns*source.2.val := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left columns later
    have behind : ¬ columns*source.2.val ≤ columns*target.1.val+target.2.val := by have := target.2.isLt; omega
    have unequal : source.2 ≠ target.1 := fun eq => Nat.ne_of_gt later (congrArg Fin.val eq)
    have noMatch : (source.2 == target.1) = false :=
      Bool.eq_false_iff.mpr (fun eq => unequal (beq_iff_eq.mp eq))
    simp [behind,noMatch]

def selectMaskUnion {size : Nat} (choices : List (Fin size)) (enabled : Nat) (row : Fin size → Nat) : Nat :=
  match choices with
  | [] => 0
  | source :: rest =>
    let tail := selectMaskUnion rest enabled row
    if enabled.testBit source.val then row source ||| tail else tail

theorem selectMaskUnion_bit {size : Nat} (choices : List (Fin size)) (enabled : Nat)
    (row : Fin size → Nat) (target : Nat) :
    (selectMaskUnion choices enabled row).testBit target = true ↔
      ∃ source ∈ choices, enabled.testBit source.val = true ∧ (row source).testBit target = true := by
  induction choices with
  | nil => simp [selectMaskUnion]
  | cons head tail ih =>
    by_cases usable : enabled.testBit head.val = true
    · simp only [selectMaskUnion,if_pos usable,Nat.testBit_or,Bool.or_eq_true_iff,List.mem_cons]
      rw [ih]
      constructor
      · rintro (leading | earlier)
        · exact ⟨head,Or.inl rfl,usable,leading⟩
        · obtain ⟨other,found,active,bitOn⟩ := earlier
          exact ⟨other,Or.inr found,active,bitOn⟩
      · rintro ⟨other,rfl | found,active,bitOn⟩
        · exact Or.inl bitOn
        · exact Or.inr ⟨other,found,active,bitOn⟩
    · simp only [selectMaskUnion,if_neg usable]
      rw [ih]
      constructor
      · rintro ⟨other,found,active,bitOn⟩
        exact ⟨other,List.mem_cons_of_mem head found,active,bitOn⟩
      · rintro ⟨other,found,active,bitOn⟩
        rcases List.mem_cons.mp found with rfl | inside
        · exact False.elim (usable active)
        · exact ⟨other,inside,active,bitOn⟩

def windowPackedAdvance {columns : Nat} {Label : Type}
    (edge : TypedColumnWindowConstraint columns Label) (mask : Nat) (label : Label) : Nat :=
  selectMaskUnion (List.finRange (columns*columns)) mask (windowEdgeMask edge label)

theorem windowPackedAdvance_bit {columns : Nat} {Label : Type}
    (edge : TypedColumnWindowConstraint columns Label) (mask : Nat) (label : Label) (target : WindowPair columns) :
    (windowPackedAdvance edge mask label).testBit (windowPairIndex target).val = true ↔
      ∃ a : Fin columns, mask.testBit (windowPairIndex (a,target.1)).val = true ∧
        edge a target.1 target.2 label = true := by
  rw [windowPackedAdvance,selectMaskUnion_bit]
  constructor
  · rintro ⟨source,_,set,reachable⟩
    cases same : windowPairDecode source with
    | mk a b =>
      have align : windowPairIndex (a,b) = source := by rw [← same,windowPairIndex_decode]
      rw [← align,windowEdgeMask_bit, Bool.and_eq_true_iff,beq_iff_eq] at reachable
      obtain ⟨overlap,checked⟩ := reachable
      dsimp only at overlap checked
      subst b
      exact ⟨a, by rwa [align],checked⟩
  · rintro ⟨a,set,checked⟩
    refine ⟨windowPairIndex (a,target.1),mem_finRange _,set,?_⟩
    rw [windowEdgeMask_bit]
    simp [checked]

theorem windowPackedAdvance_set {columns : Nat} {Label : Type}
    (edge : TypedColumnWindowConstraint columns Label) (state : Nat) (label : Label) (q : WindowPair columns)
    (pool : List (WindowPair columns)) (same : ∀ p, p ∈ pool ↔ state.testBit (windowPairIndex p).val = true) :
    q ∈ windowAdvance edge pool label ↔
      (windowPackedAdvance edge state label).testBit (windowPairIndex q).val = true := by
  simp only [windowAdvance_member,windowPackedAdvance_bit,same]

def windowPackedRun {columns : Nat} {Label : Type}
    (edge : TypedColumnWindowConstraint columns Label) (state : Nat) (word : List Label) : Nat :=
  word.foldl (windowPackedAdvance edge) state

theorem windowPackedRun_set {columns : Nat} {Label : Type}
    (edge : TypedColumnWindowConstraint columns Label) (state : Nat) (word : List Label) (q : WindowPair columns)
    (pool : List (WindowPair columns)) (same : ∀ p, p ∈ pool ↔ state.testBit (windowPairIndex p).val = true) :
    q ∈ windowRun edge pool word ↔ (windowPackedRun edge state word).testBit (windowPairIndex q).val = true := by
  induction word generalizing state pool with
  | nil => exact same q
  | cons letter rest ih =>
    exact ih _ _ (fun p => windowPackedAdvance_set edge state letter p pool same)

theorem windowPackedRun_full {columns : Nat} {Label : Type}
    (edge : TypedColumnWindowConstraint columns Label) (word : List Label) (q : WindowPair columns) :
    q ∈ windowRun edge (windowPairs columns) word ↔
      (windowPackedRun edge (windowPoolFull columns) word).testBit (windowPairIndex q).val = true := by
  apply windowPackedRun_set
  intro p
  have incl := (windowPairIndex p).isLt
  simp only [windowPairs_complete, true_iff, windowPoolFull, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true incl

end CVLab
