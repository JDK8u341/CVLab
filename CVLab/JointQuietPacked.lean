import CVLab.FiniteBoard
import CVLab.JointQuietCrop

namespace CVLab

def jointPairIndex (p : WindowPair 8) : Fin 64 :=
  ⟨8*p.1.val+p.2.val, by have a := p.1.isLt; have b := p.2.isLt; omega⟩

def jointPairDecode (i : Fin 64) : WindowPair 8 :=
  (⟨i.val/8, by have := i.isLt; omega⟩, ⟨i.val%8, Nat.mod_lt _ (by decide)⟩)

@[simp] theorem jointPairIndex_decode (i : Fin 64) : jointPairIndex (jointPairDecode i) = i := by
  apply Fin.ext
  change 8*(i.val/8)+i.val%8 = i.val
  omega

@[simp] theorem jointPairDecode_index (p : WindowPair 8) : jointPairDecode (jointPairIndex p) = p := by
  have enough := p.2.isLt
  apply Prod.ext <;> apply Fin.ext
  · change (8*p.1.val+p.2.val)/8 = p.1.val
    omega
  · change (8*p.1.val+p.2.val)%8 = p.2.val
    omega

def jointPoolFull : Nat := 2^64-1

def jointEdgeMask (label : JointQuietLabel) (source : Fin 64) : Nat :=
  packBits (fun i =>
    if bound : i < 64 then
      let old := jointPairDecode source
      let next := jointPairDecode ⟨i,bound⟩
      (old.2 == next.1) && jointQuietEdge old.1 old.2 next.2 label
    else false) 0 64

theorem jointEdgeMask_bit (label : JointQuietLabel) (source target : WindowPair 8) :
    (jointEdgeMask label (jointPairIndex source)).testBit (jointPairIndex target).val =
      ((source.2 == target.1) && jointQuietEdge source.1 source.2 target.2 label) := by
  have inside := (jointPairIndex target).isLt
  simp [jointEdgeMask,testBit_packBits,inside]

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

def jointPackedAdvance (mask : Nat) (label : JointQuietLabel) : Nat :=
  selectMaskUnion (List.finRange 64) mask (jointEdgeMask label)

theorem jointPackedAdvance_bit (mask : Nat) (label : JointQuietLabel) (target : WindowPair 8) :
    (jointPackedAdvance mask label).testBit (jointPairIndex target).val = true ↔
      ∃ a : Fin 8, mask.testBit (jointPairIndex (a,target.1)).val = true ∧
        jointQuietEdge a target.1 target.2 label = true := by
  rw [jointPackedAdvance,selectMaskUnion_bit]
  constructor
  · rintro ⟨source,_,set,reachable⟩
    cases same : jointPairDecode source with
    | mk a b =>
      have align : jointPairIndex (a,b) = source := by rw [← same,jointPairIndex_decode]
      rw [← align,jointEdgeMask_bit, Bool.and_eq_true_iff,beq_iff_eq] at reachable
      obtain ⟨overlap,edge⟩ := reachable
      dsimp only at overlap edge
      subst b
      exact ⟨a, by rwa [align],edge⟩
  · rintro ⟨a,set,edge⟩
    refine ⟨jointPairIndex (a,target.1),mem_finRange _,set,?_⟩
    rw [jointEdgeMask_bit]
    simp [edge]

theorem jointPackedAdvance_set (state : Nat) (label : JointQuietLabel) (q : WindowPair 8)
    (pool : List (WindowPair 8)) (same : ∀ p, p ∈ pool ↔ state.testBit (jointPairIndex p).val = true) :
    q ∈ windowAdvance jointQuietEdge pool label ↔
      (jointPackedAdvance state label).testBit (jointPairIndex q).val = true := by
  simp only [windowAdvance_member,jointPackedAdvance_bit,same]

def jointPackedRun (state : Nat) (word : List JointQuietLabel) : Nat :=
  word.foldl jointPackedAdvance state

theorem jointPackedRun_set (state : Nat) (word : List JointQuietLabel) (q : WindowPair 8)
    (pool : List (WindowPair 8)) (same : ∀ p, p ∈ pool ↔ state.testBit (jointPairIndex p).val = true) :
    q ∈ windowRun jointQuietEdge pool word ↔ (jointPackedRun state word).testBit (jointPairIndex q).val = true := by
  induction word generalizing state pool with
  | nil => exact same q
  | cons letter rest ih =>
    exact ih _ _ (fun p => jointPackedAdvance_set state letter p pool same)

theorem jointPackedRun_full (word : List JointQuietLabel) (q : WindowPair 8) :
    q ∈ windowRun jointQuietEdge (windowPairs 8) word ↔
      (jointPackedRun jointPoolFull word).testBit (jointPairIndex q).val = true := by
  apply jointPackedRun_set
  intro p
  have incl := (jointPairIndex p).isLt
  simp only [windowPairs_complete, true_iff, jointPoolFull, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true incl

theorem maskSubset_bits {small wide : Nat} (subset : small &&& wide = small) (j : Nat)
    (active : small.testBit j = true) : wide.testBit j = true := by
  have eq := congrArg (fun m : Nat => m.testBit j) subset
  simpa only [Nat.testBit_and,active,Bool.true_and] using eq

theorem jointPackedAdvance_monotone {small wide : Nat} (sub : ∀ j, small.testBit j = true → wide.testBit j = true)
    (label : JointQuietLabel) (p : WindowPair 8)
    (read : (jointPackedAdvance small label).testBit (jointPairIndex p).val = true) :
    (jointPackedAdvance wide label).testBit (jointPairIndex p).val = true := by
  obtain ⟨a,on,edge⟩ := (jointPackedAdvance_bit small label p).mp read
  exact (jointPackedAdvance_bit wide label p).mpr ⟨a,sub _ on,edge⟩

end CVLab
