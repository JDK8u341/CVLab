import CVLab.PackedWindow

namespace CVLab

def MaskSubset (a b : Nat) : Prop :=
  ∀ i, a.testBit i = true → b.testBit i = true

theorem maskSubset_iff_and (a b : Nat) : MaskSubset a b ↔ a &&& b = a := by
  constructor
  · intro included
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases mark : a.testBit i
    · rfl
    · simp only [included i mark,Bool.true_and]
  · intro equal i bitSet
    have atBit := congrArg (fun mask : Nat => mask.testBit i) equal
    simpa only [Nat.testBit_and,bitSet,Bool.true_and] using atBit

instance (a b : Nat) : Decidable (MaskSubset a b) :=
  decidable_of_iff (a &&& b = a) (maskSubset_iff_and _ _).symm

theorem MaskSubset.trans {a b c : Nat} (ab : MaskSubset a b) (bc : MaskSubset b c) :
    MaskSubset a c := fun i bitSet => bc i (ab i bitSet)

theorem MaskSubset.antisymm {a b : Nat} (ab : MaskSubset a b) (ba : MaskSubset b a) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  exact Bool.eq_iff_iff.mpr ⟨ab i,ba i⟩

def MaskHits (pool support : Nat) : Prop := pool &&& support ≠ 0

instance (pool support : Nat) : Decidable (MaskHits pool support) :=
  inferInstanceAs (Decidable (pool &&& support ≠ 0))

theorem maskHits_iff_bit (pool support : Nat) :
    MaskHits pool support ↔ ∃ i, pool.testBit i = true ∧ support.testBit i = true := by
  constructor
  · intro nonempty
    apply Classical.byContradiction
    intro none
    apply nonempty
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit,Nat.testBit_and]
    apply Bool.eq_false_iff.mpr
    intro both
    exact none ⟨i,(Bool.and_eq_true_iff.mp both).1,(Bool.and_eq_true_iff.mp both).2⟩
  · rintro ⟨i,left,right⟩ zero
    have tested := congrArg (fun p : Nat => p.testBit i) zero
    simp [Nat.testBit_and,left,right] at tested

def maskUnion (masks : List Nat) : Nat :=
  masks.foldr (fun a b : Nat => a ||| b) 0

theorem maskUnion_bit (masks : List Nat) (i : Nat) :
    (maskUnion masks).testBit i = true ↔ ∃ mask ∈ masks, mask.testBit i = true := by
  induction masks with
  | nil => simp [maskUnion]
  | cons a rest ih =>
    change (a ||| maskUnion rest).testBit i = true ↔ _
    simp only [Nat.testBit_or,Bool.or_eq_true_iff,ih,List.mem_cons]
    constructor
    · rintro (head | ⟨m,tail,bitSet⟩)
      · exact ⟨a,Or.inl rfl,head⟩
      · exact ⟨m,Or.inr tail,bitSet⟩
    · rintro ⟨m,head | tail,bitSet⟩
      · exact Or.inl (head ▸ bitSet)
      · exact Or.inr ⟨m,tail,bitSet⟩

theorem maskUnion_contains {masks : List Nat} {mask : Nat} (inside : mask ∈ masks) :
    MaskSubset mask (maskUnion masks) :=
  fun i bitSet => (maskUnion_bit masks i).mpr ⟨mask,inside,bitSet⟩

theorem maskUnion_least {masks : List Nat} {bound : Nat}
    (included : ∀ mask ∈ masks, MaskSubset mask bound) : MaskSubset (maskUnion masks) bound := by
  intro i bitSet
  obtain ⟨mask,inside,has⟩ := (maskUnion_bit masks i).mp bitSet
  exact included mask inside i has

theorem maskUnion_append (first second : List Nat) :
    maskUnion (first ++ second) = maskUnion first ||| maskUnion second := by
  induction first with
  | nil => simp [maskUnion]
  | cons head tail ih =>
    change head ||| maskUnion (tail ++ second) = (head ||| maskUnion tail) ||| maskUnion second
    rw [ih,Nat.or_assoc]

theorem maskHits_union (pool : Nat) (masks : List Nat) :
    MaskHits pool (maskUnion masks) ↔ ∃ mask ∈ masks, MaskHits pool mask := by
  rw [maskHits_iff_bit]
  constructor
  · rintro ⟨i,poolHas,unionHas⟩
    obtain ⟨mask,listed,bodyHas⟩ := (maskUnion_bit masks i).mp unionHas
    exact ⟨mask,listed,(maskHits_iff_bit _ _).mpr ⟨i,poolHas,bodyHas⟩⟩
  · rintro ⟨mask,listed,hit⟩
    obtain ⟨i,poolHas,bodyHas⟩ := (maskHits_iff_bit _ _).mp hit
    exact ⟨i,poolHas,maskUnion_contains listed i bodyHas⟩

def MaskUnionOf (bank : List Nat) (mask : Nat) : Prop :=
  ∃ parts : List Nat, (∀ part ∈ parts, part ∈ bank) ∧ maskUnion parts = mask

theorem MaskUnionOf.parts_wholly_inside {bank : List Nat} {mask : Nat}
    (cover : MaskUnionOf bank mask) {i : Nat} (active : mask.testBit i = true) :
    ∃ part ∈ bank, part.testBit i = true ∧ MaskSubset part mask := by
  obtain ⟨parts,available,rfl⟩ := cover
  obtain ⟨part,present,bitSet⟩ := (maskUnion_bit parts i).mp active
  exact ⟨part,available _ present,bitSet,maskUnion_contains present⟩

theorem MaskUnionOf.or {bank : List Nat} {a b : Nat} (first : MaskUnionOf bank a)
    (second : MaskUnionOf bank b) : MaskUnionOf bank (a ||| b) := by
  obtain ⟨left,inLeft,rfl⟩ := first
  obtain ⟨right,inRight,rfl⟩ := second
  exact ⟨left ++ right,fun part listed => (List.mem_append.mp listed).elim (inLeft part) (inRight part),
    maskUnion_append left right⟩

theorem maskRun_unionOf {Label : Type} (advance : Nat → Label → Nat) (bank : List Nat)
    (zero : ∀ label, advance 0 label = 0)
    (unions : ∀ a b label, advance (a ||| b) label = advance a label ||| advance b label)
    (step : ∀ part ∈ bank, ∀ label, MaskUnionOf bank (advance part label))
    {start : Nat} (initial : MaskUnionOf bank start) (word : List Label) :
    MaskUnionOf bank (word.foldl advance start) := by
  have transfer (parts : List Nat) (contained : ∀ p ∈ parts, p ∈ bank) (label : Label) :
      MaskUnionOf bank (advance (maskUnion parts) label) := by
    induction parts with
    | nil =>
      change MaskUnionOf bank (advance 0 label)
      rw [zero]
      exact ⟨[],by simp,rfl⟩
    | cons first rest ih =>
      change MaskUnionOf bank (advance (first ||| maskUnion rest) label)
      rw [unions]
      exact (step first (contained _ List.mem_cons_self) label).or
        (ih (fun p listed => contained p (List.mem_cons_of_mem _ listed)))
  induction word generalizing start with
  | nil => exact initial
  | cons label rest ih =>
    obtain ⟨parts,contained,rfl⟩ := initial
    exact ih (transfer parts contained label)

theorem selectMaskUnion_zero {size : Nat} (choices : List (Fin size)) (row : Fin size → Nat) :
    selectMaskUnion choices 0 row = 0 := by
  induction choices with
  | nil => rfl
  | cons first rest ih => simp [selectMaskUnion,ih]

theorem selectMaskUnion_or {size : Nat} (choices : List (Fin size)) (row : Fin size → Nat) (a b : Nat) :
    selectMaskUnion choices (a ||| b) row =
      selectMaskUnion choices a row ||| selectMaskUnion choices b row := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_or,Bool.or_eq_true_iff,selectMaskUnion_bit]
  constructor
  · rintro ⟨source,listed,fromA | fromB,on⟩
    · exact Or.inl ⟨source,listed,fromA,on⟩
    · exact Or.inr ⟨source,listed,fromB,on⟩
  · rintro (⟨source,listed,atA,on⟩ | ⟨source,listed,atB,on⟩)
    · exact ⟨source,listed,Or.inl atA,on⟩
    · exact ⟨source,listed,Or.inr atB,on⟩

def maskContainedParts (bank : List Nat) (mask : Nat) : List Nat :=
  bank.filter (fun part => part &&& mask == part)

theorem maskContainedParts_complete (bank : List Nat) (mask : Nat)
    (verified : maskUnion (maskContainedParts bank mask) = mask) : MaskUnionOf bank mask :=
  ⟨maskContainedParts bank mask,fun _ listed => (List.mem_filter.mp listed).1,verified⟩

end CVLab
