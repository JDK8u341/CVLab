import CVLab.EndpointColors

namespace CVLab

open BoundaryMachine

inductive UnionSpan (basis : List Nat) : Nat → Prop
  | empty : UnionSpan basis 0
  | generator {mask : Nat} : mask ∈ basis → UnionSpan basis mask
  | join {a b : Nat} : UnionSpan basis a → UnionSpan basis b → UnionSpan basis (a ||| b)

@[nospecialize] def unionHull (basis : List Nat) (mask : Nat) : Nat :=
  basis.foldr (fun member current => if member &&& mask = member then member ||| current else current) 0

theorem unionHull_spanned (basis : List Nat) (mask : Nat) : UnionSpan basis (unionHull basis mask) := by
  have included (group : List Nat) (part : ∀ v ∈ group, v ∈ basis) :
      UnionSpan basis (unionHull group mask) := by
    induction group with
    | nil => exact .empty
    | cons first rest ih =>
      have tail := ih (fun v p => part v (List.mem_cons_of_mem _ p))
      change UnionSpan basis (if first &&& mask = first then first ||| unionHull rest mask else unionHull rest mask)
      split
      · exact .join (.generator (part first List.mem_cons_self)) tail
      · exact tail
  exact included basis (fun _ p => p)

theorem unionHull_checked {basis : List Nat} {mask : Nat} (check : unionHull basis mask = mask) :
    UnionSpan basis mask := check ▸ unionHull_spanned basis mask

theorem packedBoundaryAccepts_union (left a b : Nat) :
    packedBoundaryAccepts left (a ||| b) = (packedBoundaryAccepts left a || packedBoundaryAccepts left b) := by
  simp only [packedBoundaryAccepts, Nat.and_or_distrib_left]
  apply Bool.eq_iff_iff.mpr
  have unionZero (x y : Nat) : x ||| y = 0 ↔ x = 0 ∧ y = 0 := by
    constructor
    · intro empty
      have bits (i : Nat) : x.testBit i = false ∧ y.testBit i = false := by
        have equal := congrArg (fun mask : Nat => mask.testBit i) empty
        simpa only [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] using equal
      exact ⟨Nat.eq_of_testBit_eq (fun i => (bits i).1.trans (Nat.zero_testBit i).symm),
        Nat.eq_of_testBit_eq (fun i => (bits i).2.trans (Nat.zero_testBit i).symm)⟩
    · rintro ⟨rfl,rfl⟩
      rfl
  simp only [bne_iff_ne, Bool.or_eq_true]
  exact (not_congr (unionZero _ _)).trans Decidable.not_and_iff_not_or_not

theorem packedAdvance_empty (ports : Nat) (table : PortTable) (label : Fin 128) :
    (packedEndpointMachine ports table 0).advance label 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro bit
  apply Bool.eq_iff_iff.mpr
  change (readLabelMask (packedEndpointTransfers ports table 0) label).testBit bit = true ↔ _
  simp only [packedEndpointTransfers_member, Nat.zero_testBit, Bool.false_eq_true, false_and, exists_false]

theorem packedAdvance_union (ports : Nat) (table : PortTable) (out a b : Nat) (label : Fin 128) :
    let model := packedEndpointMachine ports table out
    model.advance label (a ||| b) = model.advance label a ||| model.advance label b := by
  dsimp only
  apply Nat.eq_of_testBit_eq
  intro bit
  apply Bool.eq_iff_iff.mpr
  change (readLabelMask (packedEndpointTransfers ports table (a ||| b)) label).testBit bit = true ↔
    ((readLabelMask (packedEndpointTransfers ports table a) label) |||
      readLabelMask (packedEndpointTransfers ports table b) label).testBit bit = true
  simp only [Nat.testBit_or, packedEndpointTransfers_member, Bool.or_eq_true]
  constructor
  · rintro ⟨p,ha | hb,edge⟩
    · exact Or.inl ⟨p,ha,edge⟩
    · exact Or.inr ⟨p,hb,edge⟩
  · rintro (⟨p,ha,edge⟩ | ⟨p,hb,edge⟩)
    · exact ⟨p,Or.inl ha,edge⟩
    · exact ⟨p,Or.inr hb,edge⟩

theorem colorImage_empty (classes : Array Nat) : colorImage classes 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro bit
  apply Bool.eq_iff_iff.mpr
  simp only [colorImage, packedEndpointBoundary_member, packedBoundaryAccepts, Nat.and_zero, bne_self_eq_false,
    Nat.zero_testBit, Bool.false_eq_true, and_false, exists_false]

theorem colorImage_union (classes : Array Nat) (a b : Nat) :
    colorImage classes (a ||| b) = colorImage classes a ||| colorImage classes b := by
  apply Nat.eq_of_testBit_eq
  intro bit
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_or, colorImage, packedEndpointBoundary_member, packedBoundaryAccepts_union, Bool.or_eq_true]
  constructor
  · rintro ⟨c,val,ha | hb⟩
    · exact Or.inl ⟨c,val,ha⟩
    · exact Or.inr ⟨c,val,hb⟩
  · rintro (⟨c,val,ha⟩ | ⟨c,val,hb⟩)
    · exact ⟨c,val,Or.inl ha⟩
    · exact ⟨c,val,Or.inr hb⟩

variable (ports : Nat) (raw : PortTable) (classes : Array Nat) (left : Nat) (basis : List Nat)

def rawUnionObserver : BoundaryMachine Nat (Fin 128) Bool := packedEndpointMachine ports raw left

def codedUnionObserver : BoundaryMachine Nat (Fin 128) Bool :=
  packedEndpointMachine classes.size (coloredPortTable ports raw classes) (colorImage classes left)

/-- It suffices to check transition, observation, and closure on generators under union.
Every candidate set reached from a spanned starting pool then admits the same encoding. -/
theorem colorImage_language_of_union
    (advanceGen : ∀ mask ∈ basis, ∀ label,
      (codedUnionObserver ports raw classes left).advance label (colorImage classes mask) =
        colorImage classes ((rawUnionObserver ports raw left).advance label mask))
    (emitGen : ∀ mask ∈ basis,
      (codedUnionObserver ports raw classes left).emit (colorImage classes mask) =
        (rawUnionObserver ports raw left).emit mask)
    (closedGen : ∀ mask ∈ basis, ∀ label, UnionSpan basis ((rawUnionObserver ports raw left).advance label mask))
    (start : Nat) (there : UnionSpan basis start) (word : List (Fin 128)) :
    (codedUnionObserver ports raw classes left).emit
      ((codedUnionObserver ports raw classes left).run (colorImage classes start) word) =
    (rawUnionObserver ports raw left).emit ((rawUnionObserver ports raw left).run start word) := by
  have exactStep {mask} (spanned : UnionSpan basis mask) (label : Fin 128) :
      (codedUnionObserver ports raw classes left).advance label (colorImage classes mask) =
        colorImage classes ((rawUnionObserver ports raw left).advance label mask) ∧
      UnionSpan basis ((rawUnionObserver ports raw left).advance label mask) := by
    induction spanned with
    | empty =>
      have rawEmpty := packedAdvance_empty ports raw label
      have codedEmpty := packedAdvance_empty classes.size (coloredPortTable ports raw classes) label
      simp only [rawUnionObserver, codedUnionObserver, colorImage_empty]
      rw [show (packedEndpointMachine ports raw left).advance label 0 = 0 from rawEmpty,
        show (packedEndpointMachine classes.size (coloredPortTable ports raw classes) (colorImage classes left)).advance
          label 0 = 0 from codedEmpty, colorImage_empty]
      exact ⟨rfl,.empty⟩
    | generator mem => exact ⟨advanceGen _ mem label,closedGen _ mem label⟩
    | @join a b ha hb iha ihb =>
      let rawStep := (rawUnionObserver ports raw left).advance label
      let codeStep := (codedUnionObserver ports raw classes left).advance label
      change codeStep (colorImage classes (a ||| b)) = colorImage classes (rawStep (a ||| b)) ∧
        UnionSpan basis (rawStep (a ||| b))
      have rawJoin : rawStep (a ||| b) = rawStep a ||| rawStep b := packedAdvance_union ports raw left a b label
      have codeJoin : codeStep (colorImage classes a ||| colorImage classes b) =
          codeStep (colorImage classes a) ||| codeStep (colorImage classes b) :=
        packedAdvance_union classes.size (coloredPortTable ports raw classes) (colorImage classes left) _ _ label
      have qa : codeStep (colorImage classes a) = colorImage classes (rawStep a) := iha.1
      have qb : codeStep (colorImage classes b) = colorImage classes (rawStep b) := ihb.1
      rw [colorImage_union, rawJoin, codeJoin, qa, qb, colorImage_union]
      exact ⟨rfl,.join iha.2 ihb.2⟩
  have exactEmit {mask} (spanned : UnionSpan basis mask) :
      (codedUnionObserver ports raw classes left).emit (colorImage classes mask) =
        (rawUnionObserver ports raw left).emit mask := by
    induction spanned with
    | empty => simp [colorImage_empty, rawUnionObserver, codedUnionObserver, packedEndpointMachine, packedBoundaryAccepts]
    | generator mem => exact emitGen _ mem
    | @join a b ha hb iha ihb =>
      rw [colorImage_union]
      change packedBoundaryAccepts (colorImage classes left) (colorImage classes _ ||| colorImage classes _) =
        packedBoundaryAccepts left (_ ||| _)
      change packedBoundaryAccepts (colorImage classes left) (colorImage classes a) = packedBoundaryAccepts left a at iha
      change packedBoundaryAccepts (colorImage classes left) (colorImage classes b) = packedBoundaryAccepts left b at ihb
      rw [packedBoundaryAccepts_union, packedBoundaryAccepts_union, iha, ihb]
  induction word generalizing start with
  | nil => exact exactEmit there
  | cons label trail ih =>
    simp only [run]
    rw [(exactStep there label).1]
    exact ih _ (exactStep there label).2

end CVLab
