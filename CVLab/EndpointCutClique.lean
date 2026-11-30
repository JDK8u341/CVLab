import CVLab.EndpointCutReplay

namespace CVLab

open BoundaryMachine

/-- Each disjoint pair of observed masks witnesses all cross-pairs of histories at once. -/
@[nospecialize] def cutConflictMask (pairs : List (Nat × Nat)) (port : Nat) : Nat :=
  pairs.foldr (fun (left,right) rest =>
    (if left.testBit port then right else 0) ||| (if right.testBit port then left else 0) ||| rest) 0

theorem cutConflictMask_member (pairs : List (Nat × Nat)) (a b : Nat) :
    (cutConflictMask pairs a).testBit b = true ↔
      ∃ w ∈ pairs, (w.1.testBit a = true ∧ w.2.testBit b = true) ∨
        (w.1.testBit b = true ∧ w.2.testBit a = true) := by
  induction pairs with
  | nil => simp [cutConflictMask]
  | cons head rest ih =>
    rcases head with ⟨left,right⟩
    have first (set other : Nat) :
        (if set.testBit a then other else 0).testBit b = true ↔ set.testBit a = true ∧ other.testBit b = true := by
      cases bit : set.testBit a <;> simp [bit]
    change (((if left.testBit a then right else 0) ||| (if right.testBit a then left else 0)) |||
      cutConflictMask rest a).testBit b = true ↔ _
    simp only [Nat.testBit_or, Bool.or_eq_true, first, ih]
    constructor
    · rintro ((chosen | flipped) | ⟨p,found,yes⟩)
      · exact ⟨(left,right),List.mem_cons_self,.inl chosen⟩
      · exact ⟨(left,right),List.mem_cons_self,.inr ⟨flipped.2,flipped.1⟩⟩
      · exact ⟨p,List.mem_cons_of_mem _ found,yes⟩
    · rintro ⟨p,found,yes⟩
      rcases List.mem_cons.mp found with rfl | found
      · rcases yes with here | here
        · exact .inl (.inl here)
        · exact .inl (.inr ⟨here.2,here.1⟩)
      · exact .inr ⟨p,found,yes⟩

def checkCutCliqueRow (pairs : List (Nat × Nat)) (clique port : Nat) : Bool :=
  ((cutConflictMask pairs port ||| 2 ^ port) &&& clique) == clique

theorem cutClique_conflicts {Left Right : Type} {ports count : Nat}
    (left : Left → Fin ports → Prop) (right : Right → Fin ports → Prop)
    (pairs : List (Nat × Nat)) (atPort : Fin count → Fin ports) (clique : Nat)
    (size : packStateSet (List.ofFn atPort) = clique)
    (distinct : ∀ a b, atPort a = atPort b → a = b)
    (witness : ∀ w ∈ pairs, w.1 &&& w.2 = 0 ∧
      ∃ l r, (∀ p : Fin ports, w.1.testBit p.val = true ↔ left l p) ∧
        (∀ p : Fin ports, w.2.testBit p.val = true ↔ right r p))
    (checked : ∀ i, checkCutCliqueRow pairs clique (atPort i).val = true)
    (i j : Fin count) (different : i ≠ j) :
    CutConflict left right (atPort i) (atPort j) ∨ CutConflict left right (atPort j) (atPort i) := by
  have mark : clique.testBit (atPort j).val = true := by
    rw [← size, packStateSet_bit]
    exact ⟨atPort j,List.mem_ofFn.mpr ⟨j,rfl⟩,rfl⟩
  have apart : (atPort i).val ≠ (atPort j).val := fun same => different (distinct _ _ (Fin.ext same))
  have covered := congrArg (fun bits : Nat => bits.testBit (atPort j).val)
    (beq_iff_eq.mp (checked i))
  change (((cutConflictMask pairs (atPort i).val ||| 2 ^ (atPort i).val) &&& clique).testBit (atPort j).val) =
    clique.testBit (atPort j).val at covered
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow, decide_eq_false apart,
    Bool.or_false, mark, Bool.and_true] at covered
  obtain ⟨w,listed,sides⟩ := (cutConflictMask_member pairs _ _).mp covered
  obtain ⟨separated,l,r,readL,readR⟩ := witness w listed
  have absent : ¬ SharedPort left right l r := by
    rintro ⟨p,lh,rh⟩
    have merged := congrArg (fun bits : Nat => bits.testBit p.val) separated
    simp only [Nat.testBit_and, (readL p).mpr lh, (readR p).mpr rh, Bool.true_and, Nat.zero_testBit] at merged
    contradiction
  exact sides.imp
    (fun ⟨a,b⟩ => ⟨l,r,(readL _).mp a,(readR _).mp b,absent⟩)
    (fun ⟨a,b⟩ => ⟨l,r,(readL _).mp a,(readR _).mp b,absent⟩)

end CVLab
