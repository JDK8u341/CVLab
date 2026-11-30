import CVLab.StencilPreimageBounds

namespace CVLab.StencilCompletion

def oneHot (input : BitVec 3) : Bool := input == 1 || input == 2 || input == 4

def clauseSeed (input : BitVec 3) : Config :=
  finitePattern ([(-2,-2),(-1,-2)] ++
    (if input.getLsbD 0 then [(-1,-1)] else []) ++
    (if input.getLsbD 1 then [(0,0)] else []) ++
    (if input.getLsbD 2 then [(0,-2)] else []))

set_option maxRecDepth 12000 in
theorem clauseSeed_exact (high : Bool) (input : BitVec 3) :
    (timedCode high 1 (0,0) (clauseSeed input) == 1) = oneHot input :=
  (by decide +kernel : ∀ (high : Bool) (input : Fin 8),
    (timedCode high 1 (0,0) (clauseSeed (BitVec.ofFin input)) == 1) = oneHot (BitVec.ofFin input))
    high input.toFin

/-- Solutions of affine equations, even after projection from a larger
    space of hidden variables, are closed under a ternary XOR. The pinned
    stencil relation violates that necessary property. -/
theorem clause_not_affine (high : Bool) :
    ¬ (∀ a b c : BitVec 3,
      timedCode high 1 (0,0) (clauseSeed a) = 1 →
      timedCode high 1 (0,0) (clauseSeed b) = 1 →
      timedCode high 1 (0,0) (clauseSeed c) = 1 →
      timedCode high 1 (0,0) (clauseSeed (a ^^^ b ^^^ c)) = 1) := by
  intro affine
  have valid (x : BitVec 3) : timedCode high 1 (0,0) (clauseSeed x) = 1 ↔ oneHot x = true := by
    rw [← clauseSeed_exact high x,beq_iff_eq]
  have falseResult := affine 1 2 4 ((valid 1).mpr rfl) ((valid 2).mpr rfl) ((valid 4).mpr rfl)
  exact (by decide : oneHot (1 ^^^ 2 ^^^ 4) ≠ true) ((valid _).mp falseResult)

structure ClauseSlot (Name : Type) where
  anchor : Point
  left : Name
  middle : Name
  right : Name

def ClauseSlot.input {Name : Type} (slot : ClauseSlot Name) (values : Name → Bool) : BitVec 3 :=
  BitVec.ofNat 3 (bit (values slot.left)+2*bit (values slot.middle)+4*bit (values slot.right))

theorem ClauseSlot.input_exact {Name : Type} (slot : ClauseSlot Name) (values : Name → Bool) :
    oneHot (slot.input values) = true ↔
      bit (values slot.left)+bit (values slot.middle)+bit (values slot.right) = 1 := by
  unfold ClauseSlot.input
  cases values slot.left <;> cases values slot.middle <;> cases values slot.right <;> decide

def SlotSeparated {Name : Type} (a b : ClauseSlot Name) : Prop := ¬ within 4 a.anchor b.anchor

def assemble {Name : Type} (values : Name → Bool) : List (ClauseSlot Name) → Config
  | [] => fun _ => false
  | head::tail => fun site =>
    if within 2 head.anchor site then shift head.anchor (clauseSeed (head.input values)) site
    else assemble values tail site

theorem assemble_agrees {Name : Type} (values : Name → Bool) (slots : List (ClauseSlot Name))
    (separated : slots.Pairwise SlotSeparated) (slot : ClauseSlot Name) (included : slot ∈ slots) :
    agreeWithin 2 slot.anchor (assemble values slots) (shift slot.anchor (clauseSeed (slot.input values))) := by
  induction slots with
  | nil => cases included
  | cons head tail ih =>
    intro site near
    rcases List.mem_cons.mp included with rfl | later
    · simp only [assemble,if_pos near]
    · have disjoint := (List.pairwise_cons.mp separated).1 slot later
      have outside : ¬ within 2 head.anchor site := fun overlap => disjoint (by omega)
      simpa only [assemble,if_neg outside] using ih (List.pairwise_cons.mp separated).2 later site near

private theorem mask_shift (p : Point) (state : Config) :
    readMask p (shift p state) = readMask (0,0) state := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases bound : i < 9
  · rw [readMask_bit _ _ ⟨i,bound⟩,readMask_bit _ _ ⟨i,bound⟩]
    have point : sub (add p offsets[i]) p = add (0,0) offsets[i] := by
      apply Prod.ext <;> simp only [sub,add,Prod.fst,Prod.snd] <;> omega
    simp [shift,point]
  · rw [mask_bit_outside _ (by omega : 9 ≤ i),mask_bit_outside _ (by omega : 9 ≤ i)]

private theorem anchored_clause (high : Bool) (anchor : Point) (input : BitVec 3) :
    timedCode high 1 anchor (shift anchor (clauseSeed input)) = 1 ↔ oneHot input = true := by
  have shiftMask : timedCode high 1 anchor (shift anchor (clauseSeed input)) =
      timedCode high 1 (0,0) (clauseSeed input) := by
    unfold timedCode
    rw [evolve_shift,mask_shift]
  rw [shiftMask,← clauseSeed_exact,beq_iff_eq]

/-- An arbitrary family of three-input exact-one clauses can share
    named Boolean ports. Clause stencils live in disjoint physical boxes. -/
theorem clause_layout_exact {Name : Type} (high : Bool) (slots : List (ClauseSlot Name))
    (separated : slots.Pairwise SlotSeparated) (values : Name → Bool) :
    (∀ slot ∈ slots, timedCode high 1 slot.anchor (assemble values slots) = 1) ↔
      ∀ slot ∈ slots, bit (values slot.left)+bit (values slot.middle)+bit (values slot.right) = 1 := by
  have slotIff (slot : ClauseSlot Name) (included : slot ∈ slots) :
      timedCode high 1 slot.anchor (assemble values slots) = 1 ↔
        bit (values slot.left)+bit (values slot.middle)+bit (values slot.right) = 1 := by
    have same := congrArg (representative high) (timed_mask_congr (rule high) 1 slot.anchor _ _
      (assemble_agrees values slots separated slot included))
    change timedCode high 1 slot.anchor (assemble values slots) =
      timedCode high 1 slot.anchor (shift slot.anchor (clauseSeed (slot.input values))) at same
    rw [same,anchored_clause,slot.input_exact values]
  constructor
  · exact fun ok slot included => (slotIff slot included).mp (ok slot included)
  · exact fun ok slot included => (slotIff slot included).mpr (ok slot included)

def clauseSlots {Name : Type} {count : Nat} (clause : Fin count → Name × Name × Name) :
    List (ClauseSlot Name) :=
  (List.finRange count).map fun i =>
    ⟨(5*i.val,0),(clause i).1,(clause i).2.1,(clause i).2.2⟩

theorem clauseSlots_separated {Name : Type} {count : Nat} (clause : Fin count → Name × Name × Name) :
    (clauseSlots clause).Pairwise SlotSeparated := by
  apply List.pairwise_map.mpr
  apply (finRange_distinct count).imp
  intro i j different
  intro close
  apply different
  apply Fin.ext
  change within 4 ((5*(i.val : Int),0) : Point) ((5*(j.val : Int),0) : Point) at close
  omega

/-- Compiling a finite exact-one instance takes one fixed-size field
    per clause. Equal names refer to the same boundary value. -/
theorem clause_formula_exact {Name : Type} {count : Nat} (high : Bool)
    (clause : Fin count → Name × Name × Name) :
    (∃ values : Name → Bool, ∀ slot ∈ clauseSlots clause,
      timedCode high 1 slot.anchor (assemble values (clauseSlots clause)) = 1) ↔
    ∃ values : Name → Bool, ∀ i,
      bit (values (clause i).1)+bit (values (clause i).2.1)+bit (values (clause i).2.2) = 1 := by
  apply exists_congr
  intro values
  rw [clause_layout_exact high _ (clauseSlots_separated clause) values]
  constructor
  · intro fits i
    exact fits _ (List.mem_map.mpr ⟨i,mem_finRange _,rfl⟩)
  · intro fits slot listed
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp listed
    exact fits i

/-- No system of affine GF(2) equations with any number of hidden variables
    can describe this three-port preimage relation by existential projection. -/
theorem clause_has_no_affine_projection (high : Bool) (hidden equations : Nat) :
    ¬ ∃ encode : BitVec (3+hidden) → BitVec equations, ∃ target : BitVec equations,
      (∀ x y, encode (x ^^^ y) = encode x ^^^ encode y ^^^ encode 0) ∧
      ∀ ports, timedCode high 1 (0,0) (clauseSeed ports) = 1 ↔
        ∃ aux : BitVec hidden, encode (ports ++ aux) = target := by
  rintro ⟨encode,target,affine,projection⟩
  apply clause_not_affine high
  intro a b c aa bb cc
  obtain ⟨u,hu⟩ := (projection a).mp aa
  obtain ⟨v,hv⟩ := (projection b).mp bb
  obtain ⟨w,hw⟩ := (projection c).mp cc
  apply (projection (a ^^^ b ^^^ c)).mpr
  refine ⟨u ^^^ v ^^^ w,?_⟩
  have grouped : ((a ^^^ b ^^^ c) ++ (u ^^^ v ^^^ w)) = ((a ++ u) ^^^ (b ++ v) ^^^ (c ++ w)) := by
    rw [BitVec.xor_append,BitVec.xor_append]
  rw [grouped,affine,affine,hu,hv,hw]
  rw [BitVec.xor_self,BitVec.zero_xor,BitVec.xor_comm (encode 0) target,
    BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]

end CVLab.StencilCompletion
