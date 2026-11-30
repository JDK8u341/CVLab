import CVLab.StencilPortCoupling

namespace CVLab.StencilCompletion

open OddSupport (readBits)

private def orCollect : List (BitVec 32) → BitVec 32
  | [] => 0
  | row::rest => row ||| orCollect rest

private theorem orCollect_has (rows : List (BitVec 32)) (c : Row5) :
    readBits (orCollect rows) c = true ↔ ∃ row ∈ rows, readBits row c = true := by
  induction rows with
  | nil => simp [orCollect,readBits]
  | cons row rest ih =>
    change (row ||| orCollect rest).getLsbD c.val = true ↔ _
    rw [BitVec.getLsbD_or,Bool.or_eq_true]
    change (readBits row c = true ∨ readBits (orCollect rest) c = true) ↔ _
    rw [ih]
    constructor
    · rintro (yes | ⟨found,member,yes⟩)
      · exact ⟨row,List.mem_cons_self,yes⟩
      · exact ⟨found,List.mem_cons_of_mem _ member,yes⟩
    · rintro ⟨found,member,yes⟩
      rcases List.mem_cons.mp member with rfl | member
      · exact Or.inl yes
      · exact Or.inr ⟨found,member,yes⟩

/-- Collect the possible last rows from a mask of penultimate seams. -/
def endRowMask (edges : EdgeTable) (before : SeamSet) : BitVec 32 :=
  orCollect ((List.finRange 32).map fun a =>
    orCollect ((List.finRange 32).map fun b =>
      if seamHas before (a,b) then (edges.get a).get b else 0))

private theorem collect_map_has (f : Row5 → BitVec 32) (c : Row5) :
    readBits (orCollect ((List.finRange 32).map f)) c = true ↔ ∃ a, readBits (f a) c = true := by
  rw [orCollect_has]
  constructor
  · rintro ⟨row,mem,on⟩
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨a,on⟩
  · rintro ⟨a,on⟩
    exact ⟨f a,List.mem_map.mpr ⟨a,mem_finRange _,rfl⟩,on⟩

private theorem endRowMask_has (edges : EdgeTable) (before : SeamSet) (c : Row5) :
    readBits (endRowMask edges before) c = true ↔
      ∃ a b, seamHas before (a,b) = true ∧ edgeHas edges a b c = true := by
  unfold endRowMask
  simp only [collect_map_has]
  apply exists_congr
  intro a
  apply exists_congr
  intro b
  cases h : seamHas before (a,b)
  · simp [h,readBits]
  · simp [h,edgeHas,seamHas]

/-- Form the complete endpoint relation by a reachable two-row set and
    one union of tail masks. The first row is already pinned. -/
def windowEndRow (zero two : EdgeTable) (bottom : Row5) : BitVec 32 :=
  endRowMask zero (forwardRows two (two.get bottom))

theorem windowEndRow_exact (high : Bool) (zero two : EdgeTable)
    (zeroGood : ∀ a b c, edgeHas zero a b c = (middleRow high a b c == 0))
    (twoGood : ∀ a b c, edgeHas two a b c = (middleRow high a b c == 2))
    (bottom top : Row5) :
    readBits (windowEndRow zero two bottom) top = singleWindowEnds high bottom top := by
  apply Bool.eq_iff_iff.mpr
  rw [windowEndRow,endRowMask_has]
  simp only [forwardRows_has,show ∀ a b, seamHas (two.get bottom) (a,b) = edgeHas two bottom a b from
    fun _ _ => rfl,zeroGood,twoGood,beq_iff_eq,singleWindowEnds,List.any_eq_true,mem_finRange,true_and,
    rowConstraints,Bool.and_eq_true]
  constructor
  · rintro ⟨mid,above,⟨below,first,second⟩,last⟩
    exact ⟨below,mid,above,⟨first,second⟩,last⟩
  · rintro ⟨below,mid,above,⟨first,second⟩,last⟩
    exact ⟨mid,above,⟨below,first,second⟩,last⟩

def exactlyOneOf (a b c : Bool) : Bool :=
  (a && !b && !c) || (!a && b && !c) || (!a && !b && c)

def endsFormula (high : Bool) (bottom top : Row5) : Bool :=
  high ||
    !(bottom.val.testBit 1 && bottom.val.testBit 2 && bottom.val.testBit 3 &&
      exactlyOneOf (top.val.testBit 1) (top.val.testBit 2) (top.val.testBit 3))

def checkEndpointRow (high : Bool) (zero two : EdgeTable) (penultimate : EdgeTable)
    (last : SeamSet) (bottom : Row5) : Bool :=
  (forwardRows two (two.get bottom) == penultimate.get bottom) &&
    (endRowMask zero (penultimate.get bottom) == last.get bottom) &&
    ((List.finRange 32).all fun top => readBits (last.get bottom) top == endsFormula high bottom top)

def checkEndpointRows (high : Bool) (zero two : EdgeTable) (penultimate : EdgeTable)
    (last : SeamSet) (start count : Nat) : Bool :=
  (List.range' start count).all fun index =>
    if bound : index < 32 then checkEndpointRow high zero two penultimate last ⟨index,bound⟩ else false

theorem checkEndpointRows_sound {high : Bool} {zero two : EdgeTable} {penultimate : EdgeTable}
    {last : SeamSet} {start count : Nat} (pass : checkEndpointRows high zero two penultimate last start count = true)
    (bottom : Row5) (lo : start ≤ bottom.val) (hi : bottom.val < start+count) :
    checkEndpointRow high zero two penultimate last bottom = true := by
  have checked := List.all_eq_true.mp pass bottom.val (List.mem_range'_1.mpr ⟨lo,hi⟩)
  simpa only [dif_pos bottom.isLt] using checked

theorem checkEndpointRow_sound {high : Bool} {zero two : EdgeTable} {penultimate : EdgeTable}
    {last : SeamSet} {bottom : Row5} (pass : checkEndpointRow high zero two penultimate last bottom = true)
    (top : Row5) : readBits (windowEndRow zero two bottom) top = endsFormula high bottom top := by
  simp only [checkEndpointRow,Bool.and_eq_true,beq_iff_eq] at pass
  rw [windowEndRow,pass.1.1,pass.1.2]
  exact beq_iff_eq.mp (List.all_eq_true.mp pass.2 top (mem_finRange _))

end CVLab.StencilCompletion
