import CVLab.StencilVerticalSeam

namespace CVLab.StencilCompletion

open OddSupport (readBits writeBits readBits_writeBits)

abbrev SeamSet := Vector (BitVec 32) 32
abbrev EdgeTable := Vector SeamSet 32

def seamHas (states : SeamSet) (s : RowSeam) : Bool :=
  readBits (states.get s.1) s.2

def edgeHas (edges : EdgeTable) (a b c : Row5) : Bool :=
  seamHas (edges.get a) (b,c)

def fullSeamSet : SeamSet := Vector.replicate 32 (~~~(0 : BitVec 32))

theorem fullSeamSet_has (s : RowSeam) : seamHas fullSeamSet s = true := by
  change (fullSeamSet[s.1.val]).getLsbD s.2.val = true
  rw [fullSeamSet,Vector.getElem_replicate,BitVec.getLsbD_not]
  change (decide (s.2.val < 32) && !(0#32).getLsbD s.2.val) = true
  simp only [s.2.isLt,decide_true,BitVec.getLsbD_zero,Bool.not_false,Bool.and_self]

private def unionRows : List Row5 → (Row5 → Bool) → (Row5 → BitVec 32) → BitVec 32
  | [], _, _ => 0
  | head::tail, take, rows =>
    if take head then rows head ||| unionRows tail take rows else unionRows tail take rows

private theorem unionRows_has (indices : List Row5) (take : Row5 → Bool)
    (rows : Row5 → BitVec 32) (c : Row5) :
    readBits (unionRows indices take rows) c = true ↔
      ∃ i ∈ indices, take i = true ∧ readBits (rows i) c = true := by
  induction indices with
  | nil => simp [unionRows,readBits]
  | cons head tail ih =>
    by_cases yes : take head = true
    · rw [unionRows,if_pos yes]
      simp only [readBits,BitVec.getLsbD_or,Bool.or_eq_true] at ih ⊢
      rw [ih]
      constructor
      · rintro (now | later)
        · exact ⟨head,List.mem_cons_self,yes,now⟩
        · obtain ⟨i,mem,allowed,edge⟩ := later
          exact ⟨i,List.mem_cons_of_mem _ mem,allowed,edge⟩
      · rintro ⟨i,mem,allowed,edge⟩
        rcases List.mem_cons.mp mem with rfl | mem
        · exact Or.inl edge
        · exact Or.inr ⟨i,mem,allowed,edge⟩
    · rw [unionRows,if_neg yes,ih]
      constructor
      · rintro ⟨i,mem,allowed,edge⟩
        exact ⟨i,List.mem_cons_of_mem _ mem,allowed,edge⟩
      · rintro ⟨i,mem,allowed,edge⟩
        rcases List.mem_cons.mp mem with rfl | mem
        · exact (yes allowed).elim
        · exact ⟨i,mem,allowed,edge⟩

def forwardRows (edges : EdgeTable) (old : SeamSet) : SeamSet :=
  Vector.ofFn fun b => unionRows (List.finRange 32) (fun a => seamHas old (a,b))
    (fun a => (edges.get a).get b)

theorem forwardRows_has (edges : EdgeTable) (old : SeamSet) (b c : Row5) :
    seamHas (forwardRows edges old) (b,c) = true ↔
      ∃ a, seamHas old (a,b) = true ∧ edgeHas edges a b c = true := by
  change readBits (forwardRows edges old)[b.val] c = true ↔ _
  simp only [forwardRows,Vector.getElem_ofFn,unionRows_has,mem_finRange,true_and,edgeHas,seamHas]

private theorem mask_and_nonzero (a b : BitVec 32) :
    a &&& b ≠ 0 ↔ ∃ c : Row5, readBits a c = true ∧ readBits b c = true := by
  constructor
  · intro nonzero
    apply Classical.byContradiction
    intro empty
    apply nonzero
    apply BitVec.eq_of_getLsbD_eq
    intro i inside
    change (a &&& b).getLsbD i = (0#32).getLsbD i
    rw [BitVec.getLsbD_and,BitVec.getLsbD_zero]
    exact Bool.eq_false_iff.mpr (fun hit =>
      empty ⟨⟨i,inside⟩,(Bool.and_eq_true_iff.mp hit)⟩)
  · rintro ⟨i,ha,hb⟩ zero
    have impossible : (a &&& b).getLsbD i.val = (0#32).getLsbD i.val :=
      congrArg (fun (bits : BitVec 32) => bits.getLsbD i.val) zero
    change a.getLsbD i.val = true at ha
    change b.getLsbD i.val = true at hb
    rw [BitVec.getLsbD_and,ha,hb,BitVec.getLsbD_zero] at impossible
    exact Bool.noConfusion impossible

def backwardRows (edges : EdgeTable) (after : SeamSet) : SeamSet :=
  Vector.ofFn fun a => writeBits fun b => ((edges.get a).get b &&& after.get b) != 0

theorem backwardRows_has (edges : EdgeTable) (after : SeamSet) (a b : Row5) :
    seamHas (backwardRows edges after) (a,b) = true ↔
      ∃ c, edgeHas edges a b c = true ∧ seamHas after (b,c) = true := by
  change readBits (backwardRows edges after)[a.val] b = true ↔ _
  simp only [backwardRows,Vector.getElem_ofFn,readBits_writeBits,bne_iff_ne]
  exact mask_and_nonzero _ _

/-- Each check only compares masks for one older input row. -/
def checkEdgeRow (high : Bool) (want : Row3) (edges : EdgeTable) (a : Row5) : Bool :=
  (List.finRange 32).all fun b => (List.finRange 32).all fun c =>
    edgeHas edges a b c == (middleRow high a b c == want)

theorem checkEdgeRow_sound {high : Bool} {want : Row3} {edges : EdgeTable} {a : Row5}
    (pass : checkEdgeRow high want edges a = true) (b c : Row5) :
    edgeHas edges a b c = (middleRow high a b c == want) :=
  beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp pass b (mem_finRange _)) c (mem_finRange _))

def checkEdgeRows (high : Bool) (want : Row3) (edges : EdgeTable) (first count : Nat) : Bool :=
  (List.range' first count).all fun a =>
    if inside : a < 32 then checkEdgeRow high want edges ⟨a,inside⟩ else false

theorem checkEdgeRows_sound {high : Bool} {want : Row3} {edges : EdgeTable} {first count : Nat}
    (pass : checkEdgeRows high want edges first count = true) (a : Row5)
    (lo : first ≤ a.val) (hi : a.val < first+count) :
    checkEdgeRow high want edges a = true := by
  have checked := List.all_eq_true.mp pass a.val (List.mem_range'_1.mpr ⟨lo,hi⟩)
  simpa only [dif_pos a.isLt] using checked

end CVLab.StencilCompletion
