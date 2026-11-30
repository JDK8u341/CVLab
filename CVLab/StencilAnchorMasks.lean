import CVLab.StencilProjectionPaths

namespace CVLab.StencilCompletion

open OddSupport (readBits)

private def shiftRow (a b : Row5) : Row5 := (rowWord a ^^^ rowWord b).toFin

def anchorCandidates (source : Row5 → Row5 → BitVec 32) (delta : RowSeam) :
    List RowSeam → BitVec 32 → BitVec 32
  | [], remaining => remaining
  | (a,b)::rest, remaining =>
    if remaining == 0 then 0 else
      anchorCandidates source delta rest (remaining &&& source (shiftRow a delta.1) (shiftRow b delta.2))

private theorem anchorCandidates_has (source : Row5 → Row5 → BitVec 32) (delta : RowSeam)
    (anchors : List RowSeam) (remaining : BitVec 32) (c : Row5)
    (initial : readBits remaining c = true)
    (closed : ∀ p ∈ anchors, readBits (source (shiftRow p.1 delta.1) (shiftRow p.2 delta.2)) c = true) :
    readBits (anchorCandidates source delta anchors remaining) c = true := by
  induction anchors generalizing remaining with
  | nil => exact initial
  | cons p rest ih =>
    rcases p with ⟨a,b⟩
    have nonzero : (remaining == 0) = false := Bool.eq_false_iff.mpr (fun yes => by
      have empty : remaining = 0#32 := beq_iff_eq.mp yes
      rw [empty] at initial
      exact Bool.noConfusion ((BitVec.getLsbD_zero (i := c.val) (w := 32)).symm.trans initial))
    simp only [anchorCandidates,nonzero,Bool.false_eq_true,if_false]
    apply ih
    · have included := closed (a,b) List.mem_cons_self
      change readBits (remaining &&& source (shiftRow a delta.1) (shiftRow b delta.2)) c = true
      rw [show readBits (remaining &&& source (shiftRow a delta.1) (shiftRow b delta.2)) c =
        (readBits remaining c && readBits (source (shiftRow a delta.1) (shiftRow b delta.2)) c)
        from BitVec.getLsbD_and,initial,included]
      rfl
    · exact fun p mem => closed p (List.mem_cons_of_mem _ mem)

def checkAnchors (source : Row5 → Row5 → BitVec 32) (anchors : List RowSeam)
    (first size : Nat) : Bool :=
  (List.range' first size).all fun row =>
    if fit : row < 32 then
      let a : Row5 := ⟨row,fit⟩
      (List.finRange 32).all fun b =>
        anchorCandidates source (a,b) anchors (~~~(0 : BitVec 32)) ==
          (if a == 0 && b == 0 then 1 else 0)
    else false

theorem checkAnchors_sound {source : Row5 → Row5 → BitVec 32} {anchors : List RowSeam}
    {first size : Nat} (ok : checkAnchors source anchors first size = true)
    (a b : Row5) (lo : first ≤ a.val) (hi : a.val < first+size) :
    anchorCandidates source (a,b) anchors (~~~(0 : BitVec 32)) = (if a == 0 && b == 0 then 1 else 0) := by
  have checked := List.all_eq_true.mp ok a.val (List.mem_range'_1.mpr ⟨lo,hi⟩)
  have row : (List.finRange 32).all (fun b =>
      anchorCandidates source (a,b) anchors (~~~(0 : BitVec 32)) ==
        (if a == 0 && b == 0 then 1 else 0)) = true := by
    simpa only [dif_pos a.isLt] using checked
  exact beq_iff_eq.mp (List.all_eq_true.mp row b (mem_finRange b))

def anchorSeen (edges : EdgeTable) (left right : SeamSet) (anchors : List RowSeam) : Bool :=
  anchors.all fun p => allowedProjection edges left right (packTriple p.1 p.2 0)

theorem no_local_period_of_anchors (edges : EdgeTable) (left right : SeamSet)
    (source : Row5 → Row5 → BitVec 32) (anchors : List RowSeam)
    (covers : ∀ a b c, allowedProjection edges left right (packTriple a b c) = true →
      readBits (source a b) c = true)
    (occurs : anchorSeen edges left right anchors = true)
    (checked : ∀ a b, anchorCandidates source (a,b) anchors (~~~(0 : BitVec 32)) =
      (if a == 0 && b == 0 then 1 else 0))
    (delta : BitVec 15)
    (closed : ∀ t, allowedProjection edges left right t = true → allowedProjection edges left right (t ^^^ delta) = true) :
    delta = 0 := by
  obtain ⟨a,b,c,rfl⟩ := triple_surj delta
  have transform (p : RowSeam) : packTriple p.1 p.2 0 ^^^ packTriple a b c =
      packTriple (shiftRow p.1 a) (shiftRow p.2 b) c := by
    unfold packTriple shiftRow
    simp only [rowWord,BitVec.ofFin_toFin]
    change (((0#5) ++ rowWord p.2 ++ rowWord p.1) ^^^ (rowWord c ++ rowWord b ++ rowWord a)) =
      rowWord c ++ (rowWord p.2 ^^^ rowWord b) ++ (rowWord p.1 ^^^ rowWord a)
    rw [BitVec.xor_append (w := 10) (v := 5),BitVec.xor_append (w := 5) (v := 5),BitVec.zero_xor]
  have initial : readBits (~~~(0 : BitVec 32)) c = true := fullSeamSet_has (0,c)
  have bit := anchorCandidates_has source (a,b) anchors _ c initial (fun p mem => by
    have yes := closed _ (List.all_eq_true.mp occurs p mem)
    rw [transform] at yes
    exact covers _ _ _ yes)
  rw [checked] at bit
  by_cases pos : a = 0 ∧ b = 0
  · obtain ⟨rfl,rfl⟩ := pos
    change (1#32).getLsbD c.val = true at bit
    have zero : c.val = 0 := by
      have eq : (2^0 : Nat).testBit c.val = true := bit
      rw [Nat.testBit_two_pow] at eq
      exact (of_decide_eq_true eq).symm
    rw [show c = 0 from Fin.ext zero]
    rfl
  · have flags : (a == 0 && b == 0) = false := Bool.eq_false_iff.mpr (fun hit => by
      simp only [Bool.and_eq_true,beq_iff_eq] at hit
      exact pos hit)
    simp only [flags,Bool.false_eq_true,if_false] at bit
    change (0#32).getLsbD c.val = true at bit
    rw [BitVec.getLsbD_zero] at bit
    cases bit

def checkSeamSubset (small big : SeamSet) : Bool :=
  (List.finRange 32).all fun a => (List.finRange 32).all fun b =>
    !seamHas small (a,b) || seamHas big (a,b)

theorem checkSeamSubset_sound {small big : SeamSet} (checked : checkSeamSubset small big = true)
    (a b : Row5) (present : seamHas small (a,b) = true) : seamHas big (a,b) = true := by
  have bit := List.all_eq_true.mp (List.all_eq_true.mp checked a (mem_finRange a)) b (mem_finRange b)
  simpa only [present,Bool.not_true,Bool.false_or] using bit

theorem rawProjection_covers (edges : EdgeTable) (left right : SeamSet) (a b c : Row5)
    (present : allowedProjection edges left right (packTriple a b c) = true) :
    readBits ((edges.get a).get b) c = true := by
  rw [allowedProjection_pack,Bool.and_eq_true,Bool.and_eq_true] at present
  exact present.1.2

theorem broadProjection_covers (edges : EdgeTable) (left right broad : SeamSet)
    (incl : ∀ a b, seamHas left (a,b) = true → seamHas broad (a,b) = true) (a b c : Row5)
    (present : allowedProjection edges left right (packTriple a b c) = true) :
    readBits (profileMask edges broad fullSeamSet a b) c = true := by
  rw [allowedProjection_pack,Bool.and_eq_true,Bool.and_eq_true] at present
  have desired : allowedProjection edges broad fullSeamSet (packTriple a b c) = true := by
    rw [allowedProjection_pack,Bool.and_eq_true,Bool.and_eq_true]
    exact ⟨⟨incl a b present.1.1,present.1.2⟩,fullSeamSet_has _⟩
  rwa [allowedProjection,unpackRows_triple] at desired

end CVLab.StencilCompletion
