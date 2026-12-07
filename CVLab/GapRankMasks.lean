import CVLab.ShortGapWords
import Init.Data.BitVec.Lemmas
import Init.Data.Vector.OfFn

namespace CVLab

private abbrev Masks (n lanes : Nat) := Vector (BitVec lanes) n

private def prependZero (tails : Masks n lanes) : Masks (n+1) lanes :=
  Vector.ofFn fun p =>
    if h : p.val = 0 then 0 else tails[p.val-1]'(by have := p.isLt; omega)

/-- The false branch occupies the low ranks, in the same order as `gapWords`. -/
private def prependBoth (low : Masks n l) (high : Masks n r) : Masks (n+1) (l+r) :=
  Vector.ofFn fun p =>
    if h : p.val = 0 then
      (BitVec.allOnes r ++ (0 : BitVec l)).cast (Nat.add_comm r l)
    else
      have i : p.val-1 < n := by have := p.isLt; omega
      (high[p.val-1] ++ low[p.val-1]).cast (Nat.add_comm r l)

private structure RankMasks (n : Nat) where
  clear : Masks n (gapCount .clear n)
  live : Masks n (gapCount .live n)
  oneDead : Masks n (gapCount .oneDead n)
  twoDead : Masks n (gapCount .twoDead n)

private def rankMasks : (n : Nat) → RankMasks n
  | 0 => ⟨#v[],#v[],#v[],#v[]⟩
  | n+1 =>
    let tails := rankMasks n
    ⟨prependBoth tails.clear tails.live, prependBoth tails.oneDead tails.live,
     prependZero tails.twoDead, prependZero tails.clear⟩

private def wordBit (words : List (List Bool)) (i rank : Nat) : Bool :=
  ((words[rank]?).getD [])[i]?.getD false

private def MasksAgree (rows : Masks n lanes) (words : List (List Bool)) : Prop :=
  ∀ i (fit : i < n) rank, rows[i].getLsbD rank = wordBit words i rank

private theorem wordBit_prefix (words : List (List Bool)) (bit : Bool) (i rank : Nat) :
    wordBit (words.map (bit :: ·)) i rank =
      if i = 0 then bit && decide (rank < words.length) else wordBit words (i-1) rank := by
  unfold wordBit
  simp only [List.getElem?_map]
  cases atRank : words[rank]? with
  | none =>
    have outside : ¬ rank < words.length := by
      have := List.getElem?_eq_none_iff.mp atRank
      omega
    cases i <;> simp [outside]
  | some tail =>
    have inside : rank < words.length := List.getElem?_eq_some_iff.mp atRank |>.1
    cases i <;> simp [inside]

private theorem wordBit_append (low high : List (List Bool)) (i rank : Nat) :
    wordBit (low++high) i rank =
      if rank < low.length then wordBit low i rank else wordBit high i (rank-low.length) := by
  simp only [wordBit,List.getElem?_append]
  split <;> rfl

private theorem prependZero_agrees
    {tails : Masks n lanes} {words : List (List Bool)} (agree : MasksAgree tails words) :
    MasksAgree (prependZero tails) (words.map (false :: ·)) := by
  intro i fit rank
  simp only [prependZero,Vector.getElem_ofFn,Fin.val_mk,wordBit_prefix]
  split
  · simp
  · exact agree (i-1) (by omega) rank

private theorem prependBoth_agrees
    {low : Masks n l} {high : Masks n r} {lowWords highWords : List (List Bool)}
    (lowSize : lowWords.length = l) (highSize : highWords.length = r)
    (agreeLow : MasksAgree low lowWords) (agreeHigh : MasksAgree high highWords) :
    MasksAgree (prependBoth low high) (lowWords.map (false :: ·) ++ highWords.map (true :: ·)) := by
  intro i fit rank
  simp only [prependBoth,Vector.getElem_ofFn,Fin.val_mk,wordBit_append,
    List.length_map,lowSize,wordBit_prefix,highSize]
  by_cases h : i = 0
  · have blank : (0 : BitVec l).getLsbD rank = false := BitVec.getLsbD_zero
    simp only [h,dif_pos trivial,if_true,BitVec.getLsbD_cast,BitVec.getLsbD_append,blank,
      BitVec.getLsbD_allOnes,Bool.false_and,Bool.true_and]
  · simp only [dif_neg h,if_neg h,BitVec.getLsbD_cast,BitVec.getLsbD_append]
    split
    · exact agreeLow (i-1) (by omega) rank
    · exact agreeHigh (i-1) (by omega) (rank-l)

private def RankMasks.get (rows : RankMasks n) (m : GapMemory) : Masks n (gapCount m n) :=
  match m with
  | .clear => rows.clear
  | .live => rows.live
  | .oneDead => rows.oneDead
  | .twoDead => rows.twoDead

private theorem rankMasks_agree (n : Nat) (m : GapMemory) :
    MasksAgree ((rankMasks n).get m) (gapWords m n) := by
  induction n generalizing m with
  | zero => intro i fit; omega
  | succ n ih =>
    cases m
    · simpa only [rankMasks,RankMasks.get,gapWords,gapAdvance,Option.toList,
        List.flatMap_cons,List.flatMap_nil,List.append_nil] using
        (prependBoth_agrees (gapWords_length .clear n) (gapWords_length .live n)
          (ih .clear) (ih .live))
    · simpa only [rankMasks,RankMasks.get,gapWords,gapAdvance,Option.toList,
        List.flatMap_cons,List.flatMap_nil,List.append_nil] using
        (prependBoth_agrees (gapWords_length .oneDead n) (gapWords_length .live n)
          (ih .oneDead) (ih .live))
    · simpa only [rankMasks,RankMasks.get,gapWords,gapAdvance,Option.toList,
        List.flatMap_cons,List.flatMap_nil,List.append_nil] using prependZero_agrees (ih .twoDead)
    · simpa only [rankMasks,RankMasks.get,gapWords,gapAdvance,Option.toList,
        List.flatMap_cons,List.flatMap_nil,List.append_nil] using prependZero_agrees (ih .clear)

/-- A column is built by concatenating masks from the four suffix states.
No list of accepted words needs to be materialized. -/
def gapRankMask (m : GapMemory) (n i : Nat) : BitVec (gapCount m n) :=
  if fit : i < n then ((rankMasks n).get m)[i] else 0

theorem gapRankMask_read (m : GapMemory) (n i rank : Nat) :
    (gapRankMask m n i).getLsbD rank = ((gapWords m n).getD rank []).getD i false := by
  by_cases fit : i < n
  · simpa only [gapRankMask,dif_pos fit,wordBit,List.getD_eq_getElem?_getD]
      using rankMasks_agree n m i fit rank
  · simp only [gapRankMask,dif_neg fit,List.getD_eq_getElem?_getD]
    have blank : (0 : BitVec (gapCount m n)).getLsbD rank = false := BitVec.getLsbD_zero
    rw [blank]
    cases seen : (gapWords m n)[rank]? with
    | none => rfl
    | some word =>
      have length := ((gapWords_mem m n word).mp (List.mem_of_getElem? seen)).1
      have absent : word[i]? = none := List.getElem?_eq_none_iff.mpr (by omega)
      simp only [Option.getD_some,absent,Option.getD_none]

end CVLab
