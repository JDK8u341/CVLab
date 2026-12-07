import CVLab.ShortGapWords

namespace CVLab

private structure SuffixCounts where
  clear : Nat
  live : Nat
  oneDead : Nat
  twoDead : Nat

private def SuffixCounts.get (counts : SuffixCounts) (memory : GapMemory) : Nat :=
  match memory with
  | .clear => counts.clear
  | .live => counts.live
  | .oneDead => counts.oneDead
  | .twoDead => counts.twoDead

/-- A single backwards pass shares the four count recurrences. The
second component visits shorter suffixes in the order required by decoding. -/
private def countStack : Nat → SuffixCounts × List SuffixCounts
  | 0 => (⟨1,1,1,1⟩,[])
  | n+1 =>
    let (suffix,rest) := countStack n
    (⟨suffix.clear+suffix.live,suffix.oneDead+suffix.live,suffix.twoDead,suffix.clear⟩,
     suffix :: rest)

private theorem countStack_exact (n : Nat) (memory : GapMemory) :
    (countStack n).1.get memory = gapCount memory n := by
  induction n generalizing memory with
  | zero => cases memory <;> rfl
  | succ n ih =>
    cases memory <;> simp only [countStack,SuffixCounts.get,gapCount]
    · change (countStack n).1.get .clear + (countStack n).1.get .live = _
      rw [ih,ih]
    · change (countStack n).1.get .oneDead + (countStack n).1.get .live = _
      rw [ih,ih]
    · exact ih .twoDead
    · exact ih .clear

private def unrankWith : List SuffixCounts → GapMemory → Nat → Option (List Bool)
  | [], _, rank => if rank = 0 then some [] else none
  | counts :: rest, memory, rank =>
    let zero := gapAdvance memory false
    let below := (zero.map counts.get).getD 0
    if rank < below then
      zero.bind fun next => (unrankWith rest next rank).map (false :: ·)
    else
      (gapAdvance memory true).bind fun next =>
        (unrankWith rest next (rank-below)).map (true :: ·)

/-- Select a legal word by its rank using only the grammar's suffix counts. -/
def gapUnrank (memory : GapMemory) (width rank : Nat) : Option (List Bool) :=
  unrankWith (countStack width).2 memory rank

theorem gapUnrank_exact (memory : GapMemory) (width rank : Nat) :
    gapUnrank memory width rank = (gapWords memory width)[rank]? := by
  induction width generalizing memory rank with
  | zero => cases rank <;> simp [gapUnrank,countStack,unrankWith,gapWords]
  | succ width ih =>
    cases memory <;>
      simp only [gapUnrank,countStack,unrankWith,gapAdvance,Option.map_some',Option.getD_some,
        Option.bind,countStack_exact,gapWords,Option.toList,
        List.flatMap_cons,List.flatMap_nil,List.append_nil,List.getElem?_append,List.length_map,
        gapWords_length,List.getElem?_map]
    · split <;> rw [← ih] <;> rfl
    · split <;> rw [← ih] <;> rfl
    · split
      · rw [← ih]
        rfl
      · rw [List.getElem?_eq_none_iff.mpr (by rw [gapWords_length]; omega)]
        rfl
    · split
      · rw [← ih]
        rfl
      · rw [List.getElem?_eq_none_iff.mpr (by rw [gapWords_length]; omega)]
        rfl

theorem gapUnrank_exists_iff (memory : GapMemory) (width rank : Nat) :
    (∃ word, gapUnrank memory width rank = some word) ↔ rank < gapCount memory width := by
  rw [gapUnrank_exact]
  have frames := gapWords_length memory width
  constructor
  · intro ⟨_,found⟩
    simpa only [frames] using (List.getElem?_eq_some_iff.mp found).1
  · intro fits
    have inside : rank < (gapWords memory width).length := by simpa only [frames]
    exact ⟨_,List.getElem?_eq_getElem inside⟩

theorem gapUnrank_valid (memory : GapMemory) (width rank : Nat) (word : List Bool)
    (selected : gapUnrank memory width rank = some word) :
    word.length = width ∧ gapWordCheck memory word = true :=
  (gapWords_mem memory width word).mp (List.mem_of_getElem?
    ((gapUnrank_exact memory width rank).symm.trans selected))

/-- A checked rank has a total decoder, including when the word is empty. -/
def decodeGapRank (memory : GapMemory) (width : Nat) (rank : Fin (gapCount memory width)) : List Bool :=
  (gapUnrank memory width rank.val).get (by
    obtain ⟨word,selected⟩ := (gapUnrank_exists_iff memory width rank.val).mpr rank.isLt
    simp only [selected,Option.isSome_some])

theorem decodeGapRank_exact (memory : GapMemory) (width : Nat) (rank : Fin (gapCount memory width)) :
    decodeGapRank memory width rank = (gapWords memory width)[rank.val]'(by
      rw [gapWords_length]
      exact rank.isLt) := by
  have found := gapUnrank_exact memory width rank.val
  rw [List.getElem?_eq_getElem (by rw [gapWords_length]; exact rank.isLt)] at found
  exact Option.some.inj ((Option.some_get _).trans found)

private def rankWith : List SuffixCounts → GapMemory → List Bool → Option Nat
  | [], _, [] => some 0
  | counts :: rest, memory, letter :: tail =>
    (gapAdvance memory letter).bind fun next =>
      (rankWith rest next tail).map fun subrank =>
        if letter then (gapAdvance memory false |>.map counts.get).getD 0 + subrank else subrank
  | _, _, _ => none

/-- Encode a legal word with the same suffix table used by the decoder. -/
def gapRank (memory : GapMemory) (word : List Bool) : Option Nat :=
  rankWith (countStack word.length).2 memory word

private theorem gapRank_cons (memory : GapMemory) (letter : Bool) (tail : List Bool) :
    gapRank memory (letter :: tail) =
      (gapAdvance memory letter).bind (fun next => (gapRank next tail).map fun subrank =>
        if letter then
          ((gapAdvance memory false).map ((countStack tail.length).1.get)).getD 0 + subrank
        else subrank) := rfl

theorem gapRank_exists_iff (memory : GapMemory) (word : List Bool) :
    (∃ rank, gapRank memory word = some rank) ↔ gapWordCheck memory word = true := by
  induction word generalizing memory with
  | nil => exact ⟨fun _ => rfl, fun _ => ⟨0,rfl⟩⟩
  | cons letter tail ih =>
    rw [gapRank_cons,gapWordCheck]
    cases follow : gapAdvance memory letter with
    | none => simp
    | some next =>
      cases tailRank : gapRank next tail with
      | none =>
        have invalid : ¬ gapWordCheck next tail = true := by
          intro valid
          obtain ⟨rank,found⟩ := (ih next).mpr valid
          rw [tailRank] at found
          contradiction
        simp [tailRank,invalid]
      | some rank =>
        have valid := (ih next).mp ⟨rank,tailRank⟩
        simp [tailRank,valid]

/-- A returned number decodes to the original word. -/
theorem gapUnrank_rank (memory : GapMemory) (word : List Bool) (rank : Nat)
    (found : gapRank memory word = some rank) :
    gapUnrank memory word.length rank = some word := by
  induction word generalizing memory rank with
  | nil =>
    have zero : rank = 0 := (Option.some.inj found).symm
    subst rank
    rfl
  | cons letter tail ih =>
    rw [gapRank_cons] at found
    cases follow : gapAdvance memory letter with
    | none => simp [follow] at found
    | some next =>
      cases tailRank : gapRank next tail with
      | none => simp [follow,tailRank] at found
      | some subrank =>
        have decoded := ih next subrank tailRank
        let below := ((gapAdvance memory false).map ((countStack tail.length).1.get)).getD 0
        have number : rank = if letter then below+subrank else subrank := by
          simpa only [follow,Option.bind,tailRank,Option.map_some',Option.some.injEq,below,eq_comm] using found
        subst rank
        change unrankWith (countStack (tail.length+1)).2 memory
          (if letter then below+subrank else subrank) = _
        rw [countStack,unrankWith]
        change (if _ < below then _ else _) = _
        cases letter
        · have fit : subrank < gapCount next tail.length :=
            (gapUnrank_exists_iff next tail.length subrank).mp ⟨tail,decoded⟩
          have lower : below = gapCount next tail.length := by
            simp only [below,follow,Option.map_some',Option.getD_some,countStack_exact]
          simp only [Bool.false_eq_true,if_false,if_pos (show subrank < below by rwa [lower]),
            follow,Option.bind,show unrankWith (countStack tail.length).2 next subrank = some tail from decoded,
            Option.map_some']
        · have cancelled : below+subrank -
              ((gapAdvance memory false).map (countStack tail.length).1.get).getD 0 = subrank :=
            Nat.add_sub_cancel_left below subrank
          simp only [if_true,if_neg (show ¬ below+subrank < below by omega),follow,Option.bind,
            cancelled,show unrankWith (countStack tail.length).2 next subrank = some tail from decoded,
            Option.map_some']

theorem gapRank_unrank (memory : GapMemory) (width rank : Nat) (word : List Bool)
    (selected : gapUnrank memory width rank = some word) :
    gapRank memory word = some rank := by
  obtain ⟨size,legal⟩ := gapUnrank_valid memory width rank word selected
  obtain ⟨other,encoded⟩ := (gapRank_exists_iff memory word).mpr legal
  have roundTrip := gapUnrank_rank memory word other encoded
  rw [size] at roundTrip
  obtain ⟨left,leftValue⟩ := List.getElem?_eq_some_iff.mp
    ((gapUnrank_exact memory width rank).symm.trans selected)
  obtain ⟨right,rightValue⟩ := List.getElem?_eq_some_iff.mp
    ((gapUnrank_exact memory width other).symm.trans roundTrip)
  have unique := List.pairwise_iff_getElem.mp (gapWords_nodup memory width)
  have same : rank = other := by
    by_cases different : rank = other
    · exact different
    exfalso
    rcases (show rank < other ∨ other < rank by omega) with lower | higher
    · exact unique rank other left right lower (leftValue.trans rightValue.symm)
    · exact unique other rank right left higher (rightValue.trans leftValue.symm)
  simpa only [same] using encoded

theorem gapRank_decodeGapRank (memory : GapMemory) (width : Nat)
    (rank : Fin (gapCount memory width)) :
    gapRank memory (decodeGapRank memory width rank) = some rank.val := by
  apply gapRank_unrank memory width rank.val
  exact (Option.some_get _).symm

theorem decodeGapRank_injective (memory : GapMemory) (width : Nat)
    (a b : Fin (gapCount memory width))
    (same : decodeGapRank memory width a = decodeGapRank memory width b) : a = b := by
  apply Fin.ext
  exact Option.some.inj ((gapRank_decodeGapRank memory width a).symm.trans
    ((congrArg (gapRank memory) same).trans (gapRank_decodeGapRank memory width b)))

theorem decodeGapRank_complete (memory : GapMemory) (width : Nat) (word : List Bool)
    (length : word.length = width) (valid : gapWordCheck memory word = true) :
    ∃ rank : Fin (gapCount memory width), decodeGapRank memory width rank = word := by
  obtain ⟨rank,found⟩ := (gapRank_exists_iff memory word).mpr valid
  have decoded : gapUnrank memory width rank = some word := by
    rw [← length]
    exact gapUnrank_rank memory word rank found
  have fits := (gapUnrank_exists_iff memory width rank).mp ⟨word,decoded⟩
  exact ⟨⟨rank,fits⟩,Option.some.inj ((Option.some_get _).trans decoded)⟩

end CVLab
