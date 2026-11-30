import CVLab.IsolatedMiddleOutputs

namespace CVLab

inductive GapMemory
  | clear
  | live
  | oneDead
  | twoDead
  deriving DecidableEq

def gapAdvance : GapMemory → Bool → Option GapMemory
  | .clear, false => some .clear
  | .clear, true => some .live
  | .live, false => some .oneDead
  | .live, true => some .live
  | .oneDead, false => some .twoDead
  | .oneDead, true => none
  | .twoDead, false => some .clear
  | .twoDead, true => none

def gapWordCheck (memory : GapMemory) : List Bool → Bool
  | [] => true
  | bit :: rest =>
    match gapAdvance memory bit with
    | none => false
    | some next => gapWordCheck next rest

private def recentGap (a b c : Bool) : GapMemory :=
  if c then .live else if b then .oneDead else if a then .twoDead else .clear

private def recentAllowed (a b c next : Bool) : Bool :=
  !(next && !c && (b || a))

private theorem recentAllowed_spec (a b c next : Bool) :
    recentAllowed a b c next = true ↔ (next = true → c = false → b = false ∧ a = false) :=
  (by decide : ∀ a b c next : Bool, recentAllowed a b c next = true ↔
    (next = true → c = false → b = false ∧ a = false)) a b c next

private theorem gapAdvance_recent (a b c next : Bool) :
    gapAdvance (recentGap a b c) next =
      if recentAllowed a b c next then some (recentGap b c next) else none :=
  (by decide : ∀ a b c next : Bool, gapAdvance (recentGap a b c) next =
    if recentAllowed a b c next then some (recentGap b c next) else none) a b c next

private def checkedPositions (a b c : Bool) (word : List Bool) : Prop :=
  ∀ i < word.length, let data := a :: b :: c :: word
    recentAllowed (data[i]?.getD false) (data[i+1]?.getD false)
      (data[i+2]?.getD false) (data[i+3]?.getD false) = true

private theorem checkedPositions_cons (a b c bit : Bool) (rest : List Bool) :
    checkedPositions a b c (bit :: rest) ↔
      recentAllowed a b c bit = true ∧ checkedPositions b c bit rest := by
  constructor
  · intro checked
    refine ⟨checked 0 (by simp), ?_⟩
    intro index within
    exact checked (index+1) (by simpa using Nat.succ_lt_succ within)
  · rintro ⟨first,tail⟩ index within
    cases index with
    | zero => exact first
    | succ index => exact tail index (Nat.lt_of_succ_lt_succ within)

private theorem gapWordCheck_positions (word : List Bool) (a b c : Bool) :
    gapWordCheck (recentGap a b c) word = true ↔ checkedPositions a b c word := by
  induction word generalizing a b c with
  | nil => simp [gapWordCheck, checkedPositions]
  | cons bit rest ih =>
    rw [gapWordCheck, gapAdvance_recent, checkedPositions_cons]
    cases permitted : recentAllowed a b c bit
    · simp [permitted]
    · simpa [permitted] using ih b c bit

theorem finiteRowWord_shifted_origin (word : List Bool) (origin x : Int) :
    finiteRowWord word origin false x = finiteRowWord word 0 false (x-origin) := by
  have bounds : origin ≤ x ↔ 0 ≤ x-origin := by omega
  simp only [finiteRowWord, Int.sub_zero, bounds]

theorem gapWordCheck_iff (word : List Bool) (origin : Int) :
    gapWordCheck .clear word = true ↔ ShortGapFree (finiteRowWord word origin false) := by
  have primary := gapWordCheck_positions word false false false
  change (gapWordCheck .clear word = true ↔ checkedPositions false false false word) at primary
  rw [primary]
  let data := false :: false :: false :: word
  have padded : finiteRowWord data (origin-3) false = finiteRowWord word origin false := by
    simpa [data] using finiteRowWord_padding word origin false 3 0
  have clock (index : Nat) (x : Int) (aligned : x = origin-3+(index : Int)) :
      finiteRowWord word origin false x = data[index]?.getD false := by
    rw [← padded, finiteRowWord, if_pos (by omega : origin-3 ≤ x)]
    have position : (x-(origin-3)).toNat = index := by omega
    rw [position]
  constructor
  · intro positions x next dead
    have bounds : origin ≤ x+1 ∧ x+1 < origin+(word.length : Int) := by
      have shifted := finiteRowWord_shifted_origin word origin (x+1)
      by_cases inside : origin ≤ x+1 ∧ x+1 < origin+(word.length : Int)
      · exact inside
      · rw [shifted, finiteRowWord_supported word _ (by omega)] at next
        contradiction
    let i := (x+1-origin).toNat
    have fits : i < word.length := by dsimp [i]; omega
    have witness := positions i fits
    have position : (i : Int) = x+1-origin := by dsimp [i]; omega
    change recentAllowed (data[i]?.getD false) (data[i+1]?.getD false)
      (data[i+2]?.getD false) (data[i+3]?.getD false) = true at witness
    rw [← clock i (x-2) (by omega), ← clock (i+1) (x-1) (by omega),
      ← clock (i+2) x (by omega), ← clock (i+3) (x+1) (by omega)] at witness
    exact (recentAllowed_spec _ _ _ _).mp witness next dead
  · intro safe index within
    let x : Int := origin+(index : Int)-1
    change recentAllowed (data[index]?.getD false) (data[index+1]?.getD false)
      (data[index+2]?.getD false) (data[index+3]?.getD false) = true
    rw [← clock index (x-2) (by dsimp [x]; omega), ← clock (index+1) (x-1) (by dsimp [x]; omega),
      ← clock (index+2) x (by dsimp [x]; omega), ← clock (index+3) (x+1) (by dsimp [x]; omega),
      recentAllowed_spec]
    exact safe x

/-- Enumerate only the legal words, by following the two possible first letters. -/
def gapWords (memory : GapMemory) : Nat → List (List Bool)
  | 0 => [[]]
  | length+1 =>
    ((gapAdvance memory false).toList.flatMap fun next => (gapWords next length).map (false :: ·)) ++
    ((gapAdvance memory true).toList.flatMap fun next => (gapWords next length).map (true :: ·))

theorem gapWords_mem (memory : GapMemory) (length : Nat) (word : List Bool) :
    word ∈ gapWords memory length ↔ word.length = length ∧ gapWordCheck memory word = true := by
  induction length generalizing memory word with
  | zero => cases word <;> simp [gapWords, gapWordCheck]
  | succ length ih =>
    cases word with
    | nil =>
      cases low : gapAdvance memory false <;> cases high : gapAdvance memory true <;>
        simp [gapWords, low, high]
    | cons first rest =>
      cases low : gapAdvance memory false <;> cases high : gapAdvance memory true <;>
        cases first <;> simp [gapWords, List.mem_map, low, high, gapWordCheck, ih]

private theorem prepend_nodup (letter : Bool) (words : List (List Bool)) (nodup : words.Nodup) :
    (words.map (letter :: ·)).Nodup :=
  List.pairwise_map.mpr (nodup.imp fun different same => different (List.cons.inj same).2)

theorem gapWords_nodup (memory : GapMemory) (length : Nat) : (gapWords memory length).Nodup := by
  induction length generalizing memory with
  | zero => simp [gapWords]
  | succ length ih =>
    simp only [gapWords]
    cases low : gapAdvance memory false <;> cases high : gapAdvance memory true <;>
      simp only [Option.toList, List.flatMap_nil, List.flatMap_cons, List.append_nil, List.nil_append]
    · simp
    · exact prepend_nodup _ _ (ih _)
    · exact prepend_nodup _ _ (ih _)
    · refine List.pairwise_append.mpr ⟨prepend_nodup _ _ (ih _),prepend_nodup _ _ (ih _),?_⟩
      intro a aIncluded b bIncluded same
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp aIncluded
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp bIncluded
      cases same

def gapCount (memory : GapMemory) : Nat → Nat
  | 0 => 1
  | length+1 => match memory with
    | .clear => gapCount .clear length + gapCount .live length
    | .live => gapCount .oneDead length + gapCount .live length
    | .oneDead => gapCount .twoDead length
    | .twoDead => gapCount .clear length

theorem gapWords_length (memory : GapMemory) (length : Nat) :
    (gapWords memory length).length = gapCount memory length := by
  induction length generalizing memory with
  | zero => rfl
  | succ length ih => cases memory <;> simp [gapWords, gapAdvance, gapCount, ih]

theorem gapCount_clear_recurrence (length : Nat) :
    gapCount .clear (length+4) + gapCount .clear (length+2) =
      2 * gapCount .clear (length+3) + gapCount .clear length := by
  simp only [gapCount, Nat.add_assoc]
  omega

end CVLab
