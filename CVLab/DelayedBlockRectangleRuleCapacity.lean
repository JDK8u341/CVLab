import CVLab.DelayedBlockRectangleRuleScene
import CVLab.MiddleRowInterface

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover

namespace RuleCapacity

/-- Realize a payload by listing at most one singleton run for each name. -/
def wordSlice {n : Nat} (word : Fin (2^n)) : Slice n :=
  ⟨((List.finRange n).filter fun i => word.val.testBit i.val).flatMap fun i => (singleton i).runs⟩

theorem wordSlice_bit (word : Fin (2^n)) (j : Fin n) :
    member (wordSlice word) j = word.val.testBit j.val := by
  apply Bool.eq_iff_iff.mpr
  simp only [member,wordSlice,List.any_eq_true,List.mem_flatMap,List.mem_filter]
  constructor
  · rintro ⟨p,⟨i,⟨_,on⟩,inRun⟩,lit⟩
    have hit : member (singleton i) j = true := List.any_eq_true.mpr ⟨p,inRun,lit⟩
    exact (member_singleton i j).mp hit ▸ on
  · intro on
    have hit := (member_singleton j j).mpr rfl
    obtain ⟨p,inRun,lit⟩ := List.any_eq_true.mp hit
    exact ⟨p,⟨j,⟨mem_finRange j,on⟩,inRun⟩,lit⟩

/-- Pack the results of n named queries. No other payload is constructed. -/
def pack {n : Nat} (bits : Fin n → Bool) : Fin (2^n) :=
  let read i := if h : i < n then bits ⟨i,h⟩ else false
  ⟨packBits read 0 n,packBits_bound read n⟩

theorem pack_bit (bits : Fin n → Bool) (i : Fin n) :
    (pack bits).val.testBit i.val = bits i := by
  simp [pack,testBit_packBits,i.isLt]

theorem pack_wordSlice (word : Fin (2^n)) : pack (member (wordSlice word)) = word := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j < n
  · exact (pack_bit _ ⟨j,h⟩).trans (wordSlice_bit word ⟨j,h⟩)
  · have le := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt h)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack (member (wordSlice word))).isLt le),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le word.isLt le)]

/-- The decoder uses the same three local templates as the physical reader,
    consulting at most one bit of the label for an arbitrary plane site. -/
def readWord (high : Bool) (word : Fin (2^n)) (t : Nat) (p : Point) : Bool :=
  readNamed high (fun i : Fin n => word.val.testBit i.val) t p

theorem readWord_pack {high : Bool} (atlas : Atlas high) (a : Slice n) (t : Nat) :
    readWord high (pack (member a)) t = renderRule atlas a t := by
  rw [← readLane_exact]
  exact congrArg (fun bits : Fin n → Bool => readNamed high bits t) (funext (pack_bit (member a)))

/-- Lower bound assuming correctness just on the common physical marker
    addresses of the single-word realizations. The decoder is arbitrary. -/
theorem marker_lower {high : Bool} (atlas : Atlas high) (n t classes : Nat)
    (encode : Slice n → Fin classes) (answer : Fin classes → Config)
    (correct : ∀ (word : Fin (2^n)) (i : Fin n),
      answer (encode (wordSlice word)) (markerSite high t i) =
      renderRule atlas (wordSlice word) t (markerSite high t i)) :
    2^n ≤ classes := by
  apply finCode_card_le (fun word : Fin (2^n) => encode (wordSlice word))
  intro a b eq
  apply (pack_wordSlice a).symm.trans
  rw [← pack_wordSlice b]
  apply congrArg pack
  funext i
  have hit := congrArg (fun c => answer c (markerSite high t i)) eq
  dsimp only at hit
  rw [correct a i,correct b i,renderRule_marker,renderRule_marker] at hit
  exact hit

/-- Exact finite alphabet capacity for the whole plane at a fixed clock.
    Surplus labels, if any, may answer arbitrarily. Includes n = 0. -/
theorem full_code_iff {high : Bool} (atlas : Atlas high) (n t classes : Nat) :
    (∃ (encode : Slice n → Fin classes) (answer : Fin classes → Config),
      ∀ a, answer (encode a) = renderRule atlas a t) ↔ 2^n ≤ classes := by
  constructor
  · rintro ⟨encode,answer,exactly⟩
    exact marker_lower atlas n t classes encode answer fun word i =>
      congrFun (exactly (wordSlice word)) (markerSite high t i)
  · intro fits
    let encode (a : Slice n) : Fin classes := (pack (member a)).castLE fits
    let answer (c : Fin classes) : Config :=
      if h : c.val < 2^n then readWord high (n := n) ⟨c.val,h⟩ t else fun _ => false
    refine ⟨encode,answer,fun a => ?_⟩
    simpa [answer,encode,(pack (member a)).isLt] using readWord_pack atlas a t

/-- One common label for darkness, three labels for every other named word. -/
def clockClasses (n : Nat) := 1 + 3*(2^n-1)

def clockLabel {n : Nat} (word : Fin (2^n)) (t : Nat) : Fin (clockClasses n) :=
  let phase := min t 2
  if h : word.val = 0 then ⟨0,by unfold clockClasses; omega⟩
  else ⟨1+3*(word.val-1)+phase,by
    have bound := word.isLt
    have cap := Nat.min_le_right t 2
    unfold clockClasses
    omega⟩

def labelWord {n : Nat} (c : Fin (clockClasses n)) : Fin (2^n) :=
  ⟨if c.val = 0 then 0 else (c.val-1)/3+1,by
    have bound := c.isLt
    have pos := Nat.two_pow_pos n
    unfold clockClasses at bound
    split <;> omega⟩

def labelTime {n : Nat} (c : Fin (clockClasses n)) : Nat :=
  if c.val = 0 then 0 else (c.val-1)%3

theorem labelWord_clockLabel (word : Fin (2^n)) (t : Nat) :
    labelWord (clockLabel word t) = word := by
  apply Fin.ext
  have cap := Nat.min_le_right t 2
  simp only [labelWord,clockLabel]
  split <;> dsimp only <;> split <;> omega

private theorem labelTime_clockLabel (word : Fin (2^n)) (t : Nat) (nz : word.val ≠ 0) :
    labelTime (clockLabel word t) = min t 2 := by
  have cap := Nat.min_le_right t 2
  unfold labelTime clockLabel
  dsimp only
  split
  · contradiction
  · dsimp only; split <;> omega

theorem clockLabel_word_time {n : Nat} (c : Fin (clockClasses n)) :
    clockLabel (labelWord c) (labelTime c) = c := by
  apply Fin.ext
  by_cases h : c.val = 0
  · simp [labelWord,labelTime,clockLabel,h]
  · have three : (c.val-1)%3 ≤ 2 := by omega
    simp [labelWord,labelTime,clockLabel,h,Nat.min_eq_left three]
    omega

private theorem word_zero_of_dark (a : Slice n) (dark : ∀ i, member a i = false) :
    (pack (member a)).val = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases inRange : j < n
  · exact (pack_bit _ ⟨j,inRange⟩).trans ((dark _).trans (Nat.zero_testBit j).symm)
  · have le := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt inRange)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack (member a)).isLt le),Nat.zero_testBit]

private theorem clockLabel_congr {high : Bool} (atlas : Atlas high) (a b : Slice n) (s t : Nat)
    (same : renderRule atlas a s = renderRule atlas b t) :
    clockLabel (pack (member a)) s = clockLabel (pack (member b)) t := by
  obtain ⟨norm,phase⟩ := (renderRule_crossTime_eq_iff atlas a b s t).mp same
  have words := congrArg pack (funext ((normalize_eq_iff a b).mp norm))
  rw [← words]
  rcases phase with times | dark
  · simp only [clockLabel,times]
  · simp [clockLabel,word_zero_of_dark a dark]

/-- Unpack a single label into its word and phase before a plane query. -/
def readClock (high : Bool) (c : Fin (clockClasses n)) : Config :=
  readWord high (labelWord c) (labelTime c)

theorem readClock_exact {high : Bool} (atlas : Atlas high) (a : Slice n) (t : Nat) :
    readClock high (clockLabel (pack (member a)) t) = renderRule atlas a t := by
  rw [readClock,labelWord_clockLabel,readWord_pack,renderRule_crossTime_eq_iff]
  refine ⟨rfl,?_⟩
  by_cases off : (pack (member a)).val = 0
  · right
    intro i
    rw [← pack_bit (member a) i,off,Nat.zero_testBit]
  · left
    simp [labelTime_clockLabel _ t off]

/-- A decoder receiving only the label and the physical position must also
    encode the current phase, except on the unique dark plane. -/
theorem clock_code_iff {high : Bool} (atlas : Atlas high) (n classes : Nat) :
    (∃ (encode : Slice n → Nat → Fin classes) (answer : Fin classes → Config),
      ∀ a t, answer (encode a t) = renderRule atlas a t) ↔ clockClasses n ≤ classes := by
  constructor
  · rintro ⟨encode,answer,exactly⟩
    apply finCode_card_le (fun c : Fin (clockClasses n) => encode (wordSlice (labelWord c)) (labelTime c))
    intro a b eq
    have same := congrArg answer eq
    rw [exactly,exactly] at same
    have labels := clockLabel_congr atlas _ _ _ _ same
    simpa only [pack_wordSlice,clockLabel_word_time] using labels
  · intro fits
    let encode (a : Slice n) (t : Nat) : Fin classes := (clockLabel (pack (member a)) t).castLE fits
    let answer (c : Fin classes) : Config :=
      if h : c.val < clockClasses n then readClock high (n := n) ⟨c.val,h⟩ else fun _ => false
    refine ⟨encode,answer,fun a t => ?_⟩
    simpa [answer,encode,(clockLabel (pack (member a)) t).isLt] using readClock_exact atlas a t

end RuleCapacity

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover
