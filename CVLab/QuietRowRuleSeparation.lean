import CVLab.IsolatedMiddleCounting
import CVLab.QuietRowEvolution

namespace CVLab

private def centeredClip (row : Int → Bool) (center : Int) (radius : Nat) (column : Int) : Bool :=
  if -(radius : Int) ≤ column ∧ column ≤ radius then row (center+column) else false

private theorem centeredClip_gapFree (row : Int → Bool) (safe : ShortGapFree row) (center : Int) (radius : Nat) :
    ShortGapFree (centeredClip row center radius) := by
  intro x following dead
  have nextInside : -(radius : Int) ≤ x+1 ∧ x+1 ≤ radius := by
    by_cases inside : -(radius : Int) ≤ x+1 ∧ x+1 ≤ radius
    · exact inside
    · simp [centeredClip, inside] at following
  have leftDead (distance : Int) (near : 1 ≤ distance ∧ distance ≤ 2) :
      centeredClip row center radius (x-distance) = false := by
    apply Bool.eq_false_iff.mpr
    intro previous
    have before : -(radius : Int) ≤ x-distance ∧ x-distance ≤ radius := by
      by_cases inside : -(radius : Int) ≤ x-distance ∧ x-distance ≤ radius
      · exact inside
      · simp [centeredClip, inside] at previous
    have between : -(radius : Int) ≤ x ∧ x ≤ radius := by omega
    have raw := safe (center+x)
      (by simpa only [centeredClip, if_pos nextInside, Int.add_assoc] using following)
      (by simpa only [centeredClip, if_pos between] using dead)
    have options : distance = 1 ∨ distance = 2 := by omega
    rcases options with rfl | rfl
    · have left : center+(x-1) = center+x-1 := by omega
      simp only [centeredClip, if_pos before,left,raw.1] at previous
      contradiction
    · have left : center+(x-2) = center+x-2 := by omega
      simp only [centeredClip, if_pos before,left,raw.2] at previous
      contradiction
  exact ⟨leftDead 1 (by decide),leftDead 2 (by decide)⟩

private def sevenColumnWord (row : Int → Bool) (x : Int) : List Bool :=
  [row (x-3),row (x-2),row (x-1),row x,row (x+1),row (x+2),row (x+3)]

private theorem sevenColumnWord_clip (row : Int → Bool) (x : Int) :
    finiteRowWord (sevenColumnWord row x) (-3) false = centeredClip row x 3 := by
  funext i
  by_cases inside : (-3 : Int) ≤ i ∧ i ≤ 3
  · have options : i = -3 ∨ i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [centeredClip, if_pos inside, sevenColumnWord, finiteRowWord, Int.sub_eq_add_neg, Int.add_zero] <;> rfl)
  · rw [centeredClip]
    change finiteRowWord (sevenColumnWord row x) (-3) false i =
      (if (-3 : Int) ≤ i ∧ i ≤ 3 then row (x+i) else false)
    rw [if_neg inside]
    by_cases low : (-3 : Int) ≤ i
    · have beyond : (sevenColumnWord row x).length ≤ (i-(-3)).toNat := by
        have length : (sevenColumnWord row x).length = 7 := rfl
        omega
      rw [finiteRowWord, if_pos low, List.getElem?_eq_none beyond]
      rfl
    · rw [finiteRowWord, if_neg low]

/-- Product of consecutive row entries. -/
def rowRunProduct (row : Int → Bool) (start : Int) (length : Nat) : Bool :=
  (List.range length).all fun i => row (start+(i : Int))

def fifthRowTerms : List (Int × Nat) :=
  [(-1,2),(0,2),(-3,3),(-2,3),(0,3),(1,3),(-3,4),(-2,4),(-1,4),(0,4)]

def fifthRowReadout (row : Int → Bool) (x : Int) : Bool :=
  (fifthRowTerms.map fun term => rowRunProduct row (x+term.1) term.2).foldr Bool.xor false

private theorem fifthRowReadout_local (row clipped : Int → Bool) (x : Int)
    (sameOn : ∀ y, (-3 : Int) ≤ y ∧ y ≤ 3 → clipped y = row (x+y)) :
    fifthRowReadout clipped 0 = fifthRowReadout row x := by
  unfold fifthRowReadout
  congr 1
  apply List.map_congr_left
  intro term member
  unfold rowRunProduct
  simp only [Int.zero_add]
  have termBounds : -3 ≤ term.1 ∧ term.1+(term.2 : Int) ≤ 4 := by
    have bounded : fifthRowTerms.all (fun pair => decide (-3 ≤ pair.1 ∧ pair.1+(pair.2 : Int) ≤ 4)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp bounded term member)
  have each (i : Nat) (index : i ∈ List.range term.2) :
      clipped (term.1+(i : Int)) = row (x+term.1+(i : Int)) := by
    have input := List.mem_range.mp index
    rw [sameOn _ (by omega), Int.add_assoc]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact ⟨fun left i index => (each i index).symm.trans (left i index),
    fun right i index => (each i index).trans (right i index)⟩

private def fifthWindowResult (rule : Rule) (word : List Bool) : Prop :=
  let row := finiteRowWord word (-3) false
  let board := threeIdenticalRows row
  evolve rule 3 board (0,0) = fifthRowReadout row 0 ∧
    evolve rule 3 board (0,2) = fifthRowReadout row 0

set_option maxRecDepth 30000 in
set_option maxHeartbeats 60000000 in
private theorem sevenColumns_fifth_formula (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    ∀ a b c d e f g : Bool, gapWordCheck .clear [a,b,c,d,e,f,g] = true →
      fifthWindowResult rule [a,b,c,d,e,f,g] := by
  rcases supported with rfl | rfl
  · unfold fifthWindowResult
    decide +kernel
  · unfold fifthWindowResult
    decide +kernel

/-- An exact GF(2) local polynomial for generation five of the quiet family.
    The two public rows use the same readout for both rules. -/
theorem quietFifth_visible_formula (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int → Bool) (safe : ShortGapFree row) (x : Int) :
    evolve rule 3 (threeIdenticalRows row) (x,0) = fifthRowReadout row x ∧
      evolve rule 3 (threeIdenticalRows row) (x,2) = fifthRowReadout row x := by
  let word := sevenColumnWord row x
  let clipped := finiteRowWord word (-3) false
  have clippedEq : clipped = centeredClip row x 3 := sevenColumnWord_clip row x
  have legal : gapWordCheck .clear word = true := by
    apply (gapWordCheck_iff _ _).mpr
    change ShortGapFree clipped
    rw [clippedEq]
    exact centeredClip_gapFree row safe x 3
  have sameOn (y : Int) (inside : (-3 : Int) ≤ y ∧ y ≤ 3) : clipped y = row (x+y) := by
    rw [clippedEq, centeredClip]
    change (if (-3 : Int) ≤ y ∧ y ≤ 3 then row (x+y) else false) = _
    rw [if_pos inside]
  have replay := sevenColumns_fifth_formula rule supported _ _ _ _ _ _ _ legal
  change evolve rule 3 (threeIdenticalRows clipped) (0,0) = fifthRowReadout clipped 0 ∧
    evolve rule 3 (threeIdenticalRows clipped) (0,2) = fifthRowReadout clipped 0 at replay
  rw [fifthRowReadout_local row clipped x sameOn] at replay
  have agreement (y : Int) :
      agreeWithin 3 (x,y) (threeIdenticalRows row) (shift (x,0) (threeIdenticalRows clipped)) := by
    intro p near
    have inside : -(3 : Int) ≤ p.1-x ∧ p.1-x ≤ 3 := by omega
    have copy := sameOn (p.1-x) inside
    rw [show x+(p.1-x) = p.1 by omega] at copy
    simp only [threeIdenticalRows, shift, sub, Int.sub_zero, middleRows, copy]
  constructor
  · rw [evolve_local rule 3 (agreement 0), evolve_shift]
    simpa [shift,sub] using replay.1
  · rw [evolve_local rule 3 (agreement 2), evolve_shift]
    simpa [shift,sub] using replay.2

theorem quietFifth_visible_agrees (row : Int → Bool) (safe : ShortGapFree row) (x : Int) :
    evolve life 3 (threeIdenticalRows row) (x,0) = evolve highLife 3 (threeIdenticalRows row) (x,0) ∧
      evolve life 3 (threeIdenticalRows row) (x,2) = evolve highLife 3 (threeIdenticalRows row) (x,2) := by
  have left := quietFifth_visible_formula life (Or.inl rfl) row safe x
  have right := quietFifth_visible_formula highLife (Or.inr rfl) row safe x
  exact ⟨left.1.trans right.1.symm,left.2.trans right.2.symm⟩

/-- Starting at the same gap-free triple-row state, both rules agree on all visible
    sites until relative time three, inclusive. -/
theorem quietVisibleRules_agree_through_three (row : Int → Bool) (safe : ShortGapFree row)
    (time : Nat) (within : time ≤ 3) (x : Int) :
    evolve life time (threeIdenticalRows row) (x,0) = evolve highLife time (threeIdenticalRows row) (x,0) ∧
      evolve life time (threeIdenticalRows row) (x,2) = evolve highLife time (threeIdenticalRows row) (x,2) := by
  have options : time = 0 ∨ time = 1 ∨ time = 2 ∨ time = 3 := by omega
  rcases options with rfl | rfl | rfl | rfl
  · exact ⟨rfl,rfl⟩
  · have left := threeRows_visible_one life (Or.inl rfl) row x
    have right := threeRows_visible_one highLife (Or.inr rfl) row x
    exact ⟨left.1.trans right.1.symm,left.2.trans right.2.symm⟩
  · have left := threeRows_visible_two life (Or.inl rfl) row safe x
    have right := threeRows_visible_two highLife (Or.inr rfl) row safe x
    exact ⟨left.1.trans right.1.symm,left.2.trans right.2.symm⟩
  · exact quietFifth_visible_agrees row safe x

def sevenLiveWord : List Bool := List.replicate 7 true

set_option maxRecDepth 30000 in
set_option maxHeartbeats 35000000 in
private theorem quietSeven_read :
    evolve life 4 (threeIdenticalRows (finiteRowWord sevenLiveWord 1 false)) (4,0) = false ∧
      evolve highLife 4 (threeIdenticalRows (finiteRowWord sevenLiveWord 1 false)) (4,0) = true := by
  decide +kernel

/-- The same finite source reaches the same entire quiet-family state under both rules,
    then gives distinct visible outputs. -/
theorem quietSeven_rule_separation :
    ∃ lower upper : Int → Bool,
      (∀ rule : Rule, (rule = life ∨ rule = highLife) →
        evolve rule 2 (separatedRows lower upper) =
          threeIdenticalRows (finiteRowWord sevenLiveWord 1 false)) ∧
      evolve life 6 (separatedRows lower upper) (4,0) = false ∧
      evolve highLife 6 (separatedRows lower upper) (4,0) = true := by
  obtain ⟨lower,upper,_,_,obtained⟩ := synthIsolatedMiddleOutput_correct sevenLiveWord (by decide)
  have afterTwo (rule : Rule) (supported : rule = life ∨ rule = highLife) :
      evolve rule 2 (separatedRows lower upper) = threeIdenticalRows (finiteRowWord sevenLiveWord 1 false) := by
    obtain ⟨first,visible⟩ := obtained rule supported
    have quiet (x : Int) : step rule (separatedRows lower upper) (x,0) = false ∧
        step rule (separatedRows lower upper) (x,2) = false :=
      ⟨congrFun first (x,0),congrFun first (x,2)⟩
    let raw := fun x => step rule (separatedRows lower upper) (x,1)
    have next : evolve rule 2 (separatedRows lower upper) = threeIdenticalRows (erodeRow raw) := by
      change step rule (step rule (separatedRows lower upper)) = _
      rw [quietVisibleRows_isolate rule supported lower upper quiet, isolatedMiddle_full_step rule supported]
      rfl
    have sameWord : erodeRow raw = finiteRowWord sevenLiveWord 1 false := by
      funext x
      have read := (visible x).1
      rw [next] at read
      exact read
    rw [next, sameWord]
  refine ⟨lower,upper,afterTwo,?_,?_⟩
  · change evolve life (2+4) (separatedRows lower upper) (4,0) = _
    rw [evolve_add, afterTwo life (Or.inl rfl)]
    exact quietSeven_read.1
  · change evolve highLife (2+4) (separatedRows lower upper) (4,0) = _
    rw [evolve_add, afterTwo highLife (Or.inr rfl)]
    exact quietSeven_read.2

end CVLab
