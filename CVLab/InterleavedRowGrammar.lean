import CVLab.IsolatedMiddleRows

namespace CVLab

/-- Input slots occupy even-indexed rows. Odd rows are initially dead shared slots. -/
def interleavedRows (slots : Int → Int → Bool) : Config := fun p =>
  if p.2 % 2 = 0 then slots (p.2 / 2) p.1 else false

def interleavedOutput (gaps : Int → Int → Bool) : Config := fun p =>
  if p.2 % 2 = 0 then false else gaps (p.2 / 2) p.1

/-- One even row and the following shared row have the same updates as a nearby
    pair of input slots. The result holds even when both neighboring pairs exist. -/
theorem interleavedRow_local_step (rule : Rule) (slots : Int → Int → Bool)
    (i x offset : Int) (center : 0 ≤ offset ∧ offset ≤ 1) :
    step rule (interleavedRows slots) (x,2*i+offset) =
      step rule (separatedRows (slots i) (slots (i+1))) (x,offset) := by
  calc
    step rule (interleavedRows slots) (x,2*i+offset) =
        step rule (shift (0,2*i) (separatedRows (slots i) (slots (i+1)))) (x,2*i+offset) := by
      apply step_local
      intro p near
      rcases p with ⟨column,row⟩
      have localRows : row = 2*i-1 ∨ row = 2*i ∨ row = 2*i+1 ∨ row = 2*i+2 := by
        change within 1 (x,2*i+offset) (column,row) at near
        omega
      rcases localRows with rfl | rfl | rfl | rfl
      · have odd : (2*i-1)%2 ≠ 0 := by omega
        have relative : 2*i-1-2*i = -1 := by omega
        simp [interleavedRows, shift, sub, separatedRows, odd, relative]
      · have even : (2*i)%2 = 0 := by omega
        have index : (2*i)/2 = i := by omega
        simp [interleavedRows, shift, sub, separatedRows, even, index]
      · have odd : (2*i+1)%2 ≠ 0 := by omega
        have relative : 2*i+1-2*i = 1 := by omega
        simp [interleavedRows, shift, sub, separatedRows, odd, relative]
      · have even : (2*i+2)%2 = 0 := by omega
        have index : (2*i+2)/2 = i+1 := by omega
        have relative : 2*i+2-2*i = 2 := by omega
        simp [interleavedRows, shift, sub, separatedRows, even, index, relative]
    _ = _ := by rw [step_shift]; simp [shift, sub, show 2*i+offset-2*i=offset by omega]

/-- Complete local certificate for independently chosen typed slot rows and all of their
    simultaneous shared outputs. -/
theorem interleavedRows_step_iff (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (slots gaps : Int → Int → Bool) :
    step rule (interleavedRows slots) = interleavedOutput gaps ↔
      (∀ i x, rowLiveTriple (slots i (x-1)) (slots i x) (slots i (x+1)) = false) ∧
      (∀ i x, step rule (separatedRows (slots i) (slots (i+1))) (x,1) = gaps i x) := by
  constructor
  · intro same
    constructor
    · intro i x
      have atRow := congrFun same (x,2*i)
      have nearby := interleavedRow_local_step rule slots i x 0 (by decide)
      simp only [Int.add_zero] at nearby
      rw [nearby, separatedRows_lower_step, (rowTriple_dynamics rule supported ..).1,
        interleavedOutput, if_pos (by omega : (2*i)%2 = 0)] at atRow
      exact atRow
    · intro i x
      have atRow := congrFun same (x,2*i+1)
      rw [interleavedRow_local_step rule slots i x 1 (by decide), interleavedOutput,
        if_neg (by omega : (2*i+1)%2 ≠ 0), show (2*i+1)/2 = i by omega] at atRow
      exact atRow
  · rintro ⟨quiet,agree⟩
    funext p
    rcases p with ⟨x,y⟩
    by_cases even : y%2=0
    · have location : y = 2*(y/2)+0 := by omega
      have nearby := interleavedRow_local_step rule slots (y/2) x 0 (by decide)
      rw [← location, separatedRows_lower_step, (rowTriple_dynamics rule supported ..).1, quiet] at nearby
      simpa only [interleavedOutput, if_pos even] using nearby
    · have location : y = 2*(y/2)+1 := by omega
      have nearby := interleavedRow_local_step rule slots (y/2) x 1 (by decide)
      rw [← location, agree] at nearby
      simpa only [interleavedOutput, if_neg even] using nearby

def alternatingParentSlots (gaps : Nat) (first second : Int → Bool) (i : Int) : Int → Bool :=
  if 0 ≤ i ∧ i ≤ (gaps : Int) then
    if i % 2 = 0 then first else second
  else fun _ => false

def finiteDiagonalGaps (gaps : Nat) (word : List Bool) (i : Int) : Int → Bool :=
  if 0 ≤ i ∧ i < (gaps : Int) then finiteRowWord word 0 false else fun _ => false

def synthDiagonalGaps (gaps : Nat) (word : List Bool) : Option Config :=
  (synthIsolatedMiddleRows word).map fun (first,second) =>
    interleavedRows (alternatingParentSlots gaps first second)

/-- A common pattern can be realized simultaneously in arbitrarily many adjacent shared rows.
    The finite witness uses alternating parent slots, including the two ends. -/
theorem synthDiagonalGaps_correct (gaps : Nat) (word : List Bool) :
    ∃ initial : Config, synthDiagonalGaps gaps word = some initial ∧
      (∀ p, p.1 < -1 ∨ (word.length : Int) < p.1 ∨ p.2 < 0 ∨ 2*(gaps : Int) < p.2 → initial p = false) ∧
      ∀ (rule : Rule), (rule = life ∨ rule = highLife) →
        step rule initial = interleavedOutput (finiteDiagonalGaps gaps word) := by
  obtain ⟨first,second,compiled,finite,born⟩ := synthIsolatedMiddleRows_correct word
  let slots := alternatingParentSlots gaps first second
  refine ⟨interleavedRows slots,?_,?_,?_⟩
  · simp [synthDiagonalGaps, compiled, slots]
  · intro p outside
    by_cases even : p.2%2=0
    · rw [interleavedRows, if_pos even]
      rcases outside with west | east | below | above
      · have blank := finite p.1 (Or.inl west)
        simp only [slots, alternatingParentSlots]
        split
        · split
          · exact blank.1
          · exact blank.2
        · rfl
      · have blank := finite p.1 (Or.inr east)
        simp only [slots, alternatingParentSlots]
        split
        · split
          · exact blank.1
          · exact blank.2
        · rfl
      · have invalid : ¬ (0≤p.2/2 ∧ p.2/2 ≤ (gaps : Int)) := by omega
        simp [slots, alternatingParentSlots, invalid]
      · have invalid : ¬ (0≤p.2/2 ∧ p.2/2 ≤ (gaps : Int)) := by omega
        simp [slots, alternatingParentSlots, invalid]
    · simp [interleavedRows, even]
  · intro rule supported
    have reached := born rule supported
    have firstQuiet (x : Int) : rowLiveTriple (first (x-1)) (first x) (first (x+1)) = false := by
      have lower : step rule (separatedRows first second) (x,0) = false := congrFun reached (x,0)
      rwa [separatedRows_lower_step, (rowTriple_dynamics rule supported ..).1] at lower
    have secondQuiet (x : Int) : rowLiveTriple (second (x-1)) (second x) (second (x+1)) = false := by
      have upper : step rule (separatedRows first second) (x,2) = false := congrFun reached (x,2)
      rwa [separatedRows_upper_step, (rowTriple_dynamics rule supported ..).1] at upper
    have eachQuiet (i x : Int) : rowLiveTriple (slots i (x-1)) (slots i x) (slots i (x+1)) = false := by
      simp only [slots, alternatingParentSlots]
      split
      · split
        · exact firstQuiet x
        · exact secondQuiet x
      · rfl
    have middleBorn (x : Int) : step rule (separatedRows first second) (x,1) = finiteRowWord word 0 false x :=
      congrFun reached (x,1)
    have swapped (x : Int) : step rule (separatedRows second first) (x,1) = finiteRowWord word 0 false x := by
      rw [← middleBorn x, separatedRows_middle_step, separatedRows_middle_step]
      simp only [Nat.add_comm (bit (first _)) (bit (second _))]
    apply (interleavedRows_step_iff rule supported _ _).mpr
    refine ⟨eachQuiet,fun i x => ?_⟩
    by_cases internal : 0≤i ∧ i<(gaps : Int)
    · have left : 0≤i ∧ i≤(gaps : Int) := by omega
      have right : 0≤i+1 ∧ i+1≤(gaps : Int) := by omega
      simp only [slots, alternatingParentSlots, if_pos left, if_pos right, finiteDiagonalGaps, if_pos internal]
      by_cases even : i%2=0
      · rw [if_pos even, if_neg (by omega : (i+1)%2 ≠ 0)]
        exact middleBorn x
      · rw [if_neg even, if_pos (by omega : (i+1)%2 = 0)]
        exact swapped x
    · rw [finiteDiagonalGaps, if_neg internal]
      by_cases low : i < 0
      · have leftBlank : slots i = fun _ => false := by
          simp [slots, alternatingParentSlots, show ¬(0≤i ∧ i≤(gaps : Int)) by omega]
        rw [leftBlank, separatedRows_middle_step]
        simpa [bit] using ((rowTriple_dynamics rule supported ..).2.trans (eachQuiet (i+1) x))
      · have rightBlank : slots (i+1) = fun _ => false := by
          simp [slots, alternatingParentSlots, show ¬(0≤i+1 ∧ i+1≤(gaps : Int)) by omega]
        rw [rightBlank, separatedRows_middle_step]
        simpa [bit] using ((rowTriple_dynamics rule supported ..).2.trans (eachQuiet i x))

end CVLab
