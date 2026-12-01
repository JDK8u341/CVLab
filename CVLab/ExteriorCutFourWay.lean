import CVLab.ExteriorCutPinned

namespace CVLab.CausalColumnSeam.ExteriorCut

def fourTime (stage : Fin 4) : Fin 5 := ⟨stage.val+1,by have fit := stage.isLt; omega⟩

def fourQuery (stage : Fin 4) : QuietProbe.Observation 4 :=
  if stage = 3 then ⟨1,0,false,by decide,by decide⟩ else ⟨0,0,stage.val < 2,by decide,by decide⟩

def fourPinned : PinnedBank 4 3 4 :=
  ⟨⟨fourTime,fun stage => [fourQuery stage]⟩,
    fun y => if -4 ≤ y then (3860 : Nat).testBit (y+4).toNat else false,
    fun i => (#v[2,2,3,2,2,0,3,3] : Vector (Row 2) 8).get i⟩

private theorem delay_zero (stage : Fin 4) : (fourQuery stage).delay = 0 := by
  by_cases last : stage = 3 <;> simp [fourQuery,last]

private def test (high : Bool) (rows : Int → Row 2) (stage : Fin 4) : Bool :=
  let q := fourQuery stage
  let time := (fourTime stage).val
  let y : Int := q.center
  let cells := evaluate (probeRule high) time (window time fourPinned.line y) (window time rows y)
  cleared cells && (cells.get 0 == q.live)

private theorem test_exact (high : Bool) (rows : Int → Row 2) (stage : Fin 4) :
    test high rows stage = true ↔ fourPinned.holds high rows stage := by
  change test high rows stage = true ↔ ∀ q ∈ [fourQuery stage], physical q high (fourTime stage).val 0 fourPinned.line rows
  simp only [List.mem_singleton,forall_eq,physical,delay_zero,Nat.add_zero,Int.natCast_zero,Int.add_zero,Int.zero_add]
  have cone (j : Int) : (fourQuery stage).inCone 0 j ↔ j = ((fourQuery stage).center : Int) := by
    simp only [QuietProbe.Observation.inCone,delay_zero,Int.natCast_zero,Int.zero_add,Int.sub_zero,Int.add_zero]
    omega
  simp only [cone,forall_eq,clearAt,test,Bool.and_eq_true_iff,beq_iff_eq]
  rw [evaluate_exact]
  rfl

private def prefixRows (a b c d : Row 2) : Fin 4 → Row 2 :=
  Fin.cases a (Fin.cases b (Fin.cases c (fun _ => d)))

private def fill (a b c d : Row 2) : Int → Row 2 := place 4 4 0 (fourPinned.stream (prefixRows a b c d))

private theorem fill_pinned (a b c d : Row 2) : fourPinned.pinned (fill a b c d) := by
  unfold fill PinnedBank.pinned
  rw [← fourPinned.stream_boundary (prefixRows a b c d)]
  funext i
  exact sample_place 4 4 0 _ _ (by have h := i.isLt; omega)

private theorem test_congr (high : Bool) (rows other : Int → Row 2) (stage : Fin 4)
    (same : ∀ j : Int, -3 ≤ j → j < 8 → rows j = other j) : test high rows stage = test high other stage := by
  have reads : window (fourTime stage).val rows (↑(fourQuery stage).center) =
      window (fourTime stage).val other (↑(fourQuery stage).center) := by
    funext j
    unfold window
    have bounds :
        -3 ≤ ((fourQuery stage).center : Int)-((fourTime stage).val : Int)+(j.val : Int) ∧
        ((fourQuery stage).center : Int)-((fourTime stage).val : Int)+(j.val : Int) < 8 := by
      by_cases last : stage = 3
      · subst stage
        change -3 ≤ 1-4+(j.val : Int) ∧ 1-4+(j.val : Int) < 8
        have size : j.val < 9 := j.isLt
        omega
      have fit := stage.isLt
      have different : stage.val ≠ 3 := fun h => last (Fin.ext h)
      have size : j.val < 1+2*(stage.val+1) := j.isLt
      have center : (fourQuery stage).center = 0 := by unfold fourQuery; rw [if_neg last]
      rw [center]
      change -3 ≤ 0-((stage.val+1 : Nat) : Int)+(j.val : Int) ∧
        0-((stage.val+1 : Nat) : Int)+(j.val : Int) < 8
      omega
    exact same _ bounds.1 bounds.2
  dsimp only [test]
  rw [reads]

private theorem fill_same (rows : Int → Row 2) (pinned : fourPinned.pinned rows) :
    ∀ j : Int, -3 ≤ j → j < 8 → fill 0 (rows (-3)) (rows (-2)) (rows (-1)) j = rows j := by
  intro j lo hi
  let i := (j+4).toNat
  have pos : 1 ≤ i := by dsimp [i]; omega
  have fits : i < 4+2*4 := by dsimp [i]; omega
  have address : j = 0-(4 : Int)+(i : Int) := by dsimp [i]; omega
  have fromPin := fourPinned.stream_agrees (sampled 4 0 rows) pinned i fits
  have reads : fill 0 (rows (-3)) (rows (-2)) (rows (-1)) j =
      fourPinned.stream (prefixRows 0 (rows (-3)) (rows (-2)) (rows (-1))) i := by
    rw [address]
    exact sample_place 4 4 0 _ i fits
  have atJ : sampled 4 0 rows i = rows j := congrArg rows address.symm
  rw [reads,← atJ,← fromPin]
  unfold PinnedBank.stream
  by_cases first : i < 4
  · have choices : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases choices with one|two|three
    · simp only [one]; rfl
    · simp only [two]; rfl
    · simp only [three]; rfl
  · simp only [dif_neg first]

set_option maxHeartbeats 0 in
private theorem first_choice : ∀ (high : Bool) (b c d : Row 2), test high (fill 0 b c d) 0 = true → d = 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem second_choice : ∀ (high : Bool) (b c : Row 2), test high (fill 0 b c 0) 1 = true → c = 1 ∨ c = 2 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem no_tail_one : ∀ (high : Bool) (b : Row 2),
    ¬ (test high (fill 0 b 1 0) 2 = true ∧ test high (fill 0 b 1 0) 3 = true) := by decide +kernel

set_option maxHeartbeats 0 in
private theorem no_tail_two : ∀ (high : Bool) (b : Row 2),
    ¬ (test high (fill 0 b 2 0) 2 = true ∧ test high (fill 0 b 2 0) 3 = true) := by decide +kernel

def fourWitness (drop : Fin 4) : Int → Row 2 :=
  Fin.cases (fill 0 0 1 1) (Fin.cases (fill 0 0 0 0) (Fin.cases (fill 0 3 1 0) (fun _ => fill 0 0 1 0))) drop

private theorem witnesses_pinned (drop : Fin 4) : fourPinned.pinned (fourWitness drop) := by
  refine Fin.cases (fill_pinned 0 0 1 1) (fun j => ?_) drop
  refine Fin.cases (fill_pinned 0 0 0 0) (fun k => ?_) j
  exact Fin.cases (fill_pinned 0 3 1 0) (fun _ => fill_pinned 0 0 1 0) k

set_option maxHeartbeats 0 in
private theorem four_witnesses : ∀ (high : Bool) (drop stage : Fin 4), stage ≠ drop →
    test high (fourWitness drop) stage = true := by
  decide +kernel

private theorem no_four_tests (high : Bool) (b c d : Row 2)
    (valid : ∀ stage, test high (fill 0 b c d) stage = true) : False := by
  have hd := first_choice high b c d (valid 0)
  subst d
  rcases second_choice high b c (valid 1) with hc|hc
  · subst c
    exact no_tail_one high b ⟨valid 2,valid 3⟩
  · subst c
    exact no_tail_two high b ⟨valid 2,valid 3⟩

private theorem four_impossible (high : Bool) :
    ¬ (∃ rows, fourPinned.pinned rows ∧ ∀ stage, fourPinned.holds high rows stage) := by
  rintro ⟨rows,pinned,all⟩
  let known := fill 0 (rows (-3)) (rows (-2)) (rows (-1))
  have equal (stage : Fin 4) : test high known stage = test high rows stage :=
    test_congr high known rows stage (fill_same rows pinned)
  apply no_four_tests high (rows (-3)) (rows (-2)) (rows (-1))
  intro stage
  change test high known stage = true
  rw [equal]
  exact (test_exact high rows stage).mpr (all stage)

/-- All four triples are realizable at one fixed boundary. The four
    observations, with their clearances, have no common exterior. -/
theorem four_way_obstruction (high : Bool) :
    (∀ drop : Fin 4, ∃ rows, fourPinned.pinned rows ∧ ∀ stage, stage ≠ drop → fourPinned.holds high rows stage) ∧
    ¬ (∃ rows, fourPinned.pinned rows ∧ ∀ stage, fourPinned.holds high rows stage) := by
  refine ⟨?_,four_impossible high⟩
  intro drop
  refine ⟨fourWitness drop,witnesses_pinned drop,?_⟩
  intro stage keep
  exact (test_exact high (fourWitness drop) stage).mp (four_witnesses high drop stage keep)

end CVLab.CausalColumnSeam.ExteriorCut
