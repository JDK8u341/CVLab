import CVLab.OneColumnRunReadout

namespace CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns

/-- A nonempty observation on either moving track. -/
def Visible (tracks : Line × Line) : Prop :=
  ∃ row, tracks.1 row = true ∨ tracks.2 row = true

private theorem no_visible_empty : ¬ Visible (empty,empty) := by
  rintro ⟨_,alive|alive⟩ <;> cases alive

private theorem visible_shift (tracks : Line × Line) (delta : Int) :
    Visible (translate delta tracks.1,translate delta tracks.2) ↔ Visible tracks := by
  constructor
  · rintro ⟨y,reads⟩
    exact ⟨y-delta,reads⟩
  · rintro ⟨y,reads⟩
    refine ⟨y+delta,?_⟩
    simpa only [translate,Int.add_sub_cancel] using reads

private theorem aligned_dark_outside (time : Nat) (width : Nat) (row : Int)
    (outside : row < 0 ∨ (width : Int) ≤ row) :
    let aligned := interval 0 ((width : Int)-1)
    (run time aligned aligned).1 row = false ∧ (run time aligned aligned).2 row = false := by
  let aligned := interval 0 ((width : Int)-1)
  let band := paired aligned aligned
  have supports : band.InRows 0 width := by
    intro y offset outside
    have dark : aligned y = false := decide_eq_false (by simp only [Int.zero_add] at outside; omega)
    cases offset using Fin.cases <;> exact dark
  have confined := (supports.wedge.run life (.inl rfl) time).rows
  change ((paired aligned aligned).run life time).InRows _ _ at confined
  rw [run_paired] at confined
  exact ⟨confined row 0 (by simpa using outside),confined row 1 (by simpa using outside)⟩

private def tiny (time : Nat) (width : Fin 8) : Bool :=
  let aligned := interval 0 ((width.val : Int)-1)
  let tracks := run time aligned aligned
  (List.finRange 7).any fun row => tracks.1 (row.val : Int) || tracks.2 (row.val : Int)

private theorem tiny_exact (time : Nat) (lo : Int) (width : Fin 8) :
    tiny time width = true ↔
      Visible (run time (interval lo (lo+(width.val : Int)-1)) (interval lo (lo+(width.val : Int)-1))) := by
  have start : lo+(width.val : Int)-1 = lo+((width.val : Int)-1) := by omega
  rw [start,Inverse.interval_translate,run_translate,visible_shift]
  unfold tiny Visible
  rw [List.any_eq_true]
  constructor
  · rintro ⟨row,_,reads⟩
    exact ⟨row.val,Bool.or_eq_true_iff.mp reads⟩
  · rintro ⟨row,reads⟩
    have inside : 0 ≤ row ∧ row < (width.val : Int) := by
      apply Classical.byContradiction
      intro out
      have dark := aligned_dark_outside time width.val row (by omega)
      dsimp only at dark
      rcases reads with reads|reads
      · rw [reads] at dark
        cases dark.1
      · rw [reads] at dark
        cases dark.2
    let i : Fin 7 := ⟨row.toNat,by have := width.isLt; omega⟩
    have address : (i.val : Int) = row := by dsimp [i]; omega
    refine ⟨i,mem_finRange i,Bool.or_eq_true_iff.mpr ?_⟩
    rw [address]
    exact reads

def firstLength (phase : Fin 4) : Nat :=
  (#v[1,2,3,5] : Vector Nat 4)[phase.val]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tiny0 : ∀ width : Fin 8, tiny 0 width = decide (firstLength (0 : Fin 4) ≤ width.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tiny1 : ∀ width : Fin 8, tiny 1 width = decide (firstLength (1 : Fin 4) ≤ width.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tiny2 : ∀ width : Fin 8, tiny 2 width = decide (firstLength (2 : Fin 4) ≤ width.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tiny3 : ∀ width : Fin 8, tiny 3 width = decide (firstLength (3 : Fin 4) ≤ width.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tiny4 : ∀ width : Fin 8, tiny 4 width = (width == 5) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tiny5 : ∀ width : Fin 8, tiny 5 width = false := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tiny6 : ∀ width : Fin 8, tiny 6 width = false := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tiny7 : ∀ width : Fin 8, tiny 7 width = false := by
  decide +kernel

private theorem phase_cases (phase : Fin 4) : phase = 0 ∨ phase = 1 ∨ phase = 2 ∨ phase = 3 := by
  revert phase
  decide +kernel

private theorem tiny_recent (phase : Fin 4) (width : Fin 8) :
    tiny phase.val width = decide (firstLength phase ≤ width.val) := by
  rcases phase_cases phase with rfl|rfl|rfl|rfl
  · exact tiny0 width
  · exact tiny1 width
  · exact tiny2 width
  · exact tiny3 width

private theorem tiny_earlier (phase : Fin 4) (width : Fin 8) :
    tiny (4+phase.val) width = ((phase == 0) && (width == 5)) := by
  rcases phase_cases phase with rfl|rfl|rfl|rfl
  · exact tiny4 width
  · exact tiny5 width
  · exact tiny6 width
  · exact tiny7 width

private theorem long_visible (phase : Fin 4) (lo hi : Int) (long : lo+7 ≤ hi) :
    Visible (phasePair phase lo hi) := by
  have phaseBound := phase.isLt
  refine ⟨lo+phaseMargin phase,Or.inl ?_⟩
  change intervalPhase phase lo hi (lo+phaseMargin phase) = true
  unfold intervalPhase
  by_cases even : phase.val % 2 = 0
  · rw [if_pos even]
    exact decide_eq_true (by unfold phaseMargin; omega)
  · rw [if_neg even]
    simp only [pulse,decide_true,Bool.true_or]


private theorem firstLength_range (phase : Fin 4) : 1 ≤ firstLength phase ∧ firstLength phase ≤ 5 := by
  revert phase
  decide +kernel

theorem aligned_visible (blocks : Nat) (phase : Fin 4) (lo hi : Int) :
    Visible (alignedPhase blocks phase lo hi) ↔
      lo+8*(blocks : Int)+(firstLength phase : Int)-1 ≤ hi ∨
      (phase = 0 ∧ 0 < blocks ∧ hi = lo+8*(blocks : Int)-4) := by
  have len := firstLength_range phase
  unfold alignedPhase
  dsimp only
  split
  · rename_i long
    exact ⟨fun _ => .inl (by omega),fun _ => long_visible _ _ _ (by omega)⟩
  · rename_i notLong
    split
    · rename_i recent
      let lo' := lo+4*(blocks : Int)
      let hi' := hi-4*(blocks : Int)
      let width : Fin 8 := ⟨(hi'-lo'+1).toNat,by dsimp [lo',hi']; omega⟩
      have ended : lo'+(width.val : Int)-1 = hi' := by dsimp [lo',hi',width]; omega
      have checked := tiny_exact phase.val lo' width
      rw [tiny_recent,decide_eq_true_eq,ended] at checked
      change Visible (run phase.val (interval lo' hi') (interval lo' hi')) ↔ _
      rw [← checked]
      constructor
      · intro fit
        apply Or.inl
        dsimp [width,lo',hi'] at fit
        omega
      · rintro (main|⟨_,_,exception⟩)
        · dsimp [width,lo',hi']
          omega
        · omega
    · rename_i notRecent
      split
      · rename_i earlier
        let lo' := lo+4*((blocks-1 : Nat) : Int)
        let hi' := hi-4*((blocks-1 : Nat) : Int)
        let width : Fin 8 := ⟨(hi'-lo'+1).toNat,by have := earlier.1; have := earlier.2; dsimp [lo',hi']; omega⟩
        have ended : lo'+(width.val : Int)-1 = hi' := by have := earlier.2; dsimp [lo',hi',width]; omega
        have checked := tiny_exact (4+phase.val) lo' width
        rw [tiny_earlier,Bool.and_eq_true,beq_iff_eq,beq_iff_eq,ended] at checked
        change Visible (run (4+phase.val) (interval lo' hi') (interval lo' hi')) ↔ _
        rw [← checked]
        constructor
        · rintro ⟨zero,five⟩
          have sized := congrArg Fin.val five
          exact Or.inr ⟨zero,earlier.1,by have := earlier.1; dsimp [lo',hi',width] at sized; omega⟩
        · rintro (main|⟨zero,pos,exception⟩)
          · omega
          · refine ⟨zero,Fin.ext ?_⟩
            dsimp [lo',hi',width]
            omega
      · rename_i outside
        constructor
        · exact fun lit => (no_visible_empty lit).elim
        · rintro (main|⟨zero,pos,exception⟩)
          · omega
          · exact (outside ⟨pos,by omega⟩).elim

/-- Exact lengths of initial east runs visible at time 1 + 4 * blocks + phase.
    The exceptional length is isolated from the long family by three dark lengths. -/
theorem initial_visible (blocks : Nat) (phase : Fin 4) (lo hi : Int) :
    Visible (run (1+4*blocks+phase.val) empty (interval lo hi)) ↔
      8*(blocks : Int)+(firstLength phase : Int)+2 ≤ hi-lo+1 ∨
      (phase = 0 ∧ 0 < blocks ∧ hi-lo+1 = 8*(blocks : Int)-1) := by
  rw [show 1+4*blocks+phase.val = 1+(4*blocks+phase.val) by omega,
    run_add 1 (4*blocks+phase.val),first_interval,← alignedPhase_exact,aligned_visible]
  omega

private theorem firstLength_linear (phase : Fin 4) :
    2*phase.val ≤ firstLength phase+3 := by
  revert phase
  decide +kernel

theorem short_run_empty_sharp (time : Nat) (lo hi : Int) (short : hi-lo+1 < 2*(time : Int)-3) :
    run time empty (interval lo hi) = (empty,empty) := by
  cases time with
  | zero =>
    rw [interval_empty lo hi (by omega)]
    rfl
  | succ time =>
    let phase : Fin 4 := ⟨time%4,Nat.mod_lt _ (by decide)⟩
    have clock : time+1 = 1+4*(time/4)+phase.val := by dsimp [phase]; omega
    have lower := firstLength_linear phase
    have cannot : ¬ Visible (run (time+1) empty (interval lo hi)) := by
      rw [clock,initial_visible]
      intro accepted
      dsimp [phase] at lower accepted
      rcases accepted with main|⟨zero,positive,extra⟩
      · omega
      · have rest := congrArg Fin.val zero
        dsimp [phase] at rest
        omega
    apply Prod.ext <;> funext y
    · apply Bool.eq_false_iff.mpr
      exact fun lit => cannot ⟨y,.inl lit⟩
    · apply Bool.eq_false_iff.mpr
      exact fun lit => cannot ⟨y,.inr lit⟩

end CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns
