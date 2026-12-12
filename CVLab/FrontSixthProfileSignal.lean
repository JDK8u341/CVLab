import CVLab.FrontSixthHorizonForm

namespace CVLab.FrontSixth.History.ActionRank.Horizon

open FrontFifth.History (baseAge)
open FrontFifth.History.ShortTail
open PeriodicColumns (readSixthIsolated_support)

/-- Past the right endpoint of the old run, the central interval reaches
    a dead cell. All six responses are already zero before padding. -/
private theorem signal_dark (rule : Bool) (t : Nat) (late : 28 ≤ t)
    (count : Fin 7) (left : Fin 15) (right : Fin (7-count.val))
    (i : Fin 7) (past : right.val < i.val) :
    (key rule t ⟨count,some (left,right)⟩).2[i.val] = blank := by
  by_cases within : i.val < 7-count.val
  · let lo := (left.val : Int)-2*(t : Int)
    let hi := (right.val : Int)-8
    let x := (i.val : Int)-t
    have := left.isLt
    have := right.isLt
    have := i.isLt
    have inside : lo ≤ x ∧ x ≤ hi := by dsimp [lo,hi,x]; omega
    rw [key_at rule t ⟨count,some (left,right)⟩ i.val within]
    simp only [signature,Vector.getElem_ofFn,FrontFifth.History.readRun,earlyBit]
    rw [if_pos inside,if_pos inside]
    refine Prod.ext ?_ ?_
    · change (FrontQuad.readRun lo hi t x,PeriodicColumns.readFifthIsolated rule lo hi t x) =
        FrontFifth.blank
      rw [← FrontFifth.History.isolated_read rule t lo hi x inside (by omega)]
      apply FrontFifth.dark_if_hole rule t x (x+t-8) _ (by omega) (Int.le_refl _)
      exact decide_eq_false (by dsimp [hi,x]; omega)
    · apply Bool.eq_false_iff.mpr
      intro lit
      have upper := (readSixthIsolated_support rule lo hi t x (by omega) (by omega) lit).2
      dsimp [hi,x] at upper
      omega
  · simp only [key,Vector.getElem_ofFn,dif_neg within]

private theorem signal_none (rule : Bool) (t : Nat) (count : Fin 7) (i : Fin 7) :
    (key rule t ⟨count,none⟩).2[i.val] = blank := by
  by_cases within : i.val < 7-count.val
  · rw [key_at rule t ⟨count,none⟩ i.val within]
    simp only [signature,Vector.getElem_ofFn,FrontFifth.History.readRun,earlyBit,blank]
  · simp only [key,Vector.getElem_ofFn,dif_neg within]

/-- At a fixed elapsed length the padded early signal is independent
    of the terminal live count. The count remains in the first field. -/
theorem profile_signal_at (rule : Bool) (t : Nat) (late : 28 ≤ t) (offset : Nat)
    (a b : Profile) (same : a.1 = b.1) :
    (key rule t (output a offset)).2 = (key rule t (output b offset)).2 := by
  obtain ⟨h,k⟩ := a
  obtain ⟨h',j⟩ := b
  change h = h' at same
  subst h'
  have := h.isLt
  have := k.isLt
  have := j.isLt
  apply Vector.ext
  intro n bound
  unfold output
  by_cases kept : offset < 15
  · simp only [dif_pos kept]
    by_cases past : 6-h.val < n
    · let i : Fin 7 := ⟨n,bound⟩
      exact (signal_dark rule _ late _ _ _ i past).trans (signal_dark rule _ late _ _ _ i past).symm
    · have hk : n < 7-k.val := by omega
      have hj : n < 7-j.val := by omega
      simp only [key,Vector.getElem_ofFn,dif_pos hk,dif_pos hj,signature,
        FrontFifth.History.readRun,earlyBit]
  · simp only [dif_neg kept]
    let i : Fin 7 := ⟨n,bound⟩
    exact (signal_none rule _ _ i).trans (signal_none rule _ _ i).symm

theorem profile_signal (rule : Bool) (r : Fin 4) (offset : Nat) (a b : Profile) (same : a.1 = b.1) :
    (key rule (baseAge r) (output a offset)).2 = (key rule (baseAge r) (output b offset)).2 :=
  profile_signal_at rule (baseAge r) (by unfold baseAge; omega) offset a b same

end CVLab.FrontSixth.History.ActionRank.Horizon
