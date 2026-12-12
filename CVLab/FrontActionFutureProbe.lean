import CVLab.FrontSixthActionCodec

namespace CVLab.FrontSixth.History.ActionRank

open PeriodicColumns (planarRule ruleChoice)

/-- A live future through the query makes the outermost bit a threshold test
    on the capped suffix. The future beyond the query may be arbitrary. -/
theorem outer_live_prefix (program : BlockProgram high t) (late : 60 ≤ t)
    (code : CompactCode high t) (future : Int → Bool) (offset : Nat)
    (lit : ∀ z : Int, 0 ≤ z → z ≤ offset → future z = true) :
    (program.catalog.decode late code future offset).1.1.1.1.1 =
      decide (2*t ≤ ((program.witness code).suffix (by omega)).val+offset) := by
  let raw := program.witness code
  let past := raw.representative t
  let state := raw.suffix (by omega)
  have fits : FrontContinuation.Fits past 0 state := raw.representative_fits (by omega)
  have joined : FrontContinuation.Fits (FrontPair.join past future) 0 state := by
    intro width cap
    have same (z : Int) (before : z < 0) : FrontPair.join past future z = past z := if_pos before
    exact ⟨fun h z lo hi => (same z hi).trans ((fits width cap).mp h z lo hi),
      fun h => (fits width cap).mpr (fun z lo hi => (same z hi).symm.trans (h z lo hi))⟩
  have physical := FrontContinuation.liveRead_physical (planarRule high) (ruleChoice high) 0 t
    joined offset (fun z lo hi => (if_neg (by omega : ¬ z < 0)).trans (lit z lo (by omega)))
  have read : program.catalog.decode late code future offset =
      Obs high t ((offset : Int)-t) (FrontPair.join past future) := by
    simpa only [show program.catalog.encode past = code from program.encode_witness late code]
      using program.catalog.exact late past future offset
  rw [read]
  simpa only [Int.zero_add,Int.zero_sub] using physical.symm

theorem outer_live (program : BlockProgram high t) (late : 60 ≤ t)
    (code : CompactCode high t) (offset : Nat) :
    (program.catalog.decode late code (fun _ => true) offset).1.1.1.1.1 =
      decide (2*t ≤ ((program.witness code).suffix (by omega)).val+offset) :=
  outer_live_prefix program late code _ offset (fun _ _ _ => rfl)

theorem outer_live_long (program : BlockProgram high t) (late : 60 ≤ t)
    (i : Fin (2*t-6)) (offset : Nat) :
    (program.catalog.decode late (.inl i) (fun _ => true) offset).1.1.1.1.1 =
      decide (2*t ≤ i.val+7+offset) :=
  outer_live program late (.inl i) offset

/-- The first bright offset for the longer suffix is still dark for the shorter one. -/
theorem outer_live_separates (program : BlockProgram high t) (late : 60 ≤ t)
    (a b : Nat) (long : 7 ≤ a) (lt : a < b) (cap : b ≤ 2*t) :
    (program.catalog.decode late (.inl ⟨a-7,by omega⟩) (fun _ => true) (2*t-b)).1.1.1.1.1 = false ∧
    (program.catalog.decode late (.inl ⟨b-7,by omega⟩) (fun _ => true) (2*t-b)).1.1.1.1.1 = true := by
  rw [outer_live_long,outer_live_long]
  exact ⟨decide_eq_false (by simp only; omega),decide_eq_true (by simp only; omega)⟩

end CVLab.FrontSixth.History.ActionRank
