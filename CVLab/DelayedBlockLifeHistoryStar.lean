import CVLab.DelayedBlockLifeHistory

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.Star
open NamedDownwardFactors

def graph (k : Nat) : LifeIndependent.Edges (k+1) := Array.ofFn fun i : Fin k => (0,i.succ)

private abbrev center (k : Nat) : Name (k+1) (graph k).size := .inl 0

def digits (k : Nat) (selected : Option Bool) : Word (k+1) (graph k).size :=
  Sum.elim (fun i => if i = 0 then (if let some b := selected then (if b then 2 else 1) else 0)
                     else if selected == some true then 1 else 0)
    (fun _ => if selected == some true then 1 else 0)

def update (k : Nat) (selected : Option Bool) : List Observation :=
  selected.toList.map (probe (graph k) (center k))

private theorem endpoints (j : Fin (graph k).size) :
    (graph k)[j.val] = (0,(Fin.cast (show (graph k).size = k from Array.size_ofFn) j).succ) := Array.getElem_ofFn _

private theorem tight (k : Nat) (sel : Option Bool) : Tight (system (graph k)) (digits k sel) := by
  rw [tight_factor]
  intro j
  rw [endpoints]
  cases sel with
  | none => simp [digits,factor,Fin.succ_ne_zero,Ne.symm (Fin.succ_ne_zero _)]
  | some b => cases b <;> simp [digits,factor,Fin.succ_ne_zero,Ne.symm (Fin.succ_ne_zero _)]

private theorem reads {k} (w : LifeIndependent.LifeProgram (graph k)) (b : Bool) :
    w.Matches (update k (some b)) ↔ reading w (center k) = b := by
  constructor
  · intro h
    exact (probe_exact w _ _).mp (h _ (by simp [update]))
  · intro h obs member
    obtain rfl : obs = _ := List.mem_singleton.mp member
    exact (probe_exact w _ _).mpr h

theorem summary_update (k : Nat) (atlas : Atlas false) (sel : Option Bool) :
    summary (graph k) atlas (update k sel) = some ⟨digits k sel,tight k sel⟩ := by
  apply LifeHistory.residual_ext (center k)
  intro w
  rw [summary_exact]
  change w.Matches _ ↔ (∀ i, room (digits k sel) i (reading w i) = true) ∧ _
  cases sel with
  | none =>
    exact ⟨fun _ => ⟨fun i => by cases i <;> simp [room,digits,allows,fixed,Fin.succ_ne_zero],legal_reading w⟩,
      fun _ _ mem => (List.not_mem_nil mem).elim⟩
  | some b =>
    rw [reads]
    constructor
    · intro hit
      refine ⟨fun i => ?_,legal_reading w⟩
      have off (j : Fin (graph k).size) (on : b = true) :
          reading w (.inl (graph k)[j.val].2) = false ∧ reading w (.inr j) = false := by
        have ok := legal_reading w j
        change sideRule (reading w (.inl (graph k)[j.val].1)) _ _ = true at ok
        rw [endpoints] at ok ⊢
        have central : reading w (.inl 0) = true := hit.trans on
        simp only [sideRule,central,Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.not_eq_true'] at ok
        exact ⟨by simpa [ok.1] using ok.2,ok.1⟩
      cases i with
      | inl v =>
        cases v using Fin.cases with
        | zero => cases b <;> simp_all [room,digits,center,allows,fixed]
        | succ v =>
          cases b with
          | false => simp [room,digits,allows,fixed,Fin.succ_ne_zero]
          | true =>
            let j := Fin.cast (show (graph k).size = k from Array.size_ofFn).symm v
            have forced := (off j rfl).1
            rw [endpoints] at forced
            simpa [room,digits,allows,fixed,j,Fin.succ_ne_zero] using forced
      | inr j =>
        cases b with
        | false => rfl
        | true => simpa [room,digits,allows,fixed] using (off j rfl).2
    · intro h
      have central := h.1 (center k)
      cases b <;> simpa [digits,room,center,allows,fixed] using central

theorem reads_after (k : Nat) (atlas : Atlas false) (sel : Option Bool) (i : Name (k+1) (graph k).size) (b : Bool) :
    response (summary (graph k) atlas (update k sel)) i b = allows (digits k sel i) b := by
  rw [summary_update]
  rfl

/-- Every shared or private name changes at least one suffix answer when the center turns on. -/
theorem changes_on (k : Nat) (atlas : Atlas false) (i : Name (k+1) (graph k).size) :
    ∃ b, response (summary (graph k) atlas []) i b ≠ response (summary (graph k) atlas (update k (some true))) i b := by
  change ∃ b, response (summary (graph k) atlas (update k none)) i b ≠ _
  simp only [reads_after]
  cases i with
  | inr j => exact ⟨true,by simp [digits,allows,fixed]⟩
  | inl v =>
    by_cases eq : v = 0
    · exact ⟨false,by simp [digits,eq,allows,fixed]⟩
    · exact ⟨true,by simp [digits,eq,allows,fixed]⟩

theorem changes_off (k : Nat) (atlas : Atlas false) (i : Name (k+1) (graph k).size) :
    (∃ b, response (summary (graph k) atlas []) i b ≠ response (summary (graph k) atlas (update k (some false))) i b) ↔
      i = .inl 0 := by
  change (∃ b, response (summary (graph k) atlas (update k none)) i b ≠ _) ↔ _
  simp only [reads_after]
  cases i with
  | inr j => simp [digits]
  | inl v =>
    by_cases eq : v = 0
    · exact ⟨fun _ => congrArg Sum.inl eq,fun _ => ⟨true,by simp [digits,eq,allows,fixed]⟩⟩
    · simp [digits,eq]

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.Star
