import CVLab.FrontSixthResetSchema

-- Each rule and phase uses its own bounded replay.
set_option Elab.async false

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Reset

open FrontFifth.History (baseAge)
open FrontFifth.History.ShortTail (output)

private def replay (h : Fin 7) (d : Nat) (rule : Bool) (r : Fin 4) : Vector Response 7 :=
  (packedKey r (fun w => (rows rule r)[w.val]) (output ⟨h,0⟩ d)).2

private theorem replay_exact (h : Fin 7) (d : Nat) (rule : Bool) (r : Fin 4) :
    replay h d rule r = signal h d rule r := by
  unfold replay signal
  rw [packedKey_exact rule r _ (fun w => by simp only [rows,Vector.getElem_ofFn])]

private theorem start_mod (h : Fin 7) (m : Nat) : start h m = start h (m%8) := by
  simp only [start,Nat.mod_mod]

private theorem start_bound (h : Fin 7) (m : Nat) : start h m ≤ 124 := by
  have all : ∀ h : Fin 7, ∀ i : Fin 8, start h i.val ≤ 124 := by decide +kernel
  rw [start_mod]
  exact all h ⟨m%8,Nat.mod_lt _ (by decide)⟩

/-- Share the 21 replay widths between the darkness and merge checks.
    The last length in the first table also represents every length above
    125 for elapsed length six, with all four offsets zero. -/
private def checks (rule : Bool) (r : Fin 4) : Prop :=
  (∀ (h : Fin 7) (i : Fin 21), ¬ live h (105+i.val) →
    (replay h (119+2*r.val-(105+i.val)) rule r == replay h 15 rule r) = true) ∧
  (∀ (h : Fin 7) (i : Fin 8), (h.val ≠ 6 ∨ i.val = 7) →
    start h i.val ≠ norm h (start h i.val) →
    (replay h (119+2*r.val-start h i.val) rule r ==
      replay h (119+2*r.val-norm h (start h i.val)) rule r) = true)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem verified (rule : Bool) (r : Fin 4) : checks rule r := by
  have options : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by revert r; decide
  unfold checks
  rcases options with rfl | rfl | rfl | rfl <;> cases rule <;> decide +kernel

private theorem inactive_table (h : Fin 7) (i : Fin 21) (rule : Bool) (r : Fin 4) :
    ¬ live h (105+i.val) → window h (105+i.val) rule r = signal h 15 rule r := by
  rw [window,← replay_exact,← replay_exact,← beq_iff_eq]
  exact (verified rule r).1 h i

theorem inactive (h : Fin 7) (m : Nat) (off : ¬ live h m) (rule : Bool) (r : Fin 4) :
    window h m rule r = signal h 15 rule r := by
  by_cases low : m ≤ 104
  · unfold window signal
    rw [output_cap ⟨h,0⟩ (119+2*r.val-m) 15 (by omega)]
  by_cases high : 125 ≤ m
  · have bound := start_bound h m
    have endcase : h = 6 := by
      apply Fin.ext
      unfold live at off
      change h.val = 6
      omega
    subst h
    have table := inactive_table 6 20 rule r (by decide)
    have := r.isLt
    rw [window,show 119+2*r.val-m = 0 by omega]
    rw [window,show 119+2*r.val-(105+(20 : Fin 21).val) = 0 by
      change 119+2*r.val-(105+20) = 0
      omega] at table
    exact table
  let i : Fin 21 := ⟨m-105,by omega⟩
  have idx : m = 105+i.val := by dsimp only [i]; omega
  rw [idx] at off ⊢
  exact inactive_table h i rule r off

theorem merged (h : Fin 7) (m : Nat) (on : live h m) (rule : Bool) (r : Fin 4) :
    window h (start h m) rule r = window h (norm h (start h m)) rule r := by
  by_cases fixed : start h m = norm h (start h m)
  · exact congrArg (fun a => window h a rule r) fixed
  rw [start_mod] at fixed ⊢
  rw [window,window,← replay_exact,← replay_exact,← beq_iff_eq]
  exact (verified rule r).2 h ⟨m%8,Nat.mod_lt _ (by decide)⟩ on.2 fixed

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Reset
