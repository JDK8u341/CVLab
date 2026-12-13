import CVLab.FrontSixthMaskPriorityCodes

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.Priority.Code

private def positivePhase : Nat → Fin 94
  | 0 => 2
  | 1 => 6
  | _ => 13

/-- Ordered summary of a homogeneous run. The disabled transition
    stabilizes after two steps. The enabled transition has a three-cycle
    from its first step. No list of the given length is built. -/
def runCode : Bool → Nat → Fin 94
  | _,0 => start
  | false,1 => 1
  | false,_+2 => 3
  | true,n+1 => positivePhase (n%3)

theorem runCode_step (b : Bool) (n : Nat) :
    runCode b (n+1) = step (runCode b n) b := by
  cases n with
  | zero => cases b <;> rfl
  | succ n =>
    cases b with
    | false => cases n <;> rfl
    | true =>
      change positivePhase ((n+1)%3) = step (positivePhase (n%3)) true
      rcases (show n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2 by omega) with h|h|h
      · rw [h,show (n+1)%3 = 1 by omega]; rfl
      · rw [h,show (n+1)%3 = 2 by omega]; rfl
      · rw [h,show (n+1)%3 = 0 by omega]; rfl

theorem runCode_eq (b : Bool) (n : Nat) :
    runCode b n = rank (List.replicate n b) := by
  have snoc (j : Nat) : List.replicate (j+1) b = List.replicate j b ++ [b] := by
    induction j with
    | zero => rfl
    | succ j ih => rw [List.replicate_succ,ih,← List.cons_append,← List.replicate_succ,ih]
  induction n with
  | zero => cases b <;> rfl
  | succ n ih => rw [runCode_step,ih,snoc,rank,rank,List.foldl_append]; rfl

theorem runCode_add (b : Bool) (m n : Nat) :
    runCode b (m+n) = compose (runCode b m) (runCode b n) := by
  have eq : List.replicate (m+n) b = List.replicate m b ++ List.replicate n b := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_add,List.replicate_succ,ih,List.replicate_succ,List.cons_append]
  rw [runCode_eq,eq,rank_append,runCode_eq,runCode_eq]

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.Priority.Code
