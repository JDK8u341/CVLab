import CVLab.FrontSixthMaskPriorityLex
import CVLab.FrontSixthMaskPriorityCodes

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.Priority.Code

open ContiguousSeam.CountTransfer

def hit (i : Fin 94) (l r : Pair) := (lookup i l).contains r

/-- The first compatible exit in the ordered row selects the least
    prefix witness. Only the two local codes and both endpoint pairs
    are queried. The default is irrelevant on infeasible endpoints. -/
def pick (i j : Fin 94) (l r : Pair) : Pair :=
  ((lookup i l).find? (fun c => hit j c r)).getD (false,false)

theorem hit_rank (m : List Bool) (l r : Pair) :
    hit (rank m) l r = entry (table m) l r := by
  apply Bool.eq_iff_iff.mpr
  rw [hit,lookup_rank,List.contains_iff_mem,mem_summary]

private theorem find_first {p : Pair → Bool} {xs : Row} {x : Pair}
    (mem : x ∈ xs) (ok : p x = true)
    (least : ∀ y ∈ xs, p y = true → xs.idxOf x ≤ xs.idxOf y) : xs.find? p = some x := by
  induction xs with
  | nil => contradiction
  | cons h xs ih =>
    by_cases good : p h = true
    · rw [List.find?_cons_of_pos good]
      have zero := least h List.mem_cons_self good
      by_cases same : h = x
      · exact congrArg some same
      · simp [List.idxOf_cons,cond_eq_if,same] at zero
    · rw [List.find?_cons_of_neg good]
      have ne : h ≠ x := fun eq => good (eq.symm ▸ ok)
      apply ih ((List.mem_cons.mp mem).resolve_left (Ne.symm ne))
      intro y hy test
      have diff : h ≠ y := fun eq => good (eq.symm ▸ test)
      simpa [List.idxOf_cons,cond_eq_if,ne,diff] using
        least y (List.mem_cons_of_mem _ hy) test

theorem pick_best {u v : List Bool} (a : Piece u) (b : Piece v) (l r : Pair)
    (ok : entry (table (u++v)) l r = true) : pick (rank u) (rank v) l r = a.best b l r := by
  obtain ⟨left,right,least⟩ := a.best_spec b l r ok
  have choice : (readPair (summary u) l).find? (fun c => hit (rank v) c r) =
      some (a.best b l r) := by
    refine find_first ((mem_summary ..).mpr left) ((hit_rank ..).trans right) ?_
    intro d mem good
    have before := (mem_summary ..).mp mem
    have after := (hit_rank v d r).symm.trans good
    exact (idx_le_iff_lex a _ _ _ left before).mpr (least d before after)
  rw [pick,lookup_rank,choice]
  rfl

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.Priority.Code
