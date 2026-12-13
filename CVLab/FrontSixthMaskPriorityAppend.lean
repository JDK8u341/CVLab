import CVLab.FrontSixthMaskPriority

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.Priority

open ContiguousSeam.CountTransfer

/-- Expand each intermediate endpoint in priority order. The first visit
    to an exit wins, including when multiple intermediate points lead there. -/
def merge (s t : Summary) : Summary :=
  tabulatePairs fun l => ((readPair s l).flatMap (readPair t)).eraseDups

private theorem skip_seen (xs ys seen : Row) (prior : ∀ x ∈ xs, x ∈ seen) :
    List.eraseDups.loop (xs ++ ys) seen = List.eraseDups.loop ys seen := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,List.eraseDups.loop,List.elem_iff.mpr (prior x (by simp))]
    exact ih fun z hz => prior z (List.mem_cons_of_mem _ hz)

private theorem skip_after (pre xs ys seen : Row) (prior : ∀ x ∈ xs, x ∈ pre ∨ x ∈ seen) :
    List.eraseDups.loop (pre ++ (xs ++ ys)) seen = List.eraseDups.loop (pre ++ ys) seen := by
  induction pre generalizing seen with
  | nil => exact skip_seen xs ys seen (by simpa using prior)
  | cons a pre ih =>
    rw [List.cons_append,List.cons_append,List.eraseDups.loop,List.eraseDups.loop]
    cases check : seen.elem a
    · apply ih
      intro z hz
      rcases prior z hz with hp|hs
      · rcases List.mem_cons.mp hp with rfl|hp
        · exact Or.inr (by simp)
        · exact Or.inl hp
      · exact Or.inr (List.mem_cons_of_mem _ hs)
    · apply ih
      intro z hz
      rcases prior z hz with hp|hs
      · rcases List.mem_cons.mp hp with rfl|hp
        · exact Or.inr (List.elem_iff.mp check)
        · exact Or.inl hp
      · exact Or.inr hs

/-- A repeated intermediate point contributes exactly the same block of
    exits as on its first visit. Removing the whole block is order preserving. -/
private theorem expand_loop (xs seen pre post : Row) (f : Pair → Row) :
    (pre ++ ((List.eraseDups.loop xs seen).flatMap f ++ post)).eraseDups =
    ((pre ++ seen.reverse.flatMap f) ++ (xs.flatMap f ++ post)).eraseDups := by
  induction xs generalizing seen with
  | nil => simp [List.eraseDups.loop]
  | cons a xs ih =>
    rw [List.eraseDups.loop]
    cases check : seen.elem a
    · simp only [ih,List.reverse_cons,List.flatMap_append,List.flatMap_singleton,
        List.flatMap_cons,List.flatMap_nil,List.nil_append,List.append_assoc]
    · rw [ih,List.flatMap_cons,List.append_assoc (f a)]
      symm
      apply skip_after
      intro z hz
      exact Or.inl (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
        ⟨a,List.mem_reverse.mpr (List.elem_iff.mp check),hz⟩)))

private theorem expand_source (xs : Row) (f : Pair → Row) :
    (xs.eraseDups.flatMap f).eraseDups = (xs.flatMap f).eraseDups := by
  simpa [List.eraseDups] using expand_loop xs [] [] [] f

private theorem erase_mid (pre xs post : Row) :
    (pre ++ (xs.eraseDups ++ post)).eraseDups = (pre ++ (xs ++ post)).eraseDups := by
  simpa [List.eraseDups] using expand_loop xs [] pre post (fun x => [x])

private theorem expand_rows (xs pre : Row) (f : Pair → Row) :
    (pre ++ xs.flatMap (fun x => (f x).eraseDups)).eraseDups =
    (pre ++ xs.flatMap f).eraseDups := by
  induction xs generalizing pre with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.flatMap_cons,erase_mid,← List.append_assoc,ih,List.append_assoc]

private theorem step_merge (s t : Summary) (b : Bool) :
    step (merge s t) b = merge s (step t b) := by
  unfold step merge
  apply congrArg (tabulatePairs (α := Row))
  funext l
  simp only [read_tabulate_pairs,advance,expand_source,List.flatMap_assoc]
  have read_step :
      readPair (tabulatePairs fun l => ((readPair t l).flatMap (single b)).eraseDups) =
      fun l => ((readPair t l).flatMap (single b)).eraseDups :=
    funext fun l => read_tabulate_pairs _ l
  rw [read_step]
  exact (expand_rows (readPair s l) [] (fun x => (readPair t x).flatMap (single b))).symm

private theorem fold_merge (s t : Summary) (xs : List Bool) :
    xs.foldl step (merge s t) = merge s (xs.foldl step t) := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons,List.foldl_cons,step_merge,ih]

private theorem merge_initial (m : List Bool) : merge (summary m) initial = summary m := by
  have unit : readPair initial = fun x => [x] := funext fun x => read_tabulate_pairs _ x
  rw [← List.reverse_reverse m]
  cases m.reverse with
  | nil =>
    change merge initial initial = initial
    rw [merge,unit]
    rfl
  | cons x xs =>
    rw [List.reverse_cons,summary,List.foldl_append,List.foldl_cons,List.foldl_nil,merge,unit,step]
    apply congrArg (tabulatePairs (α := Row))
    funext l
    rw [read_tabulate_pairs,List.flatMap_singleton',advance]
    simpa using erase_mid [] ((readPair (xs.reverse.foldl step initial) l).flatMap (single x)) []

theorem summary_append (u v : List Bool) :
    summary (u ++ v) = merge (summary u) (summary v) := by
  rw [summary,List.foldl_append]
  change v.foldl step (summary u) = _
  exact (congrArg (fun s => v.foldl step s) (merge_initial u).symm).trans (fold_merge _ _ _)

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.Priority
