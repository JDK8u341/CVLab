import CVLab.FrontActionSaturated

namespace CVLab.FrontSixth.History.ActionRank.Horizon

open FrontStream (Block span)

/-- Cut after at most `n` cells. Only a block containing the cut strictly
    in its interior is split. The untouched suffix is shared. -/
private def cut (n : Nat) : Input → Input × Input
  | [] => ([], [])
  | b :: rest =>
    if n = 0 then ([], b :: rest)
    else if n < b.length then
      ([⟨b.value,n⟩], ⟨b.value,b.length-n⟩ :: rest)
    else
      let pair := cut (n-b.length) rest
      (b :: pair.1, pair.2)

/-- Split off the last `k` cells, or the whole word if shorter.
    Compute the total span once and visit at most one prefix of blocks. -/
def splitTail (k : Nat) (input : Input) : Input × Input :=
  cut (span input - k) input

private theorem cut_sizes (n : Nat) (input : Input) :
    span (cut n input).1 = min n (span input) ∧
    span (cut n input).2 = span input - n ∧
    (cut n input).1.length + (cut n input).2.length ≤ input.length + 1 := by
  induction input generalizing n with
  | nil => simp [cut,span]
  | cons b rest ih =>
    have recSize := ih (n-b.length)
    rw [cut]
    split
    · subst n
      simp [span]
    · split
      · simp only [span,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,
          List.length_nil]
        omega
      · simp only [span,List.map_cons,List.sum_cons,List.length_cons] at recSize ⊢
        omega

theorem split_span (k : Nat) (input : Input) :
    span (splitTail k input).1 + span (splitTail k input).2 = span input := by
  obtain ⟨left,right,_⟩ := cut_sizes (span input-k) input
  rw [splitTail,left,right]
  omega

theorem tail_span (k : Nat) (input : Input) :
    span (splitTail k input).2 = min k (span input) := by
  rw [splitTail,(cut_sizes _ _).2.1]
  omega

theorem split_blocks (k : Nat) (input : Input) :
    (splitTail k input).1.length + (splitTail k input).2.length ≤ input.length + 1 :=
  (cut_sizes _ input).2.2

/-- Any reader that merges consecutive runs of a common value can
    consume the two pieces without observing the cut. -/
theorem split_fold (step : α → Block → α)
    (merge : ∀ (a : α) (bit : Bool) (m n : Nat),
      step (step a ⟨bit,m⟩) ⟨bit,n⟩ = step a ⟨bit,m+n⟩)
    (k : Nat) (input : Input) (a : α) :
    input.foldl step a =
      (splitTail k input).2.foldl step ((splitTail k input).1.foldl step a) := by
  unfold splitTail
  generalize span input - k = n
  induction input generalizing a n with
  | nil => rfl
  | cons b rest ih =>
    rw [cut]
    split
    · rfl
    · split
      · rename_i inside
        simp only [List.foldl_cons,List.foldl_nil,merge,Nat.add_sub_of_le (Nat.le_of_lt inside)]
      · exact ih (step a b) (n-b.length)

theorem split_advance (q : BlockProgram rule v) (late : 60 ≤ v)
    (k : Nat) (input : Input) (code : CompactCode rule v) :
    q.advance late code input =
      q.advance late (q.advance late code (splitTail k input).1) (splitTail k input).2 :=
  split_fold (fun a b => q.appendBlock late a b.value b.length)
    (fun a bit m n => q.appendBlock_merge late a bit m n) k input code

theorem split_finalLive (k : Nat) (input : Input) :
    finalLive input = finalLive ((splitTail k input).1 ++ (splitTail k input).2) := by
  rw [finalLive,finalLive,List.foldl_append]
  apply split_fold
  intro a bit m n
  cases bit <;> by_cases hn : n = 0 <;> simp [hn,Nat.add_assoc]

end CVLab.FrontSixth.History.ActionRank.Horizon
