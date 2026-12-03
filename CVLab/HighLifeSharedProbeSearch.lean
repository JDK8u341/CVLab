import CVLab.HighLifeIncrementalProbeWidth
import CVLab.HighLifeOuterProbeChoice

namespace CVLab.HighLifeRowBlocks.Clause

variable {k : Nat} {s : Summary k}

structure OuterProbePlan (k : Nat) where
  reads : List (Fin k)
  width : Nat
  extensions : Nat
  augmentations : Nat

private def baseline {outer : List (Fin k)} (state : s.WidthState outer) : OuterProbePlan k :=
  ⟨[],state.width,0,0⟩

private def compareBranches (port : Fin k) (rounds : Nat) (skip take : OuterProbePlan k) : OuterProbePlan k :=
  let extensions := skip.extensions+take.extensions+1
  let augmentations := skip.augmentations+take.augmentations+rounds
  if skip.width ≤ take.width then ⟨skip.reads,skip.width,extensions,augmentations⟩
  else ⟨port::take.reads,take.width,extensions,augmentations⟩

/-- Reuse the parent matching when including the next port. Excluding it reuses the entire parent state. -/
private def search (closed : s.Closed) {outer : List (Fin k)} (state : s.WidthState outer) :
    List (Fin k) → Nat → OuterProbePlan k
  | [], _ => baseline state
  | _, 0 => baseline state
  | p::pending, budget+1 =>
    let skip := search closed state pending (budget+1)
    if skip.width = 0 then skip
    else
      let updated := state.add closed p
      let take := search closed updated.state pending budget
      compareBranches p updated.rounds skip take

private def OptimalExtension (s : Summary k) (outer pending : List (Fin k)) (budget : Nat)
    (answer : OuterProbePlan k) : Prop :=
  answer.reads.Sublist pending ∧ answer.reads.length ≤ budget ∧
  s.HasSecondBatchBudget (answer.reads.reverse ++ outer) answer.width ∧
  ∀ key : List (Fin k), key.Sublist pending → key.length ≤ budget →
    ∀ score, s.HasSecondBatchBudget (key.reverse ++ outer) score → answer.width ≤ score

private theorem emptyExtension {outer pending : List (Fin k)} (state : s.WidthState outer)
    (closed : s.Closed) {seed : Fin k → Bool} (legal : s.Accepts seed) (budget : Nat)
    (onlyEmpty : ∀ key : List (Fin k), key.Sublist pending → key.length ≤ budget → key = []) :
    OptimalExtension s outer pending budget (baseline state) := by
  refine ⟨List.nil_sublist _,Nat.zero_le _,(state.budget_exact closed legal _).mpr (Nat.le_refl _),?_⟩
  intro key listed small cost works
  rw [onlyEmpty key listed small] at works
  exact (state.budget_exact closed legal _).mp works

private theorem search_optimal (closed : s.Closed) {seed : Fin k → Bool} (legal : s.Accepts seed)
    (pending : List (Fin k)) {outer : List (Fin k)} (state : s.WidthState outer) (budget : Nat) :
    OptimalExtension s outer pending budget (search closed state pending budget) := by
  induction pending generalizing outer budget with
  | nil =>
    rw [search]
    apply emptyExtension state closed legal
    intro key listed _
    exact List.sublist_nil.mp listed
  | cons p tail ih =>
    cases budget with
    | zero =>
      simp only [search]
      apply emptyExtension state closed legal
      intro key _ small
      exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero small)
    | succ budget =>
      rw [search]
      let skip := search closed state tail (budget+1)
      obtain ⟨skipSub,skipCap,skipWorks,skipBest⟩ := ih state (budget+1)
      change OptimalExtension s outer (p::tail) (budget+1)
        (if skip.width = 0 then skip else
          let step := state.add closed p
          compareBranches p step.rounds skip (search closed step.state tail budget))
      by_cases endEarly : skip.width = 0
      · rw [if_pos endEarly]
        exact ⟨skipSub.cons _,skipCap,skipWorks,fun _ _ _ _ _ => endEarly.symm ▸ Nat.zero_le _⟩
      rw [if_neg endEarly]
      let updated := state.add closed p
      let take := search closed updated.state tail budget
      obtain ⟨takeSub,takeCap,takeWorks,takeBest⟩ := ih updated.state budget
      have branchOptimal (key : List (Fin k)) (listed : key.Sublist (p::tail)) (fits : key.length ≤ budget+1)
          (cost : Nat) (does : s.HasSecondBatchBudget (key.reverse ++ outer) cost) :
          skip.width ≤ cost ∨ take.width ≤ cost := by
        rcases List.sublist_cons_iff.mp listed with omitted | ⟨rest,rfl,sub⟩
        · exact .inl (skipBest _ omitted fits cost does)
        · exact .inr (takeBest _ sub (by simpa using fits) cost (by
            simpa [List.reverse_cons,List.append_assoc] using does))
      change OptimalExtension s outer (p::tail) (budget+1) (compareBranches p updated.rounds skip take)
      simp only [compareBranches]
      split
      · rename_i cheaper
        refine ⟨skipSub.cons _,skipCap,skipWorks,fun key listed fits cost does => ?_⟩
        rcases branchOptimal key listed fits cost does with no | yes
        · exact no
        · exact Nat.le_trans cheaper yes
      · rename_i cheaper
        refine ⟨takeSub.cons₂ p,Nat.succ_le_succ takeCap, ?_,fun key listed fits cost does => ?_⟩
        · simpa [List.reverse_cons,List.append_assoc] using takeWorks
        · rcases branchOptimal key listed fits cost does with no | yes
          · exact Nat.le_trans (Nat.le_of_lt (Nat.lt_of_not_ge cheaper)) no
          · exact yes

/-- Number of nonempty subsets of at most the given size, via the include/exclude recurrence. -/
def outerExtensionBound : Nat → Nat → Nat
  | 0, _ => 0
  | _, 0 => 0
  | size+1, budget+1 => outerExtensionBound size (budget+1) + outerExtensionBound size budget + 1

private theorem search_work (closed : s.Closed) (pending : List (Fin k)) {outer : List (Fin k)}
    (state : s.WidthState outer) (budget : Nat) :
    let answer := search closed state pending budget
    answer.extensions ≤ outerExtensionBound pending.length budget ∧
      answer.augmentations ≤ (k+1)*answer.extensions := by
  induction pending generalizing outer budget with
  | nil => simp [search,baseline,outerExtensionBound]
  | cons p tail ih =>
    cases budget with
    | zero => simp [search,baseline,outerExtensionBound]
    | succ budget =>
      let skip := search closed state tail (budget+1)
      obtain ⟨skipExtensions,skipRounds⟩ := ih state (budget+1)
      rw [search]
      dsimp only [List.length_cons,outerExtensionBound]
      split
      · exact ⟨Nat.le_trans skipExtensions (by omega),skipRounds⟩
      · let next := state.add closed p
        let take := search closed next.state tail budget
        obtain ⟨takeExtensions,takeRounds⟩ := ih next.state budget
        have one := state.add_rounds_le closed p
        have size : state.graph.vertices.length ≤ k := by
          rw [state.graph_exact]
          exact Nat.le_trans (List.length_filter_le ..) (Nat.le_trans (List.length_filter_le ..) (by simp))
        have width : state.width ≤ k := Nat.le_trans (Nat.sub_le ..) size
        have rounds : next.rounds ≤ k+1 := Nat.le_trans one (Nat.succ_le_succ width)
        change (compareBranches p next.rounds skip take).extensions ≤
          outerExtensionBound tail.length (budget+1) + outerExtensionBound tail.length budget + 1 ∧
          (compareBranches p next.rounds skip take).augmentations ≤ (k+1)*(compareBranches p next.rounds skip take).extensions
        have len := Nat.succ_le_succ (Nat.add_le_add skipExtensions takeExtensions)
        have total := Nat.add_le_add (Nat.add_le_add skipRounds takeRounds) rounds
        unfold compareBranches
        dsimp only
        by_cases cheaper : skip.width ≤ take.width <;>
          simp only [cheaper,if_true,if_false,Nat.mul_add,Nat.mul_one] <;> exact ⟨len,total⟩

/-- Find an optimal first batch with a prescribed maximum length. Search ranges over port representatives. -/
def Summary.bestProbes (s : Summary k) (closed : s.Closed) (budget : Nat) : OuterProbePlan k :=
  let ports := s.freeRepresentatives
  if ports.length ≤ budget then ⟨ports,0,0,0⟩ else
    let answer := search closed (Summary.WidthState.prepare s []) ports budget
    {answer with reads := answer.reads.reverse}

theorem Summary.bestProbes_exact (s : Summary k) (closed : s.Closed) {seed : Fin k → Bool}
    (legal : s.Accepts seed) (budget : Nat) :
    let answer := s.bestProbes closed budget
    answer.reads.length ≤ budget ∧ s.HasSecondBatchBudget answer.reads answer.width ∧
      ∀ key, key.length ≤ budget → ∀ score, s.HasSecondBatchBudget key score → answer.width ≤ score := by
  dsimp only [bestProbes]
  by_cases cap : s.freeRepresentatives.length ≤ budget
  · rw [if_pos cap]
    refine ⟨cap,?_,fun _ _ _ _ => Nat.zero_le _⟩
    intro v _
    refine ⟨[],Nat.le_refl _,fun a b goodA goodB sameA sameB _ => ?_⟩
    exact (s.freeRepresentatives_minimal closed legal).1 a b goodA goodB (sameA.trans sameB.symm)
  rw [if_neg cap]
  let answer := search closed (Summary.WidthState.prepare s []) s.freeRepresentatives budget
  obtain ⟨_,within,works,optimal⟩ := search_optimal closed legal s.freeRepresentatives (Summary.WidthState.prepare s []) budget
  change answer.reads.reverse.length ≤ budget ∧ s.HasSecondBatchBudget answer.reads.reverse answer.width ∧ _
  refine ⟨by simpa using within, by simpa using works, ?_⟩
  intro key cap score fits
  let canonical := s.canonicalOuter key
  let chosen := s.freeRepresentatives.filter canonical.contains
  have sub : chosen.Sublist s.freeRepresentatives := List.filter_sublist
  have inside (i : Fin k) (mem : i ∈ chosen) : i ∈ canonical :=
    List.contains_iff_mem.mp (List.mem_filter.mp mem).2
  have small := nodup_length_of_subset chosen canonical ((finRange_distinct k).filter _ |>.filter _) inside
  have length := Nat.le_trans small (Nat.le_trans (s.canonicalOuter_length key) cap)
  have covers (i : Fin k) (inKey : i ∈ canonical) : i ∈ chosen.reverse ++ [] := by
    simp only [List.append_nil,List.mem_reverse]
    exact List.mem_filter.mpr ⟨s.canonicalOuter_inside closed key i inKey,List.contains_iff_mem.mpr inKey⟩
  exact optimal chosen sub length score (((s.canonicalOuter_budget closed key score).mpr fits).mono_outer covers)

theorem Summary.bestProbes_work (s : Summary k) (closed : s.Closed) (budget : Nat) :
    let answer := s.bestProbes closed budget
    answer.extensions ≤ outerExtensionBound s.freeRepresentatives.length budget ∧
      answer.augmentations ≤ (k+1)*answer.extensions := by
  dsimp only [bestProbes]
  split
  · simp
  · exact search_work closed s.freeRepresentatives (Summary.WidthState.prepare s []) budget

end CVLab.HighLifeRowBlocks.Clause
