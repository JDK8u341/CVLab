import CVLab.SeparatorWires

namespace CVLab.SeparatorTree

/-- Count destination inspections for all forward edges of an exhaustive
binary assignment search. The weights are the slot counts of the writes. -/
def fullBranchInspections : List Nat → Nat
  | [] => 0
  | weight::rest => 2 * (weight + fullBranchInspections rest)

theorem fullBranchInspections_le (weights : List Nat) :
    fullBranchInspections weights ≤ weights.sum * 2 ^ weights.length := by
  induction weights with
  | nil => decide
  | cons weight rest ih =>
    have positive : 1 ≤ 2 ^ rest.length := Nat.two_pow_pos _
    have own : weight ≤ weight * 2 ^ rest.length := by
      simpa using Nat.mul_le_mul_left weight positive
    calc
      fullBranchInspections (weight::rest) ≤ 2 * (weight * 2 ^ rest.length + rest.sum * 2 ^ rest.length) :=
        Nat.mul_le_mul_left 2 (Nat.add_le_add own ih)
      _ = (weight::rest).sum * 2 ^ (weight::rest).length := by
        simp only [List.sum_cons,List.length_cons,Nat.pow_succ,Nat.add_mul,Nat.mul_add]
        ac_rfl

/-- Swapping a heavier write before an adjacent lighter write weakly lowers
the full-search forward cost at any depth. -/
theorem fullBranchInspections_swap (before suffix : List Nat) (a b : Nat) (heavy : b ≤ a) :
    fullBranchInspections (before ++ a::b::suffix) ≤ fullBranchInspections (before ++ b::a::suffix) := by
  induction before with
  | nil =>
    simp only [List.nil_append,fullBranchInspections]
    omega
  | cons first rest ih =>
    simp only [List.cons_append,fullBranchInspections]
    exact Nat.mul_le_mul_left 2 (Nat.add_le_add_left ih first)

private theorem moveHeavierFirst (before after : List Nat) (heavy : Nat)
    (largest : ∀ weight ∈ before, weight ≤ heavy) :
    fullBranchInspections (heavy :: (before ++ after)) ≤ fullBranchInspections (before ++ heavy::after) := by
  induction before with
  | nil => exact Nat.le_refl _
  | cons head tail ih =>
    have shifted := ih (fun weight listed => largest weight (List.mem_cons_of_mem _ listed))
    have swapped := fullBranchInspections_swap [] (tail ++ after) heavy head (largest head List.mem_cons_self)
    exact Nat.le_trans swapped (Nat.mul_le_mul_left 2 (Nat.add_le_add_left shifted head))

/-- Descending slot counts minimize exhaustive forward inspections among
all permutations of those counts. -/
theorem fullBranchInspections_min (sorted other : List Nat)
    (decreasing : sorted.Pairwise (fun a b => b ≤ a)) (same : sorted.Perm other) :
    fullBranchInspections sorted ≤ fullBranchInspections other := by
  induction sorted generalizing other with
  | nil => simp [fullBranchInspections]
  | cons first tail ih =>
    obtain ⟨before,after,rfl⟩ := List.append_of_mem (same.subset List.mem_cons_self)
    have largest (weight : Nat) (listed : weight ∈ before) : weight ≤ first := by
      have prior := same.symm.subset (List.mem_append_left (first::after) listed)
      rcases List.mem_cons.mp prior with rfl | onTail
      · exact Nat.le_refl _
      · exact List.rel_of_pairwise_cons decreasing onTail
    have tails := (same.trans List.perm_middle).cons_inv
    have best := ih (before ++ after) (List.pairwise_cons.mp decreasing).2 tails
    exact Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_left best first))
      (moveHeavierFirst before after first largest)

/-- Count forward inspections through a prefix of the false-first traversal.
Use the closed cost of the first subtree if it is exhausted, so only the
remaining subtree needs a recursive prefix calculation. -/
def prefixBranchInspections : List Nat → Nat → Nat
  | [], _ => 0
  | weight::rest, leaves =>
    if leaves = 0 then 0 else
      let block := 2 ^ rest.length
      if leaves ≤ block then weight + prefixBranchInspections rest leaves
      else 2 * weight + fullBranchInspections rest + prefixBranchInspections rest (leaves-block)

theorem prefixBranchInspections_le (weights : List Nat) (leaves : Nat) :
    prefixBranchInspections weights leaves ≤ fullBranchInspections weights := by
  induction weights generalizing leaves with
  | nil => simp [prefixBranchInspections,fullBranchInspections]
  | cons weight rest ih =>
    rw [prefixBranchInspections,fullBranchInspections]
    split
    · omega
    · dsimp only
      by_cases within : leaves ≤ 2 ^ rest.length
      · simp only [if_pos within]
        have lower := ih leaves
        omega
      · simp only [if_neg within]
        have upper := ih (leaves-2 ^ rest.length)
        omega

theorem prefixBranchInspections_full (weights : List Nat) :
    prefixBranchInspections weights (2 ^ weights.length) = fullBranchInspections weights := by
  induction weights with
  | nil => rfl
  | cons weight rest ih =>
    have positive : 0 < 2 ^ rest.length := Nat.two_pow_pos _
    have both : 2 ^ rest.length < 2 ^ rest.length * 2 := by omega
    have remainder : 2 ^ rest.length * 2 - 2 ^ rest.length = 2 ^ rest.length := by omega
    simp only [List.length_cons,Nat.pow_succ,prefixBranchInspections,
      if_neg (Nat.ne_of_gt (Nat.lt_trans positive both)),if_neg (Nat.not_le_of_lt both),
      remainder,ih,fullBranchInspections]
    omega

/-- In a wholly unsuccessful search, each interior node writes twice and
restores once. This counts touched slots and excludes the undo-record reads. -/
def fullRewindInspections : List Nat → Nat
  | [] => 0
  | weight::rest => 3 * weight + 2 * fullRewindInspections rest

theorem fullRewindInspections_eq (weights : List Nat) :
    2 * fullRewindInspections weights = 3 * fullBranchInspections weights := by
  induction weights with
  | nil => rfl
  | cons weight rest ih =>
    simp only [fullRewindInspections,fullBranchInspections]
    omega

private def acceptedOn (aFirst : Bool) : Nat :=
  let leaves := [false,true].flatMap fun first =>
    [false,true].map fun second => if aFirst then (first,second) else (second,first)
  ((leaves.findIdx? fun (a,b) => a && !b).map (·+1)).getD leaves.length

/-- Requiring the heavier variable to be true and the lighter variable to be
false reverses the comparison when the search stops on its first witness. -/
theorem branchOrder_prefix_counterexample :
    fullBranchInspections [5,1] = 14 ∧ fullBranchInspections [1,5] = 22 ∧
    prefixBranchInspections [5,1] (acceptedOn true) = 13 ∧
    prefixBranchInspections [1,5] (acceptedOn false) = 11 := by decide

end CVLab.SeparatorTree
