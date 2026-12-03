import CVLab.HighLifeTransferIndex

namespace CVLab.HighLifeRowBlocks.Clause

variable {k start stop depth : Nat} {α : Type}

private abbrev CutAnswer (k : Nat) (α : Type) := (Nat × α) × Vector Bool k

structure CutGroup (k : Nat) (α : Type) where
  cut : Nat
  requests : List (Nat × α)
  input : Vector Bool k

def CutGroup.answers (group : CutGroup k α) : List (CutAnswer k α) :=
  group.requests.map fun request => (request, group.input)

/-- The half-open interval gives its midpoint to the right child. All requests entering
    that child share the one materialized assignment at its entrance. -/
private def TransferIndex.readWithin {start stop depth : Nat} (pending : List (Nat × α)) (input : Vector Bool k)
    (tree : TransferIndex (fun _ => k) start stop depth) : List (CutGroup k α) × Nat :=
  if pending.isEmpty then ([], 0) else
    match tree with
    | .leaf cut _ => ([⟨cut, pending, input⟩], 0)
    | .node middle left right _ =>
      let before := fun request : Nat × α => decide (request.1 < middle)
      let leftRead := left.readWithin (pending.filter before) input
      let after := pending.filter fun request => !before request
      if after.isEmpty then leftRead else
        let atMiddle := Vector.ofFn (left.total.run input.get)
        let rightRead := right.readWithin after atMiddle
        (leftRead.1 ++ rightRead.1, leftRead.2 + rightRead.2 + 1)

/-- Read a closed interval and return one group for each occupied cut. -/
def TransferIndex.readGroupedBatch (tree : TransferIndex (fun _ => k) start stop depth)
    (pending : List (Nat × α)) (input : Vector Bool k) (_inside : ∀ q ∈ pending, start ≤ q.1 ∧ q.1 ≤ stop) :
    List (CutGroup k α) × Nat :=
  let before := fun request : Nat × α => decide (request.1 < stop)
  let interior := tree.readWithin (pending.filter before) input
  let atEnd := pending.filter fun request => !before request
  if atEnd.isEmpty then interior else
    let value := Vector.ofFn (tree.total.run input.get)
    (interior.1 ++ [⟨stop, atEnd, value⟩], interior.2 + 1)

/-- Each request retains its caller's payload even at a shared cut. -/
def TransferIndex.readBatch (tree : TransferIndex (fun _ => k) start stop depth)
    (pending : List (Nat × α)) (input : Vector Bool k) (inside : ∀ q ∈ pending, start ≤ q.1 ∧ q.1 ≤ stop) :
    List (CutAnswer k α) × Nat :=
  let grouped := tree.readGroupedBatch pending input inside
  (grouped.1.flatMap CutGroup.answers, grouped.2)

private theorem TransferIndex.readWithin_groups (tree : TransferIndex (fun _ => k) start stop depth)
    (pending : List (Nat × α)) (input : Vector Bool k) (inside : ∀ q ∈ pending, start ≤ q.1 ∧ q.1 < stop) :
    let groups := (tree.readWithin pending input).1
    groups.Pairwise (fun a b => a.cut < b.cut) ∧
      ∀ group ∈ groups, (start ≤ group.cut ∧ group.cut < stop) ∧ group.requests ≠ [] ∧
        ∀ q ∈ group.requests, q.1 = group.cut := by
  induction tree generalizing pending input with
  | leaf p transfer =>
    rw [readWithin]
    split
    · simp
    · rename_i nonempty
      simp only [List.pairwise_singleton, true_and, List.mem_singleton, forall_eq]
      refine ⟨⟨Nat.le_refl _, Nat.lt_succ_self _⟩, fun empty => nonempty (List.isEmpty_iff.mpr empty), ?_⟩
      intro q member
      exact Nat.le_antisymm (Nat.le_of_lt_succ (inside q member).2) (inside q member).1
  | @node a d b m left right _ ihLeft ihRight =>
    rw [readWithin]
    split
    · simp
    · let before := fun q : Nat × α => decide (q.1 < m)
      let low := pending.filter before
      let high := pending.filter fun q => !before q
      have loFit : ∀ q ∈ low, a ≤ q.1 ∧ q.1 < m := by
        intro q member
        simp only [low, List.mem_filter, before, decide_eq_true_eq] at member
        exact ⟨(inside q member.1).1, member.2⟩
      have hiFit : ∀ q ∈ high, m ≤ q.1 ∧ q.1 < b := by
        intro q member
        simp only [high, List.mem_filter, before, Bool.not_eq_true', decide_eq_false_iff_not] at member
        exact ⟨Nat.le_of_not_gt member.2, (inside q member.1).2⟩
      have openLeft := ihLeft low input loFit
      have reachesLeft (g : CutGroup k α) (h : g ∈ (left.readWithin low input).1) :
          (a ≤ g.cut ∧ g.cut < b) ∧ g.requests ≠ [] ∧ ∀ q ∈ g.requests, q.1 = g.cut := by
        have fact := openLeft.2 g h
        exact ⟨⟨fact.1.1, Nat.lt_of_lt_of_le fact.1.2 right.ordered⟩, fact.2⟩
      dsimp only
      split
      · exact ⟨openLeft.1, reachesLeft⟩
      · let middle := Vector.ofFn (left.total.run input.get)
        have openRight := ihRight high middle hiFit
        change ((left.readWithin low input).1 ++ (right.readWithin high middle).1).Pairwise _ ∧ _
        refine ⟨List.pairwise_append.mpr ⟨openLeft.1, openRight.1, ?_⟩, ?_⟩
        · intro one hOne two hTwo
          exact Nat.lt_of_lt_of_le (openLeft.2 one hOne).1.2 (openRight.2 two hTwo).1.1
        · intro group member
          rcases List.mem_append.mp member with onLeft | onRight
          · exact reachesLeft group onLeft
          · have fact := openRight.2 group onRight
            exact ⟨⟨Nat.le_trans left.ordered fact.1.1, fact.1.2⟩, fact.2⟩

/-- The batch has one nonempty group at each occupied cut, in increasing cut order. -/
theorem TransferIndex.readGroupedBatch_groups (tree : TransferIndex (fun _ => k) start stop depth)
    (pending : List (Nat × α)) (input : Vector Bool k) (inside : ∀ q ∈ pending, start ≤ q.1 ∧ q.1 ≤ stop) :
    let groups := (tree.readGroupedBatch pending input inside).1
    groups.Pairwise (fun a b => a.cut < b.cut) ∧
      ∀ group ∈ groups, (start ≤ group.cut ∧ group.cut ≤ stop) ∧ group.requests ≠ [] ∧
        ∀ q ∈ group.requests, q.1 = group.cut := by
  let before := fun q : Nat × α => decide (q.1 < stop)
  let low := pending.filter before
  let high := pending.filter fun q => !before q
  have loFit : ∀ q ∈ low, start ≤ q.1 ∧ q.1 < stop := by
    intro q member
    simp only [low, List.mem_filter, before, decide_eq_true_eq] at member
    exact ⟨(inside q member.1).1, member.2⟩
  have atEnd : ∀ q ∈ high, q.1 = stop := by
    intro q member
    simp only [high, List.mem_filter, before, Bool.not_eq_true', decide_eq_false_iff_not] at member
    exact Nat.le_antisymm (inside q member.1).2 (Nat.le_of_not_gt member.2)
  have interior := tree.readWithin_groups low input loFit
  have retained (g : CutGroup k α) (h : g ∈ (tree.readWithin low input).1) :
      (start ≤ g.cut ∧ g.cut ≤ stop) ∧ g.requests ≠ [] ∧ ∀ q ∈ g.requests, q.1 = g.cut := by
    have fact := interior.2 g h
    exact ⟨⟨fact.1.1, Nat.le_of_lt fact.1.2⟩, fact.2⟩
  rw [readGroupedBatch]
  split
  · exact ⟨interior.1, retained⟩
  · rename_i nonempty
    let last : CutGroup k α := ⟨stop, high, Vector.ofFn (tree.total.run input.get)⟩
    change ((tree.readWithin low input).1 ++ [last]).Pairwise _ ∧ _
    refine ⟨List.pairwise_append.mpr ⟨interior.1, List.pairwise_singleton _ _, ?_⟩, ?_⟩
    · intro one hOne two hTwo
      have := List.mem_singleton.mp hTwo
      subst two
      exact (interior.2 one hOne).1.2
    · intro group member
      rcases List.mem_append.mp member with earlier | terminal
      · exact retained group earlier
      · have := List.mem_singleton.mp terminal
        subst group
        exact ⟨⟨tree.ordered, Nat.le_refl _⟩, fun empty => nonempty (List.isEmpty_iff.mpr empty), atEnd⟩

/-- The proof-assigned fallback only concerns out-of-range cuts. -/
private def TransferIndex.referenceValue (tree : TransferIndex (fun _ => k) start stop depth) (cut : Nat)
    (input : Vector Bool k) : Vector Bool k :=
  if inside : start ≤ cut ∧ cut ≤ stop then Vector.ofFn (tree.replay cut inside.1 inside.2 input.get) else input

private theorem snapshot_get (f : Fin k → Bool) : (Vector.ofFn f).get = f :=
  funext fun i => Vector.getElem_ofFn i.isLt

private theorem snapshot_vector (v : Vector Bool k) : Vector.ofFn v.get = v := by
  ext i h
  simp [Vector.get]

private theorem TransferIndex.reference_left (left : TransferIndex (fun _ => k) a m d)
    (right : TransferIndex (fun _ => k) m b d) (cached : WitnessTransfer k k) (v : Vector Bool k)
    (cut : Nat) (lo : a ≤ cut) (hi : cut ≤ m) :
    left.referenceValue cut v = (node m left right cached).referenceValue cut v := by
  simp only [referenceValue, dif_pos (And.intro lo hi), dif_pos (And.intro lo (Nat.le_trans hi right.ordered)), replay, dif_pos hi]

private theorem TransferIndex.reference_right (left : TransferIndex (fun _ => k) a m d)
    (right : TransferIndex (fun _ => k) m b d) (cached : WitnessTransfer k k) (valid : left.Valid) (v : Vector Bool k)
    (cut : Nat) (lo : m ≤ cut) (hi : cut ≤ b) :
    right.referenceValue cut (Vector.ofFn (left.total.run v.get)) = (node m left right cached).referenceValue cut v := by
  simp only [referenceValue, dif_pos (And.intro lo hi), dif_pos (And.intro (Nat.le_trans left.ordered lo) hi), snapshot_get, replay]
  by_cases middle : cut ≤ m
  · have same : cut = m := Nat.le_antisymm middle lo
    subst cut
    simp only [dif_pos (Nat.le_refl _), replay_start, replay_total _ valid]
  · rw [dif_neg middle, replay_total _ valid]

private theorem TransferIndex.reference_end (tree : TransferIndex (fun _ => k) start stop depth)
    (valid : tree.Valid) (v : Vector Bool k) : tree.referenceValue stop v = Vector.ofFn (tree.total.run v.get) := by
  simp [referenceValue, tree.ordered, replay_total tree valid]

private theorem TransferIndex.readWithin_exact (tree : TransferIndex (fun _ => k) start stop depth)
    (valid : tree.Valid) (pending : List (Nat × α)) (v : Vector Bool k)
    (inside : ∀ q ∈ pending, start ≤ q.1 ∧ q.1 < stop) :
    ((tree.readWithin pending v).1.flatMap CutGroup.answers).Perm (pending.map fun q => (q, tree.referenceValue q.1 v)) := by
  induction tree generalizing pending v with
  | leaf a transfer =>
    rw [readWithin]
    split
    · rename_i empty
      simp [List.isEmpty_iff.mp empty]
    · apply List.Perm.of_eq
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, CutGroup.answers]
      apply List.map_congr_left
      intro ⟨cut, payload⟩ member
      obtain ⟨lo, hi⟩ := inside (cut, payload) member
      have atStart : cut = a := by simpa only [Prod.fst] using Nat.le_antisymm (Nat.le_of_lt_succ hi) lo
      subst cut
      simp [referenceValue, replay, snapshot_vector]
  | @node a d b m left right cached ihLeft ihRight =>
    rw [readWithin]
    split
    · rename_i empty
      simp [List.isEmpty_iff.mp empty]
    · let before := fun request : Nat × α => decide (request.1 < m)
      let low := pending.filter before
      let high := pending.filter fun q => !before q
      let node := TransferIndex.node m left right cached
      let read := fun q : Nat × α => (q, node.referenceValue q.1 v)
      have splitPending : (low ++ high).Perm pending := List.filter_append_perm before pending
      have inLow : ∀ q ∈ low, a ≤ q.1 ∧ q.1 < m := by
        intro q member
        simp only [low, List.mem_filter, before, decide_eq_true_eq] at member
        exact ⟨(inside q member.1).1, member.2⟩
      have inHigh : ∀ q ∈ high, m ≤ q.1 ∧ q.1 < b := by
        intro q member
        simp only [high, List.mem_filter, before, Bool.not_eq_true', decide_eq_false_iff_not] at member
        exact ⟨Nat.le_of_not_gt member.2, (inside q member.1).2⟩
      have lower : ((left.readWithin low v).1.flatMap CutGroup.answers).Perm (low.map read) := by
        refine (ihLeft valid.1 low v inLow).trans (.of_eq (List.map_congr_left ?_))
        intro q member
        have ⟨lo, hi⟩ := inLow q member
        rw [reference_left _ right cached v _ lo (Nat.le_of_lt hi)]
      change ((if high.isEmpty then left.readWithin low v else _).1.flatMap CutGroup.answers).Perm _
      split
      · rename_i empty
        have rest : low.Perm pending := by simpa [List.isEmpty_iff.mp empty] using splitPending
        exact lower.trans (rest.map read)
      · let atMiddle := Vector.ofFn (left.total.run v.get)
        have higher : ((right.readWithin high atMiddle).1.flatMap CutGroup.answers).Perm (high.map read) := by
          refine (ihRight valid.2.1 high atMiddle inHigh).trans (.of_eq (List.map_congr_left ?_))
          intro q member
          have ⟨lo, hi⟩ := inHigh q member
          rw [reference_right left right cached valid.1 v _ lo (Nat.le_of_lt hi)]
        simp only [List.flatMap_append]
        exact (lower.append higher).trans (by simpa only [List.map_append] using splitPending.map read)

private theorem TransferIndex.reference_readCut (tree : TransferIndex (fun _ => k) start stop depth)
    (valid : tree.Valid) (cut : Nat) (lo : start ≤ cut) (hi : cut ≤ stop) (input : Vector Bool k) :
    (tree.referenceValue cut input).get = (tree.readCut cut lo hi input.get).get := by
  rw [referenceValue, dif_pos ⟨lo, hi⟩, snapshot_get, readCut_exact, prefix_exact _ valid]

/-- Batch results have the same multiplicities and payloads as individual queries. -/
theorem TransferIndex.readBatch_exact (tree : TransferIndex (fun _ => k) start stop depth) (valid : tree.Valid)
    (pending : List (Nat × α)) (input : Vector Bool k) (inside : ∀ q ∈ pending, start ≤ q.1 ∧ q.1 ≤ stop) :
    (tree.readBatch pending input inside).1.Perm
      (pending.attach.map fun ⟨q, member⟩ => (q, tree.readCut q.1 (inside q member).1 (inside q member).2 input.get)) := by
  let before := fun request : Nat × α => decide (request.1 < stop)
  let low := pending.filter before
  let high := pending.filter fun q => !before q
  let spec := fun q : Nat × α => (q, tree.referenceValue q.1 input)
  have lowFit : ∀ q ∈ low, start ≤ q.1 ∧ q.1 < stop := by
    intro q member
    simp only [low, List.mem_filter, before, decide_eq_true_eq] at member
    exact ⟨(inside q member.1).1, member.2⟩
  have highFit : ∀ q ∈ high, q.1 = stop := by
    intro q member
    simp only [high, List.mem_filter, before, Bool.not_eq_true', decide_eq_false_iff_not] at member
    exact Nat.le_antisymm (inside q member.1).2 (Nat.le_of_not_gt member.2)
  have specEq : pending.map spec = pending.attach.map (fun ⟨q, member⟩ =>
      (q, tree.readCut q.1 (inside q member).1 (inside q member).2 input.get)) := by
    rw [← List.attach_map_val]
    apply List.map_congr_left
    intro ⟨q, member⟩ _
    change (q, tree.referenceValue q.1 input) =
      (q, tree.readCut q.1 (inside q member).1 (inside q member).2 input.get)
    apply congrArg (Prod.mk q)
    rw [← snapshot_vector (tree.referenceValue q.1 input), ← snapshot_vector (tree.readCut q.1 _ _ input.get),
      reference_readCut tree valid q.1 (inside q member).1 (inside q member).2]
  rw [← specEq, readBatch, readGroupedBatch]
  change ((if high.isEmpty then tree.readWithin low input else _).1.flatMap CutGroup.answers).Perm _
  have lower := tree.readWithin_exact valid low input lowFit
  have partition : (low ++ high).Perm pending := List.filter_append_perm before pending
  split
  · rename_i empty
    have rest : low.Perm pending := by simpa [List.isEmpty_iff.mp empty] using partition
    exact lower.trans (rest.map spec)
  · have upper : high.map (fun q => (q, Vector.ofFn (tree.total.run input.get))) = high.map spec := by
      apply List.map_congr_left
      intro q member
      simp [spec, highFit q member, tree.reference_end valid]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, CutGroup.answers]
    change ((tree.readWithin low input).1.flatMap CutGroup.answers ++ high.map (fun q => (q, Vector.ofFn (tree.total.run input.get)))).Perm _
    rw [upper]
    exact (lower.append_right _).trans (by simpa only [List.map_append] using partition.map spec)

/-- At each level, a nonempty interval needs a transfer only when it has requests to its right. -/
def cutApplicationBudget (requests : Nat) : (levels nodesAtLevel : Nat) → Nat
  | 0, _ => 0
  | levels+1, nodes => min nodes requests + cutApplicationBudget requests levels (2*nodes)

private theorem cutApplicationBudget_merge (levels nodes low high : Nat) :
    cutApplicationBudget low levels nodes + cutApplicationBudget high levels nodes ≤
      cutApplicationBudget (low+high) levels (2*nodes) := by
  induction levels generalizing nodes with
  | zero => simp [cutApplicationBudget]
  | succ levels ih =>
    have occupancy : min nodes low + min nodes high ≤ min (2*nodes) (low+high) := by
      exact Nat.le_min.mpr ⟨by have := Nat.min_le_left nodes low; have := Nat.min_le_left nodes high; omega,
        Nat.add_le_add (Nat.min_le_right _ _) (Nat.min_le_right _ _)⟩
    have deeper := ih (2*nodes)
    simp only [cutApplicationBudget]
    omega

theorem cutApplicationBudget_count (levels nodes requests : Nat) :
    cutApplicationBudget requests levels nodes ≤ levels*requests := by
  induction levels generalizing nodes with
  | zero => simp [cutApplicationBudget]
  | succ levels ih =>
    simpa only [cutApplicationBudget, Nat.succ_mul, Nat.add_comm (levels*requests)] using
      Nat.add_le_add (Nat.min_le_right nodes requests) (ih (2*nodes))

theorem cutApplicationBudget_tree (levels nodes requests : Nat) :
    cutApplicationBudget requests levels nodes ≤ (2^levels-1)*nodes := by
  induction levels generalizing nodes with
  | zero => simp [cutApplicationBudget]
  | succ levels ih =>
    have counts : (2^(levels+1)-1)*nodes = nodes + (2^levels-1)*(2*nodes) := by
      have positive := Nat.two_pow_pos levels
      have scale : 2^(levels+1)-1 = 1+(2^levels-1)*2 := by rw [Nat.pow_succ]; omega
      rw [scale, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    rw [cutApplicationBudget, counts]
    exact Nat.add_le_add (Nat.min_le_left nodes requests) (ih (2*nodes))

private theorem TransferIndex.readWithin_count (tree : TransferIndex (fun _ => k) start stop depth)
    (pending : List (Nat × α)) (v : Vector Bool k) :
    (tree.readWithin pending v).2 ≤ cutApplicationBudget pending.length depth 1 := by
  induction tree generalizing pending v with
  | leaf => simp [readWithin, cutApplicationBudget]; split <;> rfl
  | @node a d b m left right cached ihLeft ihRight =>
    rw [readWithin]
    split
    · exact Nat.zero_le _
    · rename_i nonempty
      let before := fun request : Nat × α => decide (request.1 < m)
      let low := pending.filter before
      let high := pending.filter fun q => !before q
      have sum : low.length + high.length = pending.length := by
        simpa only [List.length_append] using (List.filter_append_perm before pending).length_eq
      have occupied : min 1 pending.length = 1 := by
        apply Nat.min_eq_left
        have positive : pending ≠ [] := fun empty => nonempty (List.isEmpty_iff.mpr empty)
        have size : pending.length ≠ 0 := fun empty => positive (List.length_eq_zero_iff.mp empty)
        omega
      have allotment := cutApplicationBudget_merge d 1 low.length high.length
      rw [sum] at allotment
      rw [cutApplicationBudget, occupied]
      change (if high.isEmpty then left.readWithin low v else _).2 ≤ _
      split
      · have used := ihLeft low v
        omega
      · have usedLeft := ihLeft low v
        have usedRight := ihRight high (Vector.ofFn (left.total.run v.get))
        change (left.readWithin low v).2 + (right.readWithin high (Vector.ofFn (left.total.run v.get))).2 + 1 ≤ _
        omega

theorem TransferIndex.readBatch_count (tree : TransferIndex (fun _ => k) start stop depth)
    (pending : List (Nat × α)) (input : Vector Bool k) (inside : ∀ q ∈ pending, start ≤ q.1 ∧ q.1 ≤ stop) :
    let interior := pending.filter (fun q => decide (q.1 < stop))
    let terminal := pending.filter (fun q => !(decide (q.1 < stop)))
    (tree.readBatch pending input inside).2 ≤
      cutApplicationBudget interior.length depth 1 + (if terminal.isEmpty then 0 else 1) := by
  simp only [readBatch, readGroupedBatch]
  split
  · simpa only [Nat.add_zero] using tree.readWithin_count _ input
  · exact Nat.add_le_add_right (tree.readWithin_count _ input) 1

private theorem TransferIndex.start_count (tree : TransferIndex (fun _ => k) start stop depth) :
    (tree.toCut start (Nat.le_refl _) tree.ordered).2 = 0 := by
  cases tree <;> simp [toCut]

private theorem TransferIndex.end_count (tree : TransferIndex (fun _ => k) start stop depth) :
    (tree.toCut stop tree.ordered (Nat.le_refl _)).2 = 1 := by
  have strict : start < stop := by have := tree.span; have := Nat.two_pow_pos depth; omega
  cases tree <;> simp [toCut, Nat.ne_of_lt strict]

private def TransferIndex.individualCount (tree : TransferIndex (fun _ => k) start stop depth) (cut : Nat) : Nat :=
  if inside : start ≤ cut ∧ cut ≤ stop then (tree.toCut cut inside.1 inside.2).2 else 0

private theorem TransferIndex.individual_left (left : TransferIndex (fun _ => k) a m d)
    (right : TransferIndex (fun _ => k) m b d) (cached : WitnessTransfer k k) (cut : Nat) (lo : a ≤ cut) (hi : cut < m) :
    (node m left right cached).individualCount cut = left.individualCount cut := by
  have last : cut < b := Nat.lt_of_lt_of_le hi right.ordered
  simp only [individualCount, dif_pos (And.intro lo (Nat.le_of_lt hi)), dif_pos (And.intro lo (Nat.le_of_lt last)), toCut]
  by_cases first : a = cut
  · subst cut
    rw [dif_pos rfl, start_count]
  · simp only [dif_neg first, dif_neg (Nat.ne_of_gt last), dif_pos (Nat.le_of_lt hi)]

private theorem TransferIndex.individual_right (left : TransferIndex (fun _ => k) a m d)
    (right : TransferIndex (fun _ => k) m b d) (cached : WitnessTransfer k k) (cut : Nat) (lo : m ≤ cut) (hi : cut < b) :
    (node m left right cached).individualCount cut = right.individualCount cut + 1 := by
  have first : a < m := by have := left.span; have := Nat.two_pow_pos d; omega
  have strict := Nat.lt_of_lt_of_le first lo
  simp only [individualCount, dif_pos (And.intro lo (Nat.le_of_lt hi)),
    dif_pos (And.intro (Nat.le_of_lt strict) (Nat.le_of_lt hi)), toCut, dif_neg (Nat.ne_of_lt strict), dif_neg (Nat.ne_of_gt hi)]
  by_cases mid : cut ≤ m
  · have cutEq := Nat.le_antisymm mid lo
    subst cut
    rw [dif_pos (Nat.le_refl _), end_count, start_count]
  · rw [dif_neg mid]

private theorem sum_perm {a b : List Nat} (same : a.Perm b) : a.sum = b.sum := by
  induction same with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ one two => exact one.trans two

private theorem sum_partition (before : α → Bool) (all : List α) (cost : α → Nat) :
    ((all.filter before).map cost).sum + ((all.filter (fun q => !before q)).map cost).sum = (all.map cost).sum := by
  have add (a b : List Nat) : (a ++ b).sum = a.sum + b.sum := by
    induction a <;> simp [*, Nat.add_assoc]
  simpa only [List.map_append, add] using sum_perm ((List.filter_append_perm before all).map cost)

private theorem sum_add_one (all : List α) (cost : α → Nat) :
    (all.map (fun q => cost q+1)).sum = (all.map cost).sum + all.length := by
  induction all with
  | nil => rfl
  | cons q tail ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

private theorem TransferIndex.readWithin_separate (tree : TransferIndex (fun _ => k) start stop depth)
    (pending : List (Nat × α)) (v : Vector Bool k) (inside : ∀ q ∈ pending, start ≤ q.1 ∧ q.1 < stop) :
    (tree.readWithin pending v).2 ≤ (pending.map fun q => tree.individualCount q.1).sum := by
  induction tree generalizing pending v with
  | leaf => rw [readWithin]; split <;> exact Nat.zero_le _
  | @node a d b m left right cached ihLeft ihRight =>
    rw [readWithin]
    split
    · exact Nat.zero_le _
    · let before := fun q : Nat × α => decide (q.1 < m)
      let low := pending.filter before
      let high := pending.filter fun q => !before q
      have loFit : ∀ q ∈ low, a ≤ q.1 ∧ q.1 < m := by
        intro q member
        simp only [low, List.mem_filter, before, decide_eq_true_eq] at member
        exact ⟨(inside q member.1).1, member.2⟩
      have hiFit : ∀ q ∈ high, m ≤ q.1 ∧ q.1 < b := by
        intro q member
        simp only [high, List.mem_filter, before, Bool.not_eq_true', decide_eq_false_iff_not] at member
        exact ⟨Nat.le_of_not_gt member.2, (inside q member.1).2⟩
      have lowCounts : low.map (fun q => (node m left right cached).individualCount q.1) =
          low.map (fun q => left.individualCount q.1) := List.map_congr_left fun q member =>
        individual_left left right cached q.1 (loFit q member).1 (loFit q member).2
      have highCounts : high.map (fun q => (node m left right cached).individualCount q.1) =
          high.map (fun q => right.individualCount q.1+1) := List.map_congr_left fun q member =>
        individual_right left right cached q.1 (hiFit q member).1 (hiFit q member).2
      have total := sum_partition before pending (fun q => (node m left right cached).individualCount q.1)
      change ((low.map _).sum + (high.map _).sum) = _ at total
      rw [lowCounts, highCounts, sum_add_one] at total
      have leftWork := ihLeft low v loFit
      change (if high.isEmpty then left.readWithin low v else _).2 ≤ _
      split
      · omega
      · rename_i occupied
        have nonzero : high.length ≠ 0 := fun empty => occupied (List.isEmpty_iff.mpr (List.length_eq_zero_iff.mp empty))
        have rightWork := ihRight high (Vector.ofFn (left.total.run v.get)) hiFit
        change (left.readWithin low v).2 + (right.readWithin high (Vector.ofFn (left.total.run v.get))).2 + 1 ≤ _
        omega

/-- Sharing never increases the number of matrix applications over independent cut reads. -/
theorem TransferIndex.readBatch_separate (tree : TransferIndex (fun _ => k) start stop depth)
    (pending : List (Nat × α)) (input : Vector Bool k) (inside : ∀ q ∈ pending, start ≤ q.1 ∧ q.1 ≤ stop) :
    (tree.readBatch pending input inside).2 ≤
      (pending.attach.map fun ⟨q, member⟩ => (tree.readCutCounted q.1 (inside q member).1 (inside q member).2 input.get).2).sum := by
  let before := fun q : Nat × α => decide (q.1 < stop)
  let low := pending.filter before
  let high := pending.filter fun q => !before q
  have loFit : ∀ q ∈ low, start ≤ q.1 ∧ q.1 < stop := by
    intro q member
    simp only [low, List.mem_filter, before, decide_eq_true_eq] at member
    exact ⟨(inside q member.1).1, member.2⟩
  have highCounts : high.map (fun q => tree.individualCount q.1) = high.map (fun _ => 0+1) := by
    apply List.map_congr_left
    intro ⟨cut, payload⟩ member
    simp only [high, List.mem_filter, before, Bool.not_eq_true', decide_eq_false_iff_not] at member
    have atEnd : cut = stop := Nat.le_antisymm (inside (cut,payload) member.1).2 (Nat.le_of_not_gt member.2)
    subst cut
    simp [individualCount, tree.ordered, end_count]
  have counts := sum_partition before pending (fun q => tree.individualCount q.1)
  change ((low.map _).sum + (high.map _).sum) = _ at counts
  rw [highCounts, sum_add_one] at counts
  have counted : pending.map (fun q => tree.individualCount q.1) =
      pending.attach.map fun ⟨q, member⟩ => (tree.readCutCounted q.1 (inside q member).1 (inside q member).2 input.get).2 := by
    rw [← List.attach_map_val]
    apply List.map_congr_left
    intro ⟨q, member⟩ _
    simp only [individualCount, dif_pos (inside q member), readCut_count]
  rw [← counted, readBatch, readGroupedBatch]
  have lower := tree.readWithin_separate low input loFit
  change (if high.isEmpty then tree.readWithin low input else _).2 ≤ _
  split
  · omega
  · rename_i occupied
    have nonzero : high.length ≠ 0 := fun empty => occupied (List.isEmpty_iff.mpr (List.length_eq_zero_iff.mp empty))
    change (tree.readWithin low input).2+1 ≤ _
    omega

end CVLab.HighLifeRowBlocks.Clause
