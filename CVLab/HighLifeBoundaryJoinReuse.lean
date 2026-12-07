import CVLab.HighLifeBoundaryJoinOptimal

namespace CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles
namespace JoinPlan

variable {k n m offset : Nat} {base : ClosedView k} {classify : Fin k → Nat}

/-- A local replacement preserves every ordinal edge. Kept joins preserve their
split and apply the replacement recursively on either side. -/
inductive Reuses : {n : Nat} → JoinPlan base n → JoinPlan base n → Prop where
  | unchanged {n : Nat} (plan : JoinPlan base n) : Reuses plan plan
  | cached {n : Nat} (plan : JoinPlan base n) (block : OccurrenceBlock base n)
      (same : ∀ i, plan.ports.edge i = block.ports.edge i) : Reuses plan (.leaf block)
  | join {n m : Nat} {left nextLeft : JoinPlan base n} {right nextRight : JoinPlan base m} :
      Reuses left nextLeft → Reuses right nextRight → Reuses (left.join right) (nextLeft.join nextRight)

variable {original reduced : JoinPlan base n}

theorem Reuses.edges (reuse : Reuses original reduced) (i : Fin n) :
    original.ports.edge i = reduced.ports.edge i := by
  induction reuse with
  | unchanged => rfl
  | cached _ _ same => exact same i
  | join _ _ ihLeft ihRight =>
    induction i using Fin.addCases with
    | left j => simpa only [ports,OccurrencePorts.append_edge_left] using ihLeft j
    | right j => simpa only [ports,OccurrencePorts.append_edge_right] using ihRight j

theorem Reuses.paths (reuse : Reuses original reduced) (stays : base.PreservesClasses classify)
    (first second : BridgeMemo base) (i j : Fin n) :
    (original.compile stays first).block.closure.reaches i j =
      (reduced.compile stays second).block.closure.reaches i j := by
  apply OccurrenceBlock.sameReader rfl _ i j
  intro t
  rw [(original.compile stays first).samePorts,(reduced.compile stays second).samePorts]
  exact reuse.edges t

private theorem Reuses.bridgeKeys_eq {left nextLeft : JoinPlan base n} {right nextRight : JoinPlan base m}
    (before : Reuses left nextLeft) (after : Reuses right nextRight) (classify : Fin k → Nat) :
    bridgeKeys classify left.ports right.ports = bridgeKeys classify nextLeft.ports nextRight.ports := by
  simp only [bridgeKeys,OccurrencePorts.productProbeKeys_congr classify before.edges after.edges,
    OccurrencePorts.productProbeKeys_congr classify after.edges before.edges]

theorem Reuses.probes_subset (reuse : Reuses original reduced) (classify : Fin k → Nat) (key : Edge k)
    (member : key ∈ reduced.probeKeys classify) : key ∈ original.probeKeys classify := by
  induction reuse with
  | unchanged => exact member
  | cached => simp [probeKeys] at member
  | join before after ihLeft ihRight =>
    simp only [probeKeys,List.mem_append,before.bridgeKeys_eq after classify] at member ⊢
    rcases member with (fromLeft | fromRight) | crossing
    · exact .inl (.inl (ihLeft fromLeft))
    · exact .inl (.inr (ihRight fromRight))
    · exact .inr crossing

theorem Reuses.matrix_le (reuse : Reuses original reduced) (classify : Fin k → Nat) :
    reduced.matrixBits classify ≤ original.matrixBits classify := by
  induction reuse with
  | unchanged => exact Nat.le_refl _
  | cached => exact Nat.zero_le _
  | join before after ihLeft ihRight =>
    simp only [matrixBits,before.bridgeKeys_eq after classify]
    exact Nat.add_le_add_right (Nat.add_le_add ihLeft ihRight) _

theorem Reuses.joins_le (reuse : Reuses original reduced) : reduced.joins ≤ original.joins := by
  induction reuse with
  | unchanged => exact Nat.le_refl _
  | cached => exact Nat.zero_le _
  | join _ _ ihLeft ihRight =>
    exact Nat.add_le_add_right (Nat.add_le_add ihLeft ihRight) _

/-- Exact read savings for an arbitrary replacement certificate. A key removed
at one join can still be requested elsewhere in the reduced plan. -/
theorem Reuses.compile_reads_saved (reuse : Reuses original reduced) (stays : base.PreservesClasses classify)
    (memo : BridgeMemo base) :
    (original.compile stays memo).work.baseReads = (reduced.compile stays memo).work.baseReads +
      ((memo.coldKeys (original.probeKeys classify)).filter fun key =>
        !(Std.TreeSet.ofList (reduced.probeKeys classify)).contains key).length := by
  simp only [compile_reads,forecastReads_eq]
  exact memo.forecastReads_subset _ _ fun key => reuse.probes_subset classify key

/-- An aligned plan can look up its subtrees by original ordinal rather than by
physical endpoints, which may repeat. -/
structure Aligned (base : ClosedView k) (whole : Unit → List (Edge k)) (offset count : Nat) where
  plan : JoinPlan base count
  order : ∀ i, (whole ())[offset+i.val]? = some (plan.ports.edge i)

@[inline] def Aligned.ofBlock {whole : Unit → List (Edge k)} (block : AlignedBlock base (whole ()) offset n) :
    Aligned base whole offset n := ⟨.leaf block.block,block.order⟩

@[inline] def Aligned.stitch {whole : Unit → List (Edge k)} (left : Aligned base whole offset n)
    (right : Aligned base whole (offset+n) m) : Aligned base whole offset (n+m) :=
  ⟨left.plan.join right.plan,fun i => by
    induction i using Fin.addCases with
    | left j => simpa only [ports,OccurrencePorts.append_edge_left] using left.order j
    | right j =>
      simp only [ports,OccurrencePorts.append_edge_right]
      change (whole ())[offset+(n+j.val)]? = _
      simpa only [Nat.add_assoc] using right.order j⟩

structure Pruned (plan : JoinPlan base n) where
  reduced : JoinPlan base n
  visits : Nat
  hits : Nat
  certified : Reuses plan reduced
  accounting : visits = reduced.joins+hits
  bounded : visits ≤ plan.joins

/-- Take an exact cache hit before descending. A hit replaces an entire
subtree, and losing branches never run a bridge or a base query. -/
def reuseCached {whole : Unit → List (Edge k)} (cache : WindowJoinCache base (whole ())) :
    {n : Nat} → (plan : JoinPlan base n) → (offset : Nat) →
    (∀ i, (whole ())[offset+i.val]? = some (plan.ports.edge i)) → Pruned plan
  | _, .leaf block, _, _ => ⟨.leaf block,0,0,.unchanged _,rfl,Nat.le_refl _⟩
  | _, .join (n := n) (m := m) left right, offset, order =>
    match cache.lookup offset (n+m) with
    | some block =>
      ⟨.leaf block.block,1,1,.cached _ _ (fun i => Option.some.inj ((order i).symm.trans (block.order i))),
        rfl,by simp [joins]⟩
    | none =>
      let first := reuseCached cache left offset (by
        intro i
        simpa only [ports,OccurrencePorts.append_edge_left] using order (i.castAdd _))
      let last := reuseCached cache right (offset+n) (by
        intro i
        have source := order (i.natAdd n)
        rw [ports,OccurrencePorts.append_edge_right] at source
        change (whole ())[offset+(n+i.val)]? = _ at source
        simpa only [Nat.add_assoc] using source)
      ⟨first.reduced.join last.reduced,first.visits+last.visits+1,first.hits+last.hits,
        .join first.certified last.certified,by
          simp only [joins,first.accounting,last.accounting]
          omega,by
          exact Nat.add_le_add_right (Nat.add_le_add first.bounded last.bounded) _⟩
termination_by _ plan => sizeOf plan
decreasing_by all_goals simp_wf; omega

def Aligned.reuseCached {whole : Unit → List (Edge k)} (plan : Aligned base whole offset n)
    (cache : WindowJoinCache base (whole ())) : Pruned plan.plan :=
  JoinPlan.reuseCached cache plan.plan offset plan.order

theorem Pruned.compile_bounds (pruned : Pruned original) (stays : base.PreservesClasses classify)
    (memo : BridgeMemo base) :
    let fresh := original.compile stays memo
    let reused := pruned.reduced.compile stays memo
    reused.work.joins ≤ fresh.work.joins ∧ reused.work.baseReads ≤ fresh.work.baseReads ∧
      reused.work.bridgeBits ≤ fresh.work.bridgeBits := by
  dsimp only
  rw [(original.compile stays memo).joins_exact,(pruned.reduced.compile stays memo).joins_exact,
    (original.compile stays memo).bits_exact,(pruned.reduced.compile stays memo).bits_exact]
  have reads := pruned.certified.compile_reads_saved stays memo
  exact ⟨pruned.certified.joins_le,by omega,pruned.certified.matrix_le classify⟩

end JoinPlan
end CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles
