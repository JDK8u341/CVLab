import CVLab.HighLifeBoundaryBridgeCost
import CVLab.HighLifeBoundaryIntervalForest

namespace CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles

variable {k n m q : Nat} {base : ClosedView k} {classify : Fin k → Nat}

/-- A binary composition of already compiled leaves. Each leaf's ordinal width
is preserved by the type of the plan. -/
inductive JoinPlan (base : ClosedView k) : Nat → Type where
  | leaf {n : Nat} : OccurrenceBlock base n → JoinPlan base n
  | join {n m : Nat} : JoinPlan base n → JoinPlan base m → JoinPlan base (n+m)

namespace JoinPlan

def ports : {n : Nat} → JoinPlan base n → OccurrencePorts k n
  | _, .leaf block => block.ports
  | _, .join left right => left.ports.append right.ports

def joins : {n : Nat} → JoinPlan base n → Nat
  | _, .leaf _ => 0
  | _, .join left right => left.joins+right.joins+1

private def bridgeKeys (classify : Fin k → Nat) (left : OccurrencePorts k n) (right : OccurrencePorts k m) :
    List (Edge k) :=
  left.productProbeKeys classify right ++ right.productProbeKeys classify left

/-- The key-list specification records request order, including multiplicity.
Executable forecasting uses the streaming set collector below. -/
def probeKeys (classify : Fin k → Nat) : {n : Nat} → JoinPlan base n → List (Edge k)
  | _, .leaf _ => []
  | _, .join left right =>
    (left.probeKeys classify ++ right.probeKeys classify) ++ bridgeKeys classify left.ports right.ports

/-- Matrix size specification, using the true directional keys at each join.
Evaluating this specification can call the base reader. -/
def matrixBits (classify : Fin k → Nat) : {n : Nat} → JoinPlan base n → Nat
  | _, .leaf _ => 0
  | _, .join left right =>
    let groups := (bridgeKeys classify left.ports right.ports).countP (fun key => base.reaches key.1 key.2)
    left.matrixBits classify+right.matrixBits classify+groups*groups

private structure KeyCollection (plan : JoinPlan base n) (classify : Fin k → Nat)
    (initial : Std.TreeSet (Edge k)) where
  ports : OccurrencePorts k n
  keys : Std.TreeSet (Edge k)
  samePorts : ports = plan.ports
  membership : ∀ key, key ∈ keys ↔ key ∈ initial ∨ key ∈ plan.probeKeys classify

private def collect (classify : Fin k → Nat) :
    {n : Nat} → (plan : JoinPlan base n) → (initial : Std.TreeSet (Edge k)) → KeyCollection plan classify initial
  | _, .leaf block, initial => ⟨block.ports,initial,rfl,fun _ => by simp [probeKeys]⟩
  | _, .join left right, initial =>
    let before := collect classify left initial
    let after := collect classify right before.keys
    let crossing := bridgeKeys classify before.ports after.ports
    ⟨before.ports.append after.ports,after.keys.insertMany crossing,
      by rw [before.samePorts,after.samePorts]; rfl,
      fun key => by
        simp only [Std.TreeSet.mem_insertMany_list,List.contains_iff_mem,after.membership,before.membership,
          probeKeys,List.mem_append,crossing,before.samePorts,after.samePorts,or_assoc]⟩

/-- Collect distinct physical requests without compiling any new bridge
or evaluating the base reader. -/
def footprint (plan : JoinPlan base n) (classify : Fin k → Nat) : Std.TreeSet (Edge k) :=
  (collect classify plan ∅).keys

theorem mem_footprint (plan : JoinPlan base n) (classify : Fin k → Nat) (key : Edge k) :
    key ∈ plan.footprint classify ↔ key ∈ plan.probeKeys classify := by
  simpa only [footprint,Std.TreeSet.not_mem_emptyc,false_or] using (collect classify plan ∅).membership key

/-- Count the distinct missing keys from the input memo before running the plan. -/
def forecastReads (plan : JoinPlan base n) (classify : Fin k → Nat) (memo : BridgeMemo base) : Nat :=
  (plan.footprint classify).toList.countP fun key => !(memo.contains key)

theorem forecastReads_eq (plan : JoinPlan base n) (classify : Fin k → Nat) (memo : BridgeMemo base) :
    plan.forecastReads classify memo = memo.forecastReads (plan.probeKeys classify) := by
  have distinct : (plan.footprint classify).toList.Nodup :=
    Std.TreeSet.distinct_toList.imp (fun different equal => different (Std.compare_eq_iff_eq.mpr equal))
  rw [forecastReads,← memo.forecastReads_nodup _ distinct]
  exact memo.forecastReads_congr _ _ (fun key => Std.TreeSet.mem_toList.trans (plan.mem_footprint classify key))

structure Compile (plan : JoinPlan base n) (classify : Fin k → Nat) (memo : BridgeMemo base) where
  block : OccurrenceBlock base n
  next : BridgeMemo base
  work : ForestWork
  samePorts : block.ports = plan.ports
  joins_exact : work.joins = plan.joins
  bits_exact : work.bridgeBits = plan.matrixBits classify
  fresh : memo.FreshReads (plan.probeKeys classify) work.baseReads
  membership : ∀ key, next.contains key = true ↔ memo.contains key = true ∨ key ∈ plan.probeKeys classify

/-- Execute a fixed composition, retaining one monotone physical cache through all joins. -/
def compile (stays : base.PreservesClasses classify) :
    {n : Nat} → (plan : JoinPlan base n) → (memo : BridgeMemo base) → plan.Compile classify memo
  | _, .leaf block, memo =>
    ⟨block,memo,{},rfl,rfl,rfl,⟨[],by simp,rfl,fun _ => by simp [probeKeys]⟩,fun _ => by simp [probeKeys]⟩
  | _, .join left right, memo =>
    let first := compile stays left memo
    let last := compile stays right first.next
    let joined := first.block.join last.block stays last.next
    have children (key : Edge k) :
        last.next.contains key = true ↔ memo.contains key = true ∨
          key ∈ left.probeKeys classify ++ right.probeKeys classify := by
      rw [last.membership,first.membership,List.mem_append,or_assoc]
    ⟨joined.block,joined.scan.next,
      ⟨first.work.joins+last.work.joins+1,first.work.baseReads+last.work.baseReads+joined.scan.reads,
        first.work.bridgeBits+last.work.bridgeBits+joined.linkBits⟩,
      by rw [joined.portOrder,first.samePorts,last.samePorts]; rfl,
      by simp only [joins,first.joins_exact,last.joins_exact],
      by
        have groups : joined.scan.bridges.groups.length =
            (bridgeKeys classify left.ports right.ports).countP (fun key => base.reaches key.1 key.2) := by
          simpa only [bridgeKeys,first.samePorts,last.samePorts] using
            first.block.ports.scanProducts_groups_length last.block.ports stays last.next
        have bits : joined.linkBits = joined.scan.bridges.groups.length * joined.scan.bridges.groups.length := rfl
        simp only [matrixBits,first.bits_exact,last.bits_exact,bits,groups],
      by
        have freshChildren := first.fresh.append last.fresh first.membership
        have fresh := freshChildren.append joined.scan.fresh children
        simpa only [probeKeys,bridgeKeys,first.samePorts,last.samePorts] using fresh,
      fun key => by
        rw [joined.scan.membership,children]
        simp only [probeKeys,bridgeKeys,List.mem_append,first.samePorts,last.samePorts,or_assoc]⟩

theorem compile_reads (plan : JoinPlan base n) (stays : base.PreservesClasses classify) (memo : BridgeMemo base) :
    (plan.compile stays memo).work.baseReads = plan.forecastReads classify memo :=
  (SourceMemo.freshReads_eq_forecast (plan.compile stays memo).fresh).trans
    (plan.forecastReads_eq classify memo).symm

theorem compile_bits_eq_of_memos (plan : JoinPlan base n) (stays : base.PreservesClasses classify)
    (first second : BridgeMemo base) :
    (plan.compile stays first).work.bridgeBits = (plan.compile stays second).work.bridgeBits :=
  (plan.compile stays first).bits_exact.trans (plan.compile stays second).bits_exact.symm

/-- Only the physical endpoint lists are needed to decide whether two leaf slots
can request a given ordered key. -/
structure LeafPorts (k : Nat) where
  starts : List (Fin k)
  ends : List (Fin k)

def leafPorts : {n : Nat} → JoinPlan base n → List (LeafPorts k)
  | _, .leaf block => [⟨block.ports.startPorts,block.ports.endPorts⟩]
  | _, .join left right => left.leafPorts ++ right.leafPorts

private def LeafPorts.crosses (left right : LeafPorts k) (classify : Fin k → Nat) (key : Edge k) : Prop :=
  (key.1 ∈ left.ends ∧ key.2 ∈ right.starts ∨ key.1 ∈ right.ends ∧ key.2 ∈ left.starts) ∧
    classify key.1 = classify key.2

private theorem mem_start_leaf (plan : JoinPlan base n) (x : Fin k) :
    x ∈ plan.ports.startPorts ↔ ∃ leaf ∈ plan.leafPorts, x ∈ leaf.starts := by
  induction plan with
  | leaf block => simp [ports,leafPorts]
  | join left right ihLeft ihRight =>
    simp only [ports,leafPorts,OccurrencePorts.mem_append_startPorts,ihLeft,ihRight,List.mem_append]
    constructor
    · rintro (⟨leaf,member,used⟩ | ⟨leaf,member,used⟩)
      · exact ⟨leaf,.inl member,used⟩
      · exact ⟨leaf,.inr member,used⟩
    · rintro ⟨leaf,(member | member),used⟩
      · exact .inl ⟨leaf,member,used⟩
      · exact .inr ⟨leaf,member,used⟩

private theorem mem_end_leaf (plan : JoinPlan base n) (x : Fin k) :
    x ∈ plan.ports.endPorts ↔ ∃ leaf ∈ plan.leafPorts, x ∈ leaf.ends := by
  induction plan with
  | leaf block => simp [ports,leafPorts]
  | join left right ihLeft ihRight =>
    simp only [ports,leafPorts,OccurrencePorts.mem_append_endPorts,ihLeft,ihRight,List.mem_append]
    constructor
    · rintro (⟨leaf,member,used⟩ | ⟨leaf,member,used⟩)
      · exact ⟨leaf,.inl member,used⟩
      · exact ⟨leaf,.inr member,used⟩
    · rintro ⟨leaf,(member | member),used⟩
      · exact .inl ⟨leaf,member,used⟩
      · exact .inr ⟨leaf,member,used⟩

private theorem mem_bridgeKeys_iff (left : JoinPlan base n) (right : JoinPlan base m) (key : Edge k) :
    key ∈ bridgeKeys classify left.ports right.ports ↔
      ∃ a ∈ left.leafPorts, ∃ b ∈ right.leafPorts, a.crosses b classify key := by
  rcases key with ⟨x,y⟩
  simp only [bridgeKeys,List.mem_append,OccurrencePorts.mem_productProbeKeys,mem_start_leaf,mem_end_leaf,
    LeafPorts.crosses]
  constructor
  · rintro (⟨⟨a,ha,source⟩,⟨b,hb,target⟩,same⟩ | ⟨⟨b,hb,source⟩,⟨a,ha,target⟩,same⟩)
    · exact ⟨a,ha,b,hb,.inl ⟨source,target⟩,same⟩
    · exact ⟨a,ha,b,hb,.inr ⟨source,target⟩,same⟩
  · rintro ⟨a,ha,b,hb,(⟨source,target⟩ | ⟨source,target⟩),same⟩
    · exact .inl ⟨⟨a,ha,source⟩,⟨b,hb,target⟩,same⟩
    · exact .inr ⟨⟨b,hb,source⟩,⟨a,ha,target⟩,same⟩

private theorem not_mem_probeKeys_iff (plan : JoinPlan base n) (classify : Fin k → Nat) (key : Edge k) :
    key ∉ plan.probeKeys classify ↔ plan.leafPorts.Pairwise (fun a b => ¬ a.crosses b classify key) := by
  induction plan with
  | leaf block => simp [probeKeys,leafPorts]
  | join left right ihLeft ihRight =>
    simp only [probeKeys,List.mem_append,not_or,ihLeft,ihRight,leafPorts,List.pairwise_append,
      mem_bridgeKeys_iff,not_exists,not_and,and_assoc]

/-- The requested key set depends only on the leaf slots. Each candidate comes
from endpoint observations in two different slots, at their first common join. -/
theorem probeKeys_congr {first : JoinPlan base n} {second : JoinPlan base m}
    (same : first.leafPorts = second.leafPorts) (classify : Fin k → Nat) (key : Edge k) :
    key ∈ first.probeKeys classify ↔ key ∈ second.probeKeys classify := by
  classical
  have absent : key ∉ first.probeKeys classify ↔ key ∉ second.probeKeys classify := by
    rw [not_mem_probeKeys_iff,not_mem_probeKeys_iff,same]
  exact ⟨fun seen => Classical.byContradiction fun missing => (absent.mpr missing) seen,
    fun seen => Classical.byContradiction fun missing => (absent.mp missing) seen⟩

theorem compile_reads_congr {first : JoinPlan base n} {second : JoinPlan base m}
    (same : first.leafPorts = second.leafPorts) (stays : base.PreservesClasses classify) (memo : BridgeMemo base) :
    (first.compile stays memo).work.baseReads = (second.compile stays memo).work.baseReads := by
  simp only [compile_reads,forecastReads_eq]
  exact memo.forecastReads_congr _ _ (probeKeys_congr same classify)

theorem compile_membership_congr {first : JoinPlan base n} {second : JoinPlan base m}
    (same : first.leafPorts = second.leafPorts) (stays : base.PreservesClasses classify) (memo : BridgeMemo base)
    (key : Edge k) :
    (first.compile stays memo).next.contains key = (second.compile stays memo).next.contains key := by
  apply Bool.eq_iff_iff.mpr
  rw [(first.compile stays memo).membership,(second.compile stays memo).membership,probeKeys_congr same classify]

theorem reassociate_reads (a : JoinPlan base n) (b : JoinPlan base m) (c : JoinPlan base q)
    (stays : base.PreservesClasses classify) (memo : BridgeMemo base) :
    (((a.join b).join c).compile stays memo).work.baseReads =
      ((a.join (b.join c)).compile stays memo).work.baseReads :=
  compile_reads_congr (by simp only [leafPorts,List.append_assoc]) stays memo

theorem reassociate_paths (a : JoinPlan base n) (b : JoinPlan base m) (c : JoinPlan base q)
    (stays : base.PreservesClasses classify) (memo : BridgeMemo base) (i j : Fin (n+m+q)) :
    (((a.join b).join c).compile stays memo).block.closure.reaches i j =
      ((a.join (b.join c)).compile stays memo).block.closure.reaches
        (i.cast (Nat.add_assoc n m q)) (j.cast (Nat.add_assoc n m q)) := by
  apply OccurrenceBlock.sameReader (Nat.add_assoc n m q) _ i j
  intro t
  rw [(((a.join b).join c).compile stays memo).samePorts,((a.join (b.join c)).compile stays memo).samePorts]
  exact a.ports.append_edge_assoc b.ports c.ports t

end JoinPlan
end CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles
