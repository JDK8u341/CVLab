import CVLab.HighLifeBridgeProducts
import Std.Data.TreeMap.Lemmas

namespace CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles

open CVLab.FiniteReachability

variable {k m : Nat}

/-- A classification is safe for skipping only if every base path stays in one class. -/
def ClosedView.PreservesClasses (base : ClosedView k) (classify : Fin k → Nat) : Prop :=
  ∀ i j, base.reaches i j = true → classify i = classify j

@[inline] private def entriesOf {α β : Type} [Ord α] (table : Std.TreeMap α (List β)) (key : α) : List β :=
  (table[key]?).getD []

/-- Buckets store permanent occurrence numbers, so appending never renumbers the old lists. -/
private structure OrdinalBuckets {α : Type} [Ord α] {m : Nat} (tag : Fin m → α) where
  table : Std.TreeMap α (List Nat)
  active : ∀ key, key ∈ table ↔ ∃ i, tag i = key
  exact : ∀ key j, j ∈ entriesOf table key ↔ ∃ i, i.val = j ∧ tag i = key
  ordered : ∀ key, (entriesOf table key).Pairwise (fun a b => b < a)

@[inline] private def OrdinalBuckets.empty {α : Type} [Ord α] [Std.TransOrd α] (tag : Fin 0 → α) : OrdinalBuckets tag where
  table := ∅
  active := by
    intro key
    simp only [Std.TreeMap.not_mem_emptyc,false_iff]
    rintro ⟨i,_⟩
    exact Fin.elim0 i
  exact := by
    intro key j
    simp only [entriesOf,Std.TreeMap.getElem?_emptyc,Option.getD_none,List.not_mem_nil,false_iff]
    rintro ⟨i,_⟩
    exact Fin.elim0 i
  ordered := by intro key; simp [entriesOf]

private theorem entriesOf_insert {α β : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] [DecidableEq α]
    (table : Std.TreeMap α (List β)) (key new : α) (j : β) :
    entriesOf (table.insert new (j :: entriesOf table new)) key =
      if new = key then j :: entriesOf table key else entriesOf table key := by
  by_cases same : new = key
  · subst new
    simp [entriesOf]
  · simp [entriesOf,Std.TreeMap.getElem?_insert,Std.compare_eq_iff_eq,same]

@[inline] private def OrdinalBuckets.extend {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] [DecidableEq α]
    {tag : Fin m → α} (old : OrdinalBuckets tag) (next : Fin (m+1) → α) (prior : ∀ i, next i.castSucc = tag i) : OrdinalBuckets next where
  table := old.table.insert (next (Fin.last m)) (m :: entriesOf old.table (next (Fin.last m)))
  active := by
    intro key
    rw [Std.TreeMap.mem_insert,old.active,Std.compare_eq_iff_eq]
    constructor
    · rintro (same | ⟨i,same⟩)
      · exact ⟨Fin.last m,same⟩
      · exact ⟨i.castSucc,(prior i).trans same⟩
    · rintro ⟨i,same⟩
      induction i using Fin.lastCases with
      | last => exact .inl same
      | cast i => exact .inr ⟨i,(prior i).symm.trans same⟩
  exact := by
    intro key j
    rw [entriesOf_insert]
    have membership : j ∈ (if next (Fin.last m) = key then m :: entriesOf old.table key
        else entriesOf old.table key) ↔
        j ∈ entriesOf old.table key ∨ (j = m ∧ next (Fin.last m) = key) := by
      by_cases same : next (Fin.last m) = key <;> simp [same,eq_comm,or_comm]
    rw [membership,old.exact]
    constructor
    · rintro (⟨i,num,belongs⟩ | ⟨rfl,belongs⟩)
      · exact ⟨i.castSucc,num,(prior i).trans belongs⟩
      · exact ⟨Fin.last _,rfl,belongs⟩
    · rintro ⟨i,num,belongs⟩
      induction i using Fin.lastCases with
      | last => exact .inr ⟨num.symm,belongs⟩
      | cast i => exact .inl ⟨i,num,(prior i).symm.trans belongs⟩
  ordered := by
    intro key
    rw [entriesOf_insert]
    split
    · apply List.pairwise_cons.mpr
      refine ⟨?_,old.ordered key⟩
      intro j found
      obtain ⟨i,rfl,_⟩ := (old.exact key j).mp found
      exact i.isLt
    · exact old.ordered key

@[inline] private def OrdinalBuckets.indices {α : Type} [Ord α] {tag : Fin m → α} (buckets : OrdinalBuckets tag) (key : α) :
    List (Fin m) :=
  (entriesOf buckets.table key).pmap (fun j h => ⟨j,h⟩) (fun j found => by
    obtain ⟨i,rfl,_⟩ := (buckets.exact key j).mp found
    exact i.isLt)

private theorem OrdinalBuckets.indices_values {α : Type} [Ord α] {tag : Fin m → α}
    (buckets : OrdinalBuckets tag) (key : α) :
    (buckets.indices key).map Fin.val = entriesOf buckets.table key := by
  simp [indices,List.map_pmap,List.pmap_eq_map]

private theorem OrdinalBuckets.mem_indices {α : Type} [Ord α] {tag : Fin m → α} (buckets : OrdinalBuckets tag)
    (key : α) (i : Fin m) : i ∈ buckets.indices key ↔ tag i = key := by
  unfold indices
  rw [List.mem_pmap]
  constructor
  · rintro ⟨j,found,same⟩
    obtain ⟨idx,num,belongs⟩ := (buckets.exact key j).mp found
    have ident : idx = i := Fin.ext (num.trans (congrArg Fin.val same))
    exact ident ▸ belongs
  · intro belongs
    exact ⟨i.val,(buckets.exact key i.val).mpr ⟨i,rfl,belongs⟩,rfl⟩

private theorem OrdinalBuckets.indices_ordered {α : Type} [Ord α] {tag : Fin m → α} (buckets : OrdinalBuckets tag)
    (key : α) : (buckets.indices key).Pairwise (fun a b => b.val < a.val) := by
  unfold indices
  rw [List.pairwise_pmap]
  exact (buckets.ordered key).imp (fun lt _ _ => lt)

private theorem OrdinalBuckets.indices_length_le {α : Type} [Ord α] {tag : Fin m → α} (buckets : OrdinalBuckets tag)
    (key : α) : (buckets.indices key).length ≤ m := by
  have nodup : (buckets.indices key).Nodup := (buckets.indices_ordered key).imp fun lt equal => by
    cases equal
    exact Nat.lt_irrefl _ lt
  simpa using nodup_length_of_subset (buckets.indices key) (List.finRange m) nodup
    (fun i _ => mem_finRange i)

/-- The persistent directories preserve all source and target occurrences. -/
structure ClassDirectory (base : ClosedView k) (classify : Fin k → Nat) (m : Nat) where
  index : Index k m
  private base_eq : index.base = base
  private starts : OrdinalBuckets (fun i => classify (index.edges.get i).1)
  private ends : OrdinalBuckets (fun i => classify (index.edges.get i).2)
  private physicalStarts : OrdinalBuckets (fun i => (index.edges.get i).1)
  private physicalEnds : OrdinalBuckets (fun i => (index.edges.get i).2)

variable {base : ClosedView k} {classify : Fin k → Nat}

def ClassDirectory.empty (base : ClosedView k) (classify : Fin k → Nat) : ClassDirectory base classify 0 :=
  ⟨compile base [],rfl,OrdinalBuckets.empty _,OrdinalBuckets.empty _,OrdinalBuckets.empty _,OrdinalBuckets.empty _⟩

def ClassDirectory.incomingCandidates (p : ClassDirectory base classify m) (edge : Edge k) : List (Fin m) :=
  p.ends.indices (classify edge.1)

def ClassDirectory.outgoingCandidates (p : ClassDirectory base classify m) (edge : Edge k) : List (Fin m) :=
  p.starts.indices (classify edge.2)

theorem ClassDirectory.mem_incomingCandidates (p : ClassDirectory base classify m) (edge : Edge k) (i : Fin m) :
    i ∈ p.incomingCandidates edge ↔ classify (p.index.edges.get i).2 = classify edge.1 :=
  p.ends.mem_indices _ i

theorem ClassDirectory.mem_outgoingCandidates (p : ClassDirectory base classify m) (edge : Edge k) (i : Fin m) :
    i ∈ p.outgoingCandidates edge ↔ classify (p.index.edges.get i).1 = classify edge.2 :=
  p.starts.mem_indices _ i

theorem ClassDirectory.incomingCandidates_ordered (p : ClassDirectory base classify m) (edge : Edge k) :
    (p.incomingCandidates edge).Pairwise (fun a b => b.val < a.val) :=
  p.ends.indices_ordered _

theorem ClassDirectory.outgoingCandidates_ordered (p : ClassDirectory base classify m) (edge : Edge k) :
    (p.outgoingCandidates edge).Pairwise (fun a b => b.val < a.val) :=
  p.starts.indices_ordered _

def ClassDirectory.skipIncoming (p : ClassDirectory base classify m) (edge : Edge k) : Bool :=
  (entriesOf p.ends.table (classify edge.1)).isEmpty

def ClassDirectory.skipOutgoing (p : ClassDirectory base classify m) (edge : Edge k) : Bool :=
  (entriesOf p.starts.table (classify edge.2)).isEmpty

private theorem OrdinalBuckets.isEmpty_iff {tag : Fin m → Nat} (buckets : OrdinalBuckets tag) (key : Nat) :
    (entriesOf buckets.table key).isEmpty = true ↔ ∀ i, tag i ≠ key := by
  rw [List.isEmpty_iff,List.eq_nil_iff_forall_not_mem]
  simp only [buckets.exact,not_exists,not_and]
  exact ⟨fun missing i => missing i.val i rfl,fun missing _ i _ => missing i⟩

theorem ClassDirectory.skipIncoming_iff (p : ClassDirectory base classify m) (edge : Edge k) :
    p.skipIncoming edge = true ↔ ∀ i, classify (p.index.edges.get i).2 ≠ classify edge.1 :=
  p.ends.isEmpty_iff _

theorem ClassDirectory.skipOutgoing_iff (p : ClassDirectory base classify m) (edge : Edge k) :
    p.skipOutgoing edge = true ↔ ∀ i, classify (p.index.edges.get i).1 ≠ classify edge.2 :=
  p.starts.isEmpty_iff _

theorem ClassDirectory.incoming_covered (p : ClassDirectory base classify m)
    (stays : base.PreservesClasses classify) (edge : Edge k) (i : Fin m)
    (hit : p.index.incoming edge i = true) : i ∈ p.incomingCandidates edge := by
  apply (p.mem_incomingCandidates edge i).mpr
  apply stays
  simpa only [Index.incoming,p.base_eq] using hit

theorem ClassDirectory.outgoing_covered (p : ClassDirectory base classify m)
    (stays : base.PreservesClasses classify) (edge : Edge k) (i : Fin m)
    (hit : p.index.outgoing edge i = true) : i ∈ p.outgoingCandidates edge := by
  apply (p.mem_outgoingCandidates edge i).mpr
  symm
  apply stays
  simpa only [Index.outgoing,p.base_eq] using hit

private def borderOfHits : List (Fin m) → Border m
  | [] => .zero
  | i :: hits => .bits (supportVector (i :: hits))

private theorem borderOfHits_get (hits : List (Fin m)) (i : Fin m) :
    (borderOfHits hits).get i = hits.contains i := by
  cases hits with
  | nil => rfl
  | cons j hits => exact supportVector_get (j :: hits) i

private theorem borderOfHits_exact (hits : List (Fin m)) (read : Fin m → Bool)
    (exact : ∀ i, i ∈ hits ↔ read i = true) (i : Fin m) :
    (borderOfHits hits).get i = read i := by
  rw [borderOfHits_get]
  exact Bool.eq_iff_iff.mpr (List.contains_iff_mem.trans (exact i))

/-- Probe the shortlisted occurrences once each. Allocate a dense seed only after a true result. -/
private def sampleBorder (candidates : List (Fin m)) (read : Fin m → Bool) : Border m :=
  borderOfHits (candidates.filter read)

private theorem filteredSupport_exact (candidates : List (Fin m)) (read : Fin m → Bool)
    (cover : ∀ i, read i = true → i ∈ candidates) (i : Fin m) :
    i ∈ candidates.filter read ↔ read i = true := by
  rw [List.mem_filter]
  exact ⟨And.right,fun yes => ⟨cover i yes,yes⟩⟩

private theorem sampleBorder_exact (candidates : List (Fin m)) (read : Fin m → Bool)
    (cover : ∀ i, read i = true → i ∈ candidates) (i : Fin m) : (sampleBorder candidates read).get i = read i :=
  borderOfHits_exact _ read (filteredSupport_exact candidates read cover) i

private theorem sampleBorder_zero (candidates : List (Fin m)) (read : Fin m → Bool)
    (miss : ∀ i ∈ candidates, read i = false) : sampleBorder candidates read = .zero := by
  have noHits : candidates.filter read = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    simp only [List.mem_filter]
    exact fun i ⟨member,hit⟩ => by rw [miss i member] at hit; contradiction
  simp [sampleBorder,noHits,borderOfHits]

/-- Scheduled base path reads, counted separately from closure storage and propagation. -/
def ClassDirectory.baseReads (p : ClassDirectory base classify m) (edge : Edge k) : Nat :=
  (entriesOf p.ends.table (classify edge.1)).length + (entriesOf p.starts.table (classify edge.2)).length

theorem ClassDirectory.baseReads_eq (p : ClassDirectory base classify m) (edge : Edge k) :
    p.baseReads edge = (p.incomingCandidates edge).length + (p.outgoingCandidates edge).length := by
  simp [baseReads,incomingCandidates,outgoingCandidates,OrdinalBuckets.indices]

theorem ClassDirectory.baseReads_le (p : ClassDirectory base classify m) (edge : Edge k) :
    p.baseReads edge ≤ 2*m := by
  rw [p.baseReads_eq edge,Nat.two_mul]
  exact Nat.add_le_add (p.ends.indices_length_le _) (p.starts.indices_length_le _)

/-- Prepare only direct hit ordinals for point queries on the new auxiliary closure. -/
def ClassDirectory.deferPush (p : ClassDirectory base classify m)
    (stays : base.PreservesClasses classify) (edge : Edge k) : p.index.DeferredAppend edge :=
  ⟨(p.incomingCandidates edge).filter (p.index.incoming edge),
    (p.outgoingCandidates edge).filter (p.index.outgoing edge),
    filteredSupport_exact _ _ (p.incoming_covered stays edge),
    filteredSupport_exact _ _ (p.outgoing_covered stays edge)⟩

private def ClassDirectory.pushSampled (p : ClassDirectory base classify m) (edge : Edge k)
    (enter leave : Border m) (inSound : ∀ i, enter.get i = p.index.incoming edge i)
    (outSound : ∀ i, leave.get i = p.index.outgoing edge i) : ClassDirectory base classify (m+1) :=
  let updated := p.index.pushWithBorders edge enter leave inSound outSound
  ⟨updated,p.base_eq,p.starts.extend _ (fun i => by simp [updated]),
    p.ends.extend _ (fun i => by simp [updated]),
    p.physicalStarts.extend _ (fun i => by simp [updated]),
    p.physicalEnds.extend _ (fun i => by simp [updated])⟩

/-- Resume eager directory updates using the already sampled hit lists. -/
def ClassDirectory.commitPush (p : ClassDirectory base classify m) (edge : Edge k)
    (edit : p.index.DeferredAppend edge) : ClassDirectory base classify (m+1) :=
  p.pushSampled edge (borderOfHits edit.enter) (borderOfHits edit.leave)
    (borderOfHits_exact _ _ edit.enter_exact) (borderOfHits_exact _ _ edit.leave_exact)

def ClassDirectory.push (p : ClassDirectory base classify m)
    (stays : base.PreservesClasses classify) (edge : Edge k) : ClassDirectory base classify (m+1) :=
  p.commitPush edge (p.deferPush stays edge)

theorem ClassDirectory.commitPush_exact (p : ClassDirectory base classify m) (edge : Edge k)
    (edit : p.index.DeferredAppend edge) :
    (p.commitPush edge edit).index.view = (p.index.pushView edge).view := by
  unfold commitPush pushSampled
  exact p.index.pushWithBorders_view edge _ _
    (borderOfHits_exact _ _ edit.enter_exact) (borderOfHits_exact _ _ edit.leave_exact)

theorem ClassDirectory.index_base (p : ClassDirectory base classify m) : p.index.base = base :=
  p.base_eq

@[simp] theorem ClassDirectory.push_old (p : ClassDirectory base classify m)
    (stays : base.PreservesClasses classify) (edge : Edge k) (i : Fin m) :
    (p.push stays edge).index.edges.get i.castSucc = p.index.edges.get i := by
  simp [push,commitPush,pushSampled]

@[simp] theorem ClassDirectory.push_last (p : ClassDirectory base classify m)
    (stays : base.PreservesClasses classify) (edge : Edge k) :
    (p.push stays edge).index.edges.get (Fin.last m) = edge := by
  simp [push,commitPush,pushSampled]

theorem ClassDirectory.push_exact (p : ClassDirectory base classify m)
    (stays : base.PreservesClasses classify) (edge : Edge k) :
    (p.push stays edge).index.view = (p.index.pushView edge).view :=
  p.commitPush_exact edge (p.deferPush stays edge)

theorem ClassDirectory.push_checkpoint (p : ClassDirectory base classify m)
    (stays : base.PreservesClasses classify) (edge : Edge k) :
    (p.push stays edge).index.checkpoint = p.index.push edge := by
  unfold push
  exact p.index.pushWithBorders_checkpoint edge _ _
    (sampleBorder_exact _ _ (p.incoming_covered stays edge))
    (sampleBorder_exact _ _ (p.outgoing_covered stays edge))

theorem ClassDirectory.push_bits_le (p : ClassDirectory base classify m)
    (stays : base.PreservesClasses classify) (edge : Edge k) :
    (p.push stays edge).index.linkBits ≤ p.index.linkBits+2*m := by
  have slots (b : Border m) : b.slots ≤ m := by cases b <;> simp [Border.slots]
  have bound := p.index.pushWithBorders_bits_le edge _ _
    (sampleBorder_exact _ _ (p.incoming_covered stays edge))
    (sampleBorder_exact _ _ (p.outgoing_covered stays edge))
  change (p.push stays edge).index.linkBits ≤ _ at bound
  rw [Nat.two_mul,← Nat.add_assoc]
  exact Nat.le_trans bound (Nat.add_le_add (Nat.add_le_add_left (slots _) _) (slots _))

theorem ClassDirectory.push_no_payload_of_misses (p : ClassDirectory base classify m)
    (stays : base.PreservesClasses classify) (edge : Edge k)
    (noIn : ∀ i ∈ p.incomingCandidates edge, p.index.incoming edge i = false)
    (noOut : ∀ i ∈ p.outgoingCandidates edge, p.index.outgoing edge i = false) :
    (p.push stays edge).index.linkBits = p.index.linkBits := by
  unfold push
  exact p.index.pushWithBorders_zero_bits edge _ _
    (sampleBorder_exact _ _ (p.incoming_covered stays edge))
    (sampleBorder_exact _ _ (p.outgoing_covered stays edge))
    (sampleBorder_zero _ _ noIn) (sampleBorder_zero _ _ noOut)

theorem ClassDirectory.push_no_payload (p : ClassDirectory base classify m)
    (stays : base.PreservesClasses classify) (edge : Edge k)
    (noIn : p.skipIncoming edge = true) (noOut : p.skipOutgoing edge = true) :
    (p.push stays edge).index.linkBits = p.index.linkBits :=
  p.push_no_payload_of_misses stays edge
    (fun i found => ((p.skipIncoming_iff edge).mp noIn i ((p.mem_incomingCandidates edge i).mp found)).elim)
    (fun i found => ((p.skipOutgoing_iff edge).mp noOut i ((p.mem_outgoingCandidates edge i).mp found)).elim)

/-- Class key counts are independent of the number of logical ports. -/
def ClassDirectory.classCounts (p : ClassDirectory base classify m) : Nat × Nat :=
  (p.starts.table.size,p.ends.table.size)

private def selectedHits (ordinals : List α) (bits : List Bool) : List α :=
  (ordinals.zip bits).filterMap fun (i,bit) => if bit then some i else none

private theorem selectedHits_map (ordinals : List α) (read : α → Bool) :
    selectedHits ordinals (ordinals.map read) = ordinals.filter read := by
  induction ordinals with
  | nil => rfl
  | cons i rest ih =>
    cases bit : read i <;> simp [selectedHits,List.filter_cons,bit,← ih]

/-- Physical source ports of the incoming probes, in occurrence order with repeats. -/
def ClassDirectory.incomingKeys (p : ClassDirectory base classify m) (edge : Edge k) : List (Fin k) :=
  (p.incomingCandidates edge).map fun i => (p.index.edges.get i).2

/-- Physical destination ports of the outgoing probes, in occurrence order with repeats. -/
def ClassDirectory.outgoingKeys (p : ClassDirectory base classify m) (edge : Edge k) : List (Fin k) :=
  (p.outgoingCandidates edge).map fun i => (p.index.edges.get i).1

/-- The two input caches are indexed by the fixed endpoint and direction of their base read. -/
structure ClassDirectory.MemoAppend (p : ClassDirectory base classify m)
    (stays : base.PreservesClasses classify) (edge : Edge k)
    (incoming : SourceMemo (fun i => base.reaches i edge.1)) (outgoing : SourceMemo (base.reaches edge.2)) where
  directory : ClassDirectory base classify (m+1)
  incomingNext : SourceMemo (fun i => base.reaches i edge.1)
  outgoingNext : SourceMemo (base.reaches edge.2)
  incomingReads : Nat
  outgoingReads : Nat
  exact : directory = p.push stays edge
  incomingFresh : incoming.FreshReads (p.incomingKeys edge) incomingReads
  outgoingFresh : outgoing.FreshReads (p.outgoingKeys edge) outgoingReads
  incomingGrowth : incomingNext.size = incoming.size+incomingReads
  outgoingGrowth : outgoingNext.size = outgoing.size+outgoingReads
  incomingMembership : ∀ i, incomingNext.contains i = true ↔ incoming.contains i = true ∨ i ∈ p.incomingKeys edge
  outgoingMembership : ∀ i, outgoingNext.contains i = true ↔ outgoing.contains i = true ∨ i ∈ p.outgoingKeys edge
  bounded : incomingReads+outgoingReads ≤ p.baseReads edge

private theorem ClassDirectory.pushSampled_eq (p : ClassDirectory base classify m)
    (stays : base.PreservesClasses classify) (edge : Edge k)
    (enter leave : Border m) (inSound : ∀ i, enter.get i = p.index.incoming edge i)
    (outSound : ∀ i, leave.get i = p.index.outgoing edge i)
    (inSame : enter = sampleBorder (p.incomingCandidates edge) (p.index.incoming edge))
    (outSame : leave = sampleBorder (p.outgoingCandidates edge) (p.index.outgoing edge)) :
    p.pushSampled edge enter leave inSound outSound = p.push stays edge := by
  subst enter
  subst leave
  rfl

/-- Reuse true and false base reads by physical endpoint and replay them at every occurrence. -/
def ClassDirectory.pushMemo (p : ClassDirectory base classify m)
    (stays : base.PreservesClasses classify) (edge : Edge k)
    (incoming : SourceMemo (fun i => base.reaches i edge.1)) (outgoing : SourceMemo (base.reaches edge.2)) :
    p.MemoAppend stays edge incoming outgoing :=
  let before := incoming.batch (p.incomingKeys edge)
  let after := outgoing.batch (p.outgoingKeys edge)
  let enter := borderOfHits (selectedHits (p.incomingCandidates edge) before.values)
  let leave := borderOfHits (selectedHits (p.outgoingCandidates edge) after.values)
  have inSame : enter = sampleBorder (p.incomingCandidates edge) (p.index.incoming edge) := by
    unfold Index.incoming
    simp only [enter,before,SourceMemo.Batch.exact,incomingKeys,List.map_map,Function.comp_def,
      sampleBorder,selectedHits_map,p.base_eq]
  have outSame : leave = sampleBorder (p.outgoingCandidates edge) (p.index.outgoing edge) := by
    unfold Index.outgoing
    simp only [leave,after,SourceMemo.Batch.exact,outgoingKeys,List.map_map,Function.comp_def,
      sampleBorder,selectedHits_map,p.base_eq]
  let inSound := fun i => (congrArg (fun border : Border m => border.get i) inSame).trans
    (sampleBorder_exact _ _ (p.incoming_covered stays edge) i)
  let outSound := fun i => (congrArg (fun border : Border m => border.get i) outSame).trans
    (sampleBorder_exact _ _ (p.outgoing_covered stays edge) i)
  ⟨p.pushSampled edge enter leave inSound outSound,
    before.next,after.next,before.reads,after.reads,p.pushSampled_eq stays edge _ _ _ _ inSame outSame,
    incoming.batch_freshReads _,outgoing.batch_freshReads _,before.growth,after.growth,
    before.membership,after.membership,by
      rw [p.baseReads_eq edge]
      have bound := Nat.add_le_add before.bounded after.bounded
      simpa [incomingKeys,outgoingKeys] using bound⟩

variable {n : Nat}

/-- Look up only the matching source class of the destination block for each origin occurrence. -/
def ClassDirectory.crossCandidates (left : ClassDirectory base classify n) (right : ClassDirectory base classify m) :
    List (Fin n × Fin m) :=
  (List.finRange n).flatMap fun i =>
    (right.outgoingCandidates (left.index.edges.get i)).map fun j => (i,j)

theorem ClassDirectory.mem_crossCandidates (left : ClassDirectory base classify n)
    (right : ClassDirectory base classify m) (i : Fin n) (j : Fin m) :
    (i,j) ∈ left.crossCandidates right ↔
      classify (left.index.edges.get i).2 = classify (right.index.edges.get j).1 := by
  constructor
  · intro included
    obtain ⟨a,_,row⟩ := List.mem_flatMap.mp included
    obtain ⟨b,inClass,identified⟩ := List.mem_map.mp row
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj identified
    exact ((right.mem_outgoingCandidates (left.index.edges.get a) b).mp inClass).symm
  · intro inClass
    exact List.mem_flatMap.mpr ⟨i,mem_finRange i,List.mem_map.mpr
      ⟨j,(right.mem_outgoingCandidates (left.index.edges.get i) j).mpr inClass.symm,rfl⟩⟩

theorem ClassDirectory.crossCandidates_nodup (left : ClassDirectory base classify n)
    (right : ClassDirectory base classify m) : (left.crossCandidates right).Nodup := by
  unfold ClassDirectory.crossCandidates List.Nodup
  rw [List.pairwise_flatMap]
  refine ⟨?_,?_⟩
  · intro i _
    rw [List.pairwise_map]
    exact (right.outgoingCandidates_ordered (left.index.edges.get i)).imp fun smaller equal => by
      obtain ⟨_,rfl⟩ := Prod.mk.inj equal
      exact Nat.lt_irrefl _ smaller
  · apply (finRange_distinct n).imp
    intro a b different x hx y hy same
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    exact different (congrArg Prod.fst same)

theorem ClassDirectory.crossCandidates_length_le (left : ClassDirectory base classify n)
    (right : ClassDirectory base classify m) : (left.crossCandidates right).length ≤ n*m := by
  unfold crossCandidates
  rw [List.length_flatMap]
  have rowBound : ∀ i : Fin n,
      ((right.outgoingCandidates (left.index.edges.get i)).map (fun j => (i,j))).length ≤ m := by
    intro i
    simpa [outgoingCandidates] using right.starts.indices_length_le (classify (left.index.edges.get i).2)
  have total (rows : List (Fin n)) :
      (rows.map (fun i => ((right.outgoingCandidates (left.index.edges.get i)).map (fun j => (i,j))).length)).sum ≤
        rows.length*m := by
    induction rows with
    | nil => simp
    | cons i rest ih =>
      simpa [Nat.add_mul,Nat.add_comm] using Nat.add_le_add (rowBound i) ih
  simpa only [List.length_finRange,List.map_map,Function.comp_def] using total (List.finRange n)

private def crossedPorts (left : ClassDirectory base classify n) (right : ClassDirectory base classify m)
    (pair : Fin n × Fin m) : Edge k :=
  ((left.index.edges.get pair.1).2,(right.index.edges.get pair.2).1)

/-- The memo uses ordered physical ports. The bridge inventory still uses occurrence ordinals. -/
abbrev BridgeMemo (base : ClosedView k) := SourceMemo (fun pair : Edge k => base.reaches pair.1 pair.2)

/-- Local append sampling can use the same ordered physical keys as a cross-block scan. -/
structure ClassDirectory.CachedPush (p : ClassDirectory base classify m)
    (stays : base.PreservesClasses classify) (edge : Edge k) (memo : BridgeMemo base) where
  directory : ClassDirectory base classify (m+1)
  next : BridgeMemo base
  reads : Nat
  scheduled : Nat
  exact : directory = p.push stays edge
  growth : next.size = memo.size+reads
  scheduled_exact : scheduled = p.baseReads edge
  bounded : reads ≤ scheduled

/-- Compute each cold physical pair once while retaining all occurrence ordinals in the append. -/
def ClassDirectory.pushCached (p : ClassDirectory base classify m)
    (stays : base.PreservesClasses classify) (edge : Edge k) (memo : BridgeMemo base) :
    p.CachedPush stays edge memo :=
  let enter := p.incomingCandidates edge
  let leave := p.outgoingCandidates edge
  let first := memo.batch (enter.map fun i => ((p.index.edges.get i).2,edge.1))
  let last := first.next.batch (leave.map fun j => (edge.2,(p.index.edges.get j).1))
  let into := selectedHits enter first.values
  let out := selectedHits leave last.values
  have inSame : into = enter.filter (p.index.incoming edge) := by
    unfold Index.incoming
    simp only [into,first,SourceMemo.Batch.exact,List.map_map,Function.comp_def,selectedHits_map,p.base_eq]
  have outSame : out = leave.filter (p.index.outgoing edge) := by
    unfold Index.outgoing
    simp only [out,last,SourceMemo.Batch.exact,List.map_map,Function.comp_def,selectedHits_map,p.base_eq]
  have inSound : ∀ i, i ∈ into ↔ p.index.incoming edge i = true := by
    rw [inSame]
    exact filteredSupport_exact _ _ (p.incoming_covered stays edge)
  have outSound : ∀ i, i ∈ out ↔ p.index.outgoing edge i = true := by
    rw [outSame]
    exact filteredSupport_exact _ _ (p.outgoing_covered stays edge)
  ⟨p.commitPush edge ⟨into,out,inSound,outSound⟩,last.next,first.reads+last.reads,enter.length+leave.length,
    by
      unfold ClassDirectory.push ClassDirectory.deferPush
      congr 1
      congr 1,
    by rw [last.growth,first.growth,Nat.add_assoc],
    (p.baseReads_eq edge).symm,
    by simpa only [List.length_map] using Nat.add_le_add first.bounded last.bounded⟩

def ClassDirectory.bridgeProbeKeys (left : ClassDirectory base classify n) (right : ClassDirectory base classify m) :
    List (Edge k) := (left.crossCandidates right).map (crossedPorts left right)

structure ClassDirectory.BridgeScan (left : ClassDirectory base classify n) (right : ClassDirectory base classify m)
    (memo : BridgeMemo base) where
  bridges : BridgeList n m
  next : BridgeMemo base
  forwardReads : Nat
  backwardReads : Nat
  forward : ∀ i j, (i,j) ∈ bridges.forward ↔ base.reaches (left.index.edges.get i).2 (right.index.edges.get j).1 = true
  backward : ∀ i j, (i,j) ∈ bridges.backward ↔ base.reaches (right.index.edges.get i).2 (left.index.edges.get j).1 = true
  fresh : memo.FreshReads (left.bridgeProbeKeys right ++ right.bridgeProbeKeys left) (forwardReads+backwardReads)
  growth : next.size = memo.size+forwardReads+backwardReads
  membership : ∀ pair, next.contains pair = true ↔
    memo.contains pair = true ∨ pair ∈ left.bridgeProbeKeys right ++ right.bridgeProbeKeys left
  bounded : forwardReads+backwardReads ≤ (left.crossCandidates right).length+(right.crossCandidates left).length

private theorem selectedBridges_exact (left : ClassDirectory base classify n)
    (right : ClassDirectory base classify m) (stays : base.PreservesClasses classify)
    (memo : BridgeMemo base) (i : Fin n) (j : Fin m) :
    (i,j) ∈ selectedHits (left.crossCandidates right) (memo.batch (left.bridgeProbeKeys right)).values ↔
      base.reaches (left.index.edges.get i).2 (right.index.edges.get j).1 = true := by
  simp only [SourceMemo.Batch.exact,ClassDirectory.bridgeProbeKeys,List.map_map,Function.comp_def,
    selectedHits_map,List.mem_filter,left.mem_crossCandidates,crossedPorts]
  exact ⟨And.right,fun hit => ⟨stays _ _ hit,hit⟩⟩

/-- Discover both cross-block relations, sharing cold physical path reads between directions
and retaining every distinct occurrence pair. -/
def ClassDirectory.scanBridges (left : ClassDirectory base classify n) (right : ClassDirectory base classify m)
    (stays : base.PreservesClasses classify) (memo : BridgeMemo base) : left.BridgeScan right memo :=
  let ahead := left.crossCandidates right
  let behind := right.crossCandidates left
  let forward := memo.batch (ahead.map (crossedPorts left right))
  let backward := forward.next.batch (behind.map (crossedPorts right left))
  ⟨⟨selectedHits ahead forward.values,selectedHits behind backward.values⟩,
    backward.next,forward.reads,backward.reads,
    selectedBridges_exact left right stays memo,selectedBridges_exact right left stays forward.next,
    by
      have count := memo.batch_append_reads (left.bridgeProbeKeys right) (right.bridgeProbeKeys left)
      exact count ▸ memo.batch_freshReads _,
    by rw [backward.growth,forward.growth],
    fun key => by rw [backward.membership,forward.membership,List.mem_append,or_assoc,bridgeProbeKeys,bridgeProbeKeys],
    by simpa [ahead,behind] using Nat.add_le_add forward.bounded backward.bounded⟩

theorem ClassDirectory.scanBridges_forward_nodup (left : ClassDirectory base classify n)
    (right : ClassDirectory base classify m) (stays : base.PreservesClasses classify) (memo : BridgeMemo base) :
    (left.scanBridges right stays memo).bridges.forward.Nodup := by
  simp only [scanBridges,SourceMemo.Batch.exact,List.map_map,selectedHits_map]
  exact (left.crossCandidates_nodup right).filter _

theorem ClassDirectory.scanBridges_backward_nodup (left : ClassDirectory base classify n)
    (right : ClassDirectory base classify m) (stays : base.PreservesClasses classify) (memo : BridgeMemo base) :
    (left.scanBridges right stays memo).bridges.backward.Nodup := by
  simp only [scanBridges,SourceMemo.Batch.exact,List.map_map,selectedHits_map]
  exact (right.crossCandidates_nodup left).filter _

/-- A new split can reuse a warm cache whenever its shortlist uses only known physical pairs. -/
theorem ClassDirectory.scanBridges_noReads (left : ClassDirectory base classify n)
    (right : ClassDirectory base classify m) (stays : base.PreservesClasses classify)
    (memo : BridgeMemo base)
    (warm : ∀ key ∈ left.bridgeProbeKeys right ++ right.bridgeProbeKeys left, memo.contains key = true) :
    let scan := left.scanBridges right stays memo
    scan.forwardReads + scan.backwardReads = 0 := by
  let scan := left.scanBridges right stays memo
  obtain ⟨misses,_,count,exact⟩ := scan.fresh
  have empty : misses = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro key missing
    obtain ⟨asked,absent⟩ := (exact key).mp missing
    rw [warm key asked] at absent
    contradiction
  simpa [empty] using count.symm

/-- The extracted inventory compiles to the exact joint reader at the original ordinals. -/
theorem ClassDirectory.BridgeScan.link_exact {left : ClassDirectory base classify n}
    {right : ClassDirectory base classify m} {memo : BridgeMemo base} (scan : left.BridgeScan right memo)
    (full : Index k (n+m)) (sameBase : full.base = base)
    (leftEdges : ∀ i, full.edges.get (i.castAdd m) = left.index.edges.get i)
    (rightEdges : ∀ j, full.edges.get (j.natAdd n) = right.index.edges.get j) (i j : Fin (n+m)) :
    (scan.bridges.compile left.index.linkBoundary right.index.linkBoundary).guardedReach i j = full.link i j := by
  rw [Index.guardedReach_exact]
  have equal := full.link_bridgeClosure left.index right.index scan.bridges
    (left.base_eq.trans sameBase.symm) (right.base_eq.trans sameBase.symm)
    leftEdges rightEdges (fun a b => by rw [sameBase]; exact scan.forward a b)
    (fun a b => by rw [sameBase]; exact scan.backward a b)
  rw [equal]

/-- Lookup by physical identity retains every occurrence in its original order convention. -/
def ClassDirectory.startsAt (p : ClassDirectory base classify m) (x : Fin k) : List (Fin m) :=
  p.physicalStarts.indices x

def ClassDirectory.endsAt (p : ClassDirectory base classify m) (x : Fin k) : List (Fin m) :=
  p.physicalEnds.indices x

@[simp] theorem ClassDirectory.mem_startsAt (p : ClassDirectory base classify m) (x : Fin k) (i : Fin m) :
    i ∈ p.startsAt x ↔ (p.index.edges.get i).1 = x :=
  p.physicalStarts.mem_indices x i

@[simp] theorem ClassDirectory.mem_endsAt (p : ClassDirectory base classify m) (x : Fin k) (i : Fin m) :
    i ∈ p.endsAt x ↔ (p.index.edges.get i).2 = x :=
  p.physicalEnds.mem_indices x i

/-- Appending at a different physical source preserves this ordered ordinal sequence. -/
theorem ClassDirectory.push_startsAt_values (p : ClassDirectory base classify m)
    (stays : base.PreservesClasses classify) (edge : Edge k) (x : Fin k) :
    ((p.push stays edge).startsAt x).map Fin.val =
      if edge.1 = x then m :: (p.startsAt x).map Fin.val else (p.startsAt x).map Fin.val := by
  simp only [startsAt,OrdinalBuckets.indices_values,push,commitPush,pushSampled,OrdinalBuckets.extend]
  rw [entriesOf_insert]
  simp

/-- Repeated target ports add a new occurrence without renumbering earlier ones. -/
theorem ClassDirectory.push_endsAt_values (p : ClassDirectory base classify m)
    (stays : base.PreservesClasses classify) (edge : Edge k) (x : Fin k) :
    ((p.push stays edge).endsAt x).map Fin.val =
      if edge.2 = x then m :: (p.endsAt x).map Fin.val else (p.endsAt x).map Fin.val := by
  simp only [endsAt,OrdinalBuckets.indices_values,push,commitPush,pushSampled,OrdinalBuckets.extend]
  rw [entriesOf_insert]
  simp

def ClassDirectory.startPorts (p : ClassDirectory base classify m) : List (Fin k) :=
  p.physicalStarts.table.keys

def ClassDirectory.endPorts (p : ClassDirectory base classify m) : List (Fin k) :=
  p.physicalEnds.table.keys

@[simp] theorem ClassDirectory.mem_startPorts (p : ClassDirectory base classify m) (x : Fin k) :
    x ∈ p.startPorts ↔ ∃ i, (p.index.edges.get i).1 = x :=
  Std.TreeMap.mem_keys.trans (p.physicalStarts.active _)

@[simp] theorem ClassDirectory.mem_endPorts (p : ClassDirectory base classify m) (x : Fin k) :
    x ∈ p.endPorts ↔ ∃ i, (p.index.edges.get i).2 = x :=
  Std.TreeMap.mem_keys.trans (p.physicalEnds.active _)

private def classifyPorts (classify : Fin k → Nat) (ports : List (Fin k)) : Std.TreeMap Nat (List (Fin k)) :=
  ports.foldr (fun port groups =>
    let key := classify port
    groups.insert key (port :: entriesOf groups key)) ∅

private theorem classifyPorts_exact (classify : Fin k → Nat) (ports : List (Fin k)) (key : Nat) :
    entriesOf (classifyPorts classify ports) key = ports.filter (fun port => classify port == key) := by
  induction ports with
  | nil => simp [classifyPorts,entriesOf]
  | cons port rest ih =>
    simp only [classifyPorts,List.foldr_cons] at ih ⊢
    rw [entriesOf_insert]
    by_cases same : classify port = key <;> simp [same,ih]

private def classSizes (classify : Fin k → Nat) (ports : List (Fin k)) : Std.TreeMap Nat Nat :=
  ports.foldr (fun port sizes =>
    let key := classify port
    sizes.insert key (sizes[key]?.getD 0+1)) ∅

private theorem classSizes_exact (classify : Fin k → Nat) (ports : List (Fin k)) (key : Nat) :
    (classSizes classify ports)[key]?.getD 0 = (entriesOf (classifyPorts classify ports) key).length := by
  induction ports with
  | nil => simp [classSizes,classifyPorts,entriesOf]
  | cons port rest ih =>
    simp only [classSizes,classifyPorts,List.foldr_cons] at ih ⊢
    rw [entriesOf_insert]
    by_cases same : classify port = key
    · simp [same,ih]
    · simp [Std.TreeMap.getElem?_insert,Std.compare_eq_iff_eq,same,ih]

/-- The physical endpoint inventory can be backed by a directory or by shared smaller inventories. -/
structure OccurrencePorts (k n : Nat) where
  edge : Fin n → Edge k
  startPorts : List (Fin k)
  endPorts : List (Fin k)
  startsAt : Fin k → List (Fin n)
  endsAt : Fin k → List (Fin n)
  mem_startPorts : ∀ x, x ∈ startPorts ↔ ∃ i, (edge i).1 = x
  mem_endPorts : ∀ x, x ∈ endPorts ↔ ∃ i, (edge i).2 = x
  mem_startsAt : ∀ x i, i ∈ startsAt x ↔ (edge i).1 = x
  mem_endsAt : ∀ x i, i ∈ endsAt x ↔ (edge i).2 = x
  startOrder : startPorts.Pairwise (· < ·)
  endOrder : endPorts.Pairwise (· < ·)

def ClassDirectory.occurrencePorts (p : ClassDirectory base classify m) : OccurrencePorts k m :=
  ⟨p.index.edges.get,p.startPorts,p.endPorts,p.startsAt,p.endsAt,
    p.mem_startPorts,p.mem_endPorts,p.mem_startsAt,p.mem_endsAt,
    (Std.TreeMap.ordered_keys (t := p.physicalStarts.table)).imp (fun h => Nat.compare_eq_lt.mp h),
    (Std.TreeMap.ordered_keys (t := p.physicalEnds.table)).imp (fun h => Nat.compare_eq_lt.mp h)⟩

theorem endpointLists_eq (first second : List (Fin k))
    (firstOrder : first.Pairwise (· < ·)) (secondOrder : second.Pairwise (· < ·))
    (members : ∀ x, x ∈ first ↔ x ∈ second) : first = second := by
  induction first generalizing second with
  | nil =>
    exact (List.eq_nil_iff_forall_not_mem.mpr fun x listed => by simpa using (members x).mpr listed).symm
  | cons a as ih =>
    cases second with
    | nil => simpa using (members a).mp (List.mem_cons_self ..)
    | cons b bs =>
      have first := (List.pairwise_cons.mp firstOrder).1
      have second := (List.pairwise_cons.mp secondOrder).1
      have heads : a = b := by
        rcases List.mem_cons.mp ((members a).mp (List.mem_cons_self ..)) with equal | inTail
        · exact equal
        rcases List.mem_cons.mp ((members b).mpr (List.mem_cons_self ..)) with equal | inTail'
        · exact equal.symm
        have before := first b inTail'
        have after := second a inTail
        change a.val < b.val at before
        change b.val < a.val at after
        omega
      subst b
      congr 1
      apply ih bs firstOrder.tail secondOrder.tail
      intro x
      by_cases same : x = a
      · subst x
        have absentFirst : a ∉ as := fun listed => Nat.lt_irrefl _ (first a listed)
        have absentSecond : a ∉ bs := fun listed => Nat.lt_irrefl _ (second a listed)
        simp [absentFirst,absentSecond]
      · simpa [List.mem_cons,same] using members x

/-- Physical lists are canonical even when the ordinal buckets have different sharing. -/
theorem OccurrencePorts.endpointLists_eq_of_edges (first second : OccurrencePorts k n)
    (same : ∀ i, first.edge i = second.edge i) :
    first.startPorts = second.startPorts ∧ first.endPorts = second.endPorts := by
  constructor
  · apply endpointLists_eq _ _ first.startOrder second.startOrder
    simp only [mem_startPorts,same,implies_true]
  · apply endpointLists_eq _ _ first.endOrder second.endOrder
    simp only [mem_endPorts,same,implies_true]

/-- Probe distinct physical endpoints first. Only winning keys will read the ordinal buckets. -/
def productProbeKeysFrom (classify : Fin k → Nat) (endPorts startPorts : List (Fin k)) : List (Edge k) :=
  let starts := classifyPorts classify startPorts
  endPorts.flatMap fun x =>
    (entriesOf starts (classify x)).map fun y => (x,y)

abbrev OccurrencePorts.productProbeKeys (left : OccurrencePorts k n) (classify : Fin k → Nat)
    (right : OccurrencePorts k m) : List (Edge k) :=
  productProbeKeysFrom classify left.endPorts right.startPorts

/-- Count directed candidates by target class sizes without listing the candidate pairs. -/
def productProbeCountFrom (classify : Fin k → Nat) (endPorts startPorts : List (Fin k)) : Nat :=
  let sizes := classSizes classify startPorts
  (endPorts.map fun x => sizes[classify x]?.getD 0).sum

theorem productProbeCountFrom_eq (classify : Fin k → Nat) (endPorts startPorts : List (Fin k)) :
    productProbeCountFrom classify endPorts startPorts = (productProbeKeysFrom classify endPorts startPorts).length := by
  simp only [productProbeCountFrom,productProbeKeysFrom,List.length_flatMap,List.length_map,classSizes_exact]

def OccurrencePorts.productProbeCount (left : OccurrencePorts k n) (classify : Fin k → Nat)
    (right : OccurrencePorts k m) : Nat :=
  productProbeCountFrom classify left.endPorts right.startPorts

theorem OccurrencePorts.productProbeCount_eq (left : OccurrencePorts k n) (classify : Fin k → Nat)
    (right : OccurrencePorts k m) :
    left.productProbeCount classify right = (left.productProbeKeys classify right).length :=
  productProbeCountFrom_eq classify left.endPorts right.startPorts

theorem OccurrencePorts.productProbeKeys_congr {left nextLeft : OccurrencePorts k n}
    {right nextRight : OccurrencePorts k m} (classify : Fin k → Nat)
    (sameLeft : ∀ i, left.edge i = nextLeft.edge i) (sameRight : ∀ i, right.edge i = nextRight.edge i) :
    left.productProbeKeys classify right = nextLeft.productProbeKeys classify nextRight := by
  simp only [productProbeKeys,(left.endpointLists_eq_of_edges nextLeft sameLeft).2,
    (right.endpointLists_eq_of_edges nextRight sameRight).1]

theorem mem_productProbeKeysFrom (classify : Fin k → Nat) (endPorts startPorts : List (Fin k)) (x y : Fin k) :
    (x,y) ∈ productProbeKeysFrom classify endPorts startPorts ↔
      x ∈ endPorts ∧ y ∈ startPorts ∧ classify x = classify y := by
  constructor
  · intro member
    obtain ⟨a,first,row⟩ := List.mem_flatMap.mp member
    obtain ⟨z,second,pair⟩ := List.mem_map.mp row
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
    rw [classifyPorts_exact] at second
    exact ⟨first,(List.mem_filter.mp second).1,(beq_iff_eq.mp (List.mem_filter.mp second).2).symm⟩
  · rintro ⟨first,second,tag⟩
    have grouped : y ∈ entriesOf (classifyPorts classify startPorts) (classify x) := by
      rw [classifyPorts_exact]
      exact List.mem_filter.mpr ⟨second,beq_iff_eq.mpr tag.symm⟩
    exact List.mem_flatMap.mpr ⟨x,first,List.mem_map.mpr ⟨y,grouped,rfl⟩⟩

theorem productProbeKeysFrom_nodup (classify : Fin k → Nat) {endPorts startPorts : List (Fin k)}
    (endUnique : endPorts.Nodup) (startUnique : startPorts.Nodup) :
    (productProbeKeysFrom classify endPorts startPorts).Nodup := by
  unfold productProbeKeysFrom List.Nodup
  rw [List.pairwise_flatMap]
  refine ⟨?_,endUnique.imp ?_⟩
  · intro x _
    rw [List.pairwise_map,classifyPorts_exact]
    exact (startUnique.filter _).imp (fun distinct equal => distinct (congrArg Prod.snd equal))
  · intro a b distinct first onFirst second onSecond equal
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp onFirst
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp onSecond
    exact distinct (congrArg Prod.fst equal)

theorem OccurrencePorts.mem_productProbeKeys (left : OccurrencePorts k n)
    (classify : Fin k → Nat) (right : OccurrencePorts k m) (x y : Fin k) :
    (x,y) ∈ left.productProbeKeys classify right ↔
      x ∈ left.endPorts ∧ y ∈ right.startPorts ∧ classify x = classify y :=
  mem_productProbeKeysFrom classify left.endPorts right.startPorts x y

private def selectProducts (left : OccurrencePorts k n) (right : OccurrencePorts k m)
    (keys : List (Edge k)) (bits : List Bool) : List (BridgeProduct n m) :=
  (selectedHits keys bits).map fun (x,y) => ⟨left.endsAt x,right.startsAt y⟩

private theorem selectProducts_exact (left : OccurrencePorts k n)
    (right : OccurrencePorts k m) (stays : base.PreservesClasses classify)
    (memo : BridgeMemo base) (i : Fin n) (j : Fin m) :
    (∃ r ∈ selectProducts left right (left.productProbeKeys classify right)
        (memo.batch (left.productProbeKeys classify right)).values,
      i ∈ r.sources ∧ j ∈ r.targets) ↔ base.reaches (left.edge i).2 (right.edge j).1 = true := by
  simp only [selectProducts,SourceMemo.Batch.exact,selectedHits_map]
  constructor
  · rintro ⟨r,listed,source,target⟩
    obtain ⟨⟨x,y⟩,used,rfl⟩ := List.mem_map.mp listed
    have hit := (List.mem_filter.mp used).2
    rw [left.mem_endsAt] at source
    rw [right.mem_startsAt] at target
    simpa [source,target] using hit
  · intro hit
    let x := (left.edge i).2
    let y := (right.edge j).1
    have key := (left.mem_productProbeKeys classify right x y).mpr
      ⟨(left.mem_endPorts x).mpr ⟨i,rfl⟩,(right.mem_startPorts y).mpr ⟨j,rfl⟩,stays _ _ hit⟩
    exact ⟨⟨left.endsAt x,right.startsAt y⟩,
      List.mem_map.mpr ⟨(x,y),List.mem_filter.mpr ⟨key,hit⟩,rfl⟩,
      (left.mem_endsAt x i).mpr rfl,(right.mem_startsAt y j).mpr rfl⟩

structure OccurrencePorts.ProductScan (left : OccurrencePorts k n) (right : OccurrencePorts k m)
    (classify : Fin k → Nat) (memo : BridgeMemo base) where
  bridges : BridgeProducts n m
  next : BridgeMemo base
  reads : Nat
  forward : ∀ i j, (i,j) ∈ bridges.expanded.forward ↔
    base.reaches (left.edge i).2 (right.edge j).1 = true
  backward : ∀ i j, (i,j) ∈ bridges.expanded.backward ↔
    base.reaches (right.edge i).2 (left.edge j).1 = true
  fresh : memo.FreshReads (left.productProbeKeys classify right ++ right.productProbeKeys classify left) reads
  growth : next.size = memo.size+reads
  membership : ∀ key, next.contains key = true ↔ memo.contains key = true ∨
    key ∈ left.productProbeKeys classify right ++ right.productProbeKeys classify left

/-- Reuse the two physical-port directories, then fetch occurrence lists only for successful probes. -/
def OccurrencePorts.scanProducts (left : OccurrencePorts k n) (right : OccurrencePorts k m)
    (stays : base.PreservesClasses classify) (memo : BridgeMemo base) : left.ProductScan right classify memo :=
  let ahead := left.productProbeKeys classify right
  let behind := right.productProbeKeys classify left
  let forward := memo.batch ahead
  let backward := forward.next.batch behind
  ⟨⟨selectProducts left right ahead forward.values,selectProducts right left behind backward.values⟩,
    backward.next,forward.reads+backward.reads,
    fun i j => by
      simpa only [BridgeProducts.expanded,List.mem_flatMap,BridgeProduct.mem_edges] using
        selectProducts_exact left right stays memo i j,
    fun i j => by
      simpa only [BridgeProducts.expanded,List.mem_flatMap,BridgeProduct.mem_edges] using
        selectProducts_exact right left stays forward.next i j,
    by
      have count := memo.batch_append_reads (left.productProbeKeys classify right) (right.productProbeKeys classify left)
      exact count ▸ memo.batch_freshReads _,
    by rw [backward.growth,forward.growth,Nat.add_assoc],
    fun key => by rw [backward.membership,forward.membership,List.mem_append,or_assoc]⟩

theorem OccurrencePorts.scanProducts_groups_length (left : OccurrencePorts k n) (right : OccurrencePorts k m)
    (stays : base.PreservesClasses classify) (memo : BridgeMemo base) :
    (left.scanProducts right stays memo).bridges.groups.length =
      (left.productProbeKeys classify right ++ right.productProbeKeys classify left).countP
        (fun pair => base.reaches pair.1 pair.2) := by
  simp only [scanProducts,BridgeProducts.groups_length,selectProducts,SourceMemo.Batch.exact,selectedHits_map,
    List.length_map,List.countP_eq_length_filter,List.filter_append,List.length_append]

def ClassDirectory.productProbeKeys (left : ClassDirectory base classify n) (right : ClassDirectory base classify m) :
    List (Edge k) :=
  left.occurrencePorts.productProbeKeys classify right.occurrencePorts

theorem ClassDirectory.mem_productProbeKeys (left : ClassDirectory base classify n)
    (right : ClassDirectory base classify m) (x y : Fin k) :
    (x,y) ∈ left.productProbeKeys right ↔ x ∈ left.endPorts ∧ y ∈ right.startPorts ∧ classify x = classify y :=
  left.occurrencePorts.mem_productProbeKeys classify right.occurrencePorts x y

abbrev ClassDirectory.ProductScan (left : ClassDirectory base classify n) (right : ClassDirectory base classify m)
    (memo : BridgeMemo base) :=
  left.occurrencePorts.ProductScan right.occurrencePorts classify memo

def ClassDirectory.scanProducts (left : ClassDirectory base classify n) (right : ClassDirectory base classify m)
    (stays : base.PreservesClasses classify) (memo : BridgeMemo base) : left.ProductScan right memo :=
  left.occurrencePorts.scanProducts right.occurrencePorts stays memo

theorem ClassDirectory.ProductScan.noReads_iff {left : ClassDirectory base classify n}
    {right : ClassDirectory base classify m} {memo : BridgeMemo base} (scan : left.ProductScan right memo) :
    scan.reads = 0 ↔
      ∀ key ∈ left.productProbeKeys right ++ right.productProbeKeys left, memo.contains key = true := by
  obtain ⟨misses,_,count,listed⟩ := scan.fresh
  rw [← count,List.length_eq_zero_iff,List.eq_nil_iff_forall_not_mem]
  simp only [listed,not_and]
  constructor
  · intro all key candidate
    cases present : memo.contains key with
    | false => exact (all key candidate present).elim
    | true => rfl
  · intro warm key candidate absent
    rw [warm key candidate] at absent
    contradiction

/-- The old split covers a new split without reading the base when all new keys were already queried. -/
theorem ClassDirectory.ProductScan.reuse {left : ClassDirectory base classify n}
    {right : ClassDirectory base classify m} {memo : BridgeMemo base} (scan : left.ProductScan right memo)
    {u v : Nat} (newLeft : ClassDirectory base classify u) (newRight : ClassDirectory base classify v)
    (stays : base.PreservesClasses classify)
    (cover : ∀ key ∈ newLeft.productProbeKeys newRight ++ newRight.productProbeKeys newLeft,
      key ∈ left.productProbeKeys right ++ right.productProbeKeys left) :
    (newLeft.scanProducts newRight stays scan.next).reads = 0 :=
  (newLeft.scanProducts newRight stays scan.next).noReads_iff.mpr fun key used =>
    (scan.membership key).mpr (.inr (cover key used))

theorem ClassDirectory.ProductScan.link_exact {left : ClassDirectory base classify n}
    {right : ClassDirectory base classify m} {memo : BridgeMemo base} (scan : left.ProductScan right memo)
    (full : Index k (n+m)) (sameBase : full.base = base)
    (leftEdges : ∀ i, full.edges.get (i.castAdd m) = left.index.edges.get i)
    (rightEdges : ∀ j, full.edges.get (j.natAdd n) = right.index.edges.get j) :
    (scan.bridges.compile left.index.linkBoundary right.index.linkBoundary).reaches = full.link := by
  rw [scan.bridges.compile_exact]
  exact (full.link_bridgeClosure left.index right.index scan.bridges.expanded
    (left.base_eq.trans sameBase.symm) (right.base_eq.trans sameBase.symm)
    leftEdges rightEdges (fun a b => by rw [sameBase]; exact scan.forward a b)
    (fun a b => by rw [sameBase]; exact scan.backward a b)).symm

theorem Index.cast_base {a b : Nat} (same : a = b) (full : Index k a) :
    (cast (congrArg (Index k) same) full).base = full.base := by
  cases same
  rfl

theorem Index.cast_edge {a b : Nat} (same : a = b) (full : Index k a) (i : Fin b) :
    (cast (congrArg (Index k) same) full).edges.get i = full.edges.get (i.cast same.symm) := by
  cases same
  rfl

theorem Index.cast_link {a b : Nat} (same : a = b) (full : Index k a) (i j : Fin b) :
    (cast (congrArg (Index k) same) full).link i j = full.link (i.cast same.symm) (j.cast same.symm) := by
  cases same
  rfl

/-- Changing the cut preserves results when each side uses its actual slice of the same
ordered occurrence inventory. The cast preserves the original numeric ordinals. -/
theorem ClassDirectory.ProductScan.resegment_exact {left : ClassDirectory base classify n}
    {right : ClassDirectory base classify m} {memo : BridgeMemo base} (scan : left.ProductScan right memo)
    {u v : Nat} {newLeft : ClassDirectory base classify u} {newRight : ClassDirectory base classify v}
    {nextMemo : BridgeMemo base} (next : newLeft.ProductScan newRight nextMemo)
    (sameWidth : n+m = u+v) (full : Index k (n+m)) (sameBase : full.base = base)
    (leftEdges : ∀ i, full.edges.get (i.castAdd m) = left.index.edges.get i)
    (rightEdges : ∀ j, full.edges.get (j.natAdd n) = right.index.edges.get j)
    (newLeftEdges : ∀ i, full.edges.get ((i.castAdd v).cast sameWidth.symm) = newLeft.index.edges.get i)
    (newRightEdges : ∀ j, full.edges.get ((j.natAdd u).cast sameWidth.symm) = newRight.index.edges.get j)
    (i j : Fin (n+m)) :
    (scan.bridges.compile left.index.linkBoundary right.index.linkBoundary).reaches i j =
      (next.bridges.compile newLeft.index.linkBoundary newRight.index.linkBoundary).reaches
        (i.cast sameWidth) (j.cast sameWidth) := by
  let relabeled : Index k (u+v) := cast (congrArg (Index k) sameWidth) full
  have relabeledBase : relabeled.base = base := (Index.cast_base sameWidth full).trans sameBase
  have sameLeft (a : Fin u) : relabeled.edges.get (a.castAdd v) = newLeft.index.edges.get a :=
    (Index.cast_edge sameWidth full _).trans (newLeftEdges a)
  have sameRight (a : Fin v) : relabeled.edges.get (a.natAdd u) = newRight.index.edges.get a :=
    (Index.cast_edge sameWidth full _).trans (newRightEdges a)
  rw [scan.link_exact full sameBase leftEdges rightEdges,next.link_exact relabeled relabeledBase sameLeft sameRight]
  have cancel (a : Fin (n+m)) : (a.cast sameWidth).cast sameWidth.symm = a := Fin.ext rfl
  simpa only [cancel] using (Index.cast_link sameWidth full (i.cast sameWidth) (j.cast sameWidth)).symm

private def candidatePaths (hidden : Option (Fin m)) (i j : Fin (m+1)) : Bool :=
  (i == j) || (hidden.any fun a => (i == a.castSucc) && (j == Fin.last m))

private theorem candidatePaths_true (hidden : Option (Fin m)) (i j : Fin (m+1)) :
    candidatePaths hidden i j = true ↔ i = j ∨ ∃ a, hidden = some a ∧ i = a.castSucc ∧ j = Fin.last m := by
  cases hidden <;> simp [candidatePaths,Bool.or_eq_true_iff,Bool.and_eq_true_iff]

private def candidateView (hidden : Option (Fin m)) : ClosedView (m+1) where
  conflict := false
  positive := fun _ => false
  negative := fun _ => false
  reaches := candidatePaths hidden
  refl := fun i => (candidatePaths_true hidden i i).mpr (.inl rfl)
  trans := by
    intro i j l ij jl
    rcases (candidatePaths_true hidden i j).mp ij with rfl | ⟨a,ha,src,mid⟩
    · exact jl
    rcases (candidatePaths_true hidden j l).mp jl with rfl | ⟨b,_,start,_⟩
    · exact (candidatePaths_true hidden i j).mpr (.inr ⟨a,ha,src,mid⟩)
    · have bound := b.isLt
      have bad := congrArg Fin.val (mid.symm.trans start)
      change m = b.val at bad
      omega
  propagateOn := by intro _ _ impossible _; contradiction
  propagateOff := by intro _ _ impossible _; contradiction

private theorem candidateView_preserves (hidden : Option (Fin m)) (classes : Fin (m+1) → Nat)
    (allowed : ∀ i, hidden = some i → classes i.castSucc = classes (Fin.last m)) :
    (candidateView hidden).PreservesClasses classes := by
  intro a b path
  rcases (candidatePaths_true hidden a b).mp path with rfl | ⟨i,found,rfl,rfl⟩
  · rfl
  · exact allowed i found

def incomingEmpty (view : ClosedView (m+1)) : Bool :=
  !(List.finRange m).any fun i => view.reaches i.castSucc (Fin.last m)

private theorem candidateEmpty (m : Nat) :
    incomingEmpty (candidateView (none : Option (Fin m))) = true := by
  unfold incomingEmpty
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  simp only [Ne,List.any_eq_true]
  rintro ⟨i,_,hit⟩
  rcases (candidatePaths_true none i.castSucc (Fin.last m)).mp hit with same | ⟨_,found,_,_⟩
  · have bad := congrArg Fin.val same
    change i.val = m at bad
    exact (Nat.ne_of_lt i.isLt) bad
  · contradiction

private theorem candidateNonempty (i : Fin m) :
    incomingEmpty (candidateView (some i)) = false := by
  have hit : (List.finRange m).any (fun j => (candidateView (some i)).reaches j.castSucc (Fin.last m)) = true :=
    List.any_eq_true.mpr ⟨i,mem_finRange i,(candidatePaths_true _ _ _).mpr (.inr ⟨i,rfl,rfl,rfl⟩)⟩
  simp [incomingEmpty,hit]

/-- Even with certified classes, exact incoming emptiness from fixed base-path probes requires
    each same-class pair. Each witness has at most one nonreflexive path. -/
theorem incoming_empty_requires_class_pair (classes : Fin (m+1) → Nat)
    (queries : List (Fin (m+1) × Fin (m+1))) (answer : List Bool → Bool)
    (exact : ∀ view : ClosedView (m+1), view.PreservesClasses classes →
      answer (queries.map fun (i,j) => view.reaches i j) = incomingEmpty view)
    (i : Fin m) (allowed : classes i.castSucc = classes (Fin.last m)) :
    (i.castSucc,Fin.last m) ∈ queries := by
  apply Classical.byContradiction
  intro omitted
  have agrees : (queries.map fun (a,b) => (candidateView (none : Option (Fin m))).reaches a b) =
      queries.map (fun (a,b) => (candidateView (some i)).reaches a b) := by
    apply List.map_congr_left
    intro pair asked
    obtain ⟨a,b⟩ := pair
    have safe : ¬ (a = i.castSucc ∧ b = Fin.last m) := fun ⟨left,right⟩ =>
      omitted (by simpa only [left,right] using asked)
    apply Bool.eq_iff_iff.mpr
    change candidatePaths none a b = true ↔ candidatePaths (some i) a b = true
    simp [candidatePaths_true,safe]
  have noPaths := candidateView_preserves (none : Option (Fin m)) classes (by simp)
  have onePath := candidateView_preserves (some i) classes fun j found =>
    Option.some.inj found ▸ allowed
  have none := (exact (candidateView none) noPaths).trans (candidateEmpty m)
  have some := (exact (candidateView (some i)) onePath).trans (candidateNonempty i)
  rw [agrees,some] at none
  contradiction

theorem incoming_empty_requires_pair (queries : List (Fin (m+1) × Fin (m+1))) (answer : List Bool → Bool)
    (exact : ∀ view : ClosedView (m+1),
      answer (queries.map fun (i,j) => view.reaches i j) = incomingEmpty view) (i : Fin m) :
    (i.castSucc,Fin.last m) ∈ queries :=
  incoming_empty_requires_class_pair (fun _ => 0) queries answer (fun view _ => exact view) i rfl

theorem incoming_empty_class_probe_lower (classes : Fin (m+1) → Nat)
    (queries : List (Fin (m+1) × Fin (m+1))) (answer : List Bool → Bool)
    (exact : ∀ view : ClosedView (m+1), view.PreservesClasses classes →
      answer (queries.map fun (i,j) => view.reaches i j) = incomingEmpty view) :
    ((List.finRange m).filter fun i => classes i.castSucc == classes (Fin.last m)).length ≤ queries.length := by
  let candidates := (List.finRange m).filter fun i => classes i.castSucc == classes (Fin.last m)
  let required := candidates.map fun i => (i.castSucc,Fin.last m)
  have length : required.length = candidates.length := List.length_map _
  refine Nat.le_trans (Nat.le_of_eq length.symm) (nodup_length_of_subset required queries ?_ ?_)
  · simp only [required,List.Nodup,List.pairwise_map]
    exact ((finRange_distinct m).filter _).imp fun different equal => different (Fin.ext
      (congrArg (fun pair : Fin (m+1) × Fin (m+1) => pair.1.val) equal))
  · rintro pair given
    obtain ⟨i,member,rfl⟩ := List.mem_map.mp given
    have allowed : classes i.castSucc = classes (Fin.last m) :=
      beq_iff_eq.mp (List.mem_filter.mp member).2
    exact incoming_empty_requires_class_pair classes queries answer exact i allowed

/-- Filtering to the matching class attains the fixed-probe lower bound. -/
theorem incoming_empty_class_probe_upper (classes : Fin (m+1) → Nat) (view : ClosedView (m+1))
    (stays : view.PreservesClasses classes) :
    (!(((List.finRange m).filter fun i => classes i.castSucc == classes (Fin.last m)).any
      fun i => view.reaches i.castSucc (Fin.last m))) = incomingEmpty view := by
  unfold incomingEmpty
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨i,⟨member,_⟩,path⟩
    exact ⟨i,member,path⟩
  · rintro ⟨i,member,path⟩
    exact ⟨i,⟨member,stays _ _ path⟩,path⟩

theorem incoming_empty_probe_lower (queries : List (Fin (m+1) × Fin (m+1))) (answer : List Bool → Bool)
    (exact : ∀ view : ClosedView (m+1),
      answer (queries.map fun (i,j) => view.reaches i j) = incomingEmpty view) : m ≤ queries.length := by
  have bound := incoming_empty_class_probe_lower (fun _ => 0) queries answer (fun view _ => exact view)
  have all : ((List.finRange m).filter fun _ => true) = List.finRange m :=
    List.filter_eq_self.mpr (by simp)
  change ((List.finRange m).filter fun _ => true).length ≤ queries.length at bound
  simpa only [all,List.length_finRange] using bound

end CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles
