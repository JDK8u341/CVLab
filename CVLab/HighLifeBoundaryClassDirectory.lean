import CVLab.HighLifeBoundaryRectangles
import Std.Data.TreeMap.Lemmas

namespace CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles

open CVLab.FiniteReachability

variable {k m : Nat}

/-- A classification is safe for skipping only if every base path stays in one class. -/
def ClosedView.PreservesClasses (base : ClosedView k) (classify : Fin k → Nat) : Prop :=
  ∀ i j, base.reaches i j = true → classify i = classify j

private def entriesOf (table : Std.TreeMap Nat (List Nat)) (key : Nat) : List Nat :=
  (table[key]?).getD []

/-- Buckets store permanent occurrence numbers, so appending never renumbers the old lists. -/
private structure OrdinalBuckets {m : Nat} (tag : Fin m → Nat) where
  table : Std.TreeMap Nat (List Nat)
  exact : ∀ key j, j ∈ entriesOf table key ↔ ∃ i, i.val = j ∧ tag i = key
  ordered : ∀ key, (entriesOf table key).Pairwise (fun a b => b < a)

private def OrdinalBuckets.empty (tag : Fin 0 → Nat) : OrdinalBuckets tag where
  table := ∅
  exact := by
    intro key j
    simp only [entriesOf,Std.TreeMap.getElem?_emptyc,Option.getD_none,List.not_mem_nil,false_iff]
    rintro ⟨i,_⟩
    exact Fin.elim0 i
  ordered := by intro key; simp [entriesOf]

private theorem entriesOf_insert (table : Std.TreeMap Nat (List Nat)) (key new j : Nat) :
    entriesOf (table.insert new (j :: entriesOf table new)) key =
      if new = key then j :: entriesOf table key else entriesOf table key := by
  by_cases same : new = key
  · subst new
    simp [entriesOf]
  · simp [entriesOf,Std.TreeMap.getElem?_insert,Std.compare_eq_iff_eq,same]

private def OrdinalBuckets.extend {tag : Fin m → Nat} (old : OrdinalBuckets tag)
    (next : Fin (m+1) → Nat) (prior : ∀ i, next i.castSucc = tag i) : OrdinalBuckets next where
  table := old.table.insert (next (Fin.last m)) (m :: entriesOf old.table (next (Fin.last m)))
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

private def OrdinalBuckets.indices {tag : Fin m → Nat} (buckets : OrdinalBuckets tag) (key : Nat) :
    List (Fin m) :=
  (entriesOf buckets.table key).pmap (fun j h => ⟨j,h⟩) (fun j found => by
    obtain ⟨i,rfl,_⟩ := (buckets.exact key j).mp found
    exact i.isLt)

private theorem OrdinalBuckets.mem_indices {tag : Fin m → Nat} (buckets : OrdinalBuckets tag)
    (key : Nat) (i : Fin m) : i ∈ buckets.indices key ↔ tag i = key := by
  unfold indices
  rw [List.mem_pmap]
  constructor
  · rintro ⟨j,found,same⟩
    obtain ⟨idx,num,belongs⟩ := (buckets.exact key j).mp found
    have ident : idx = i := Fin.ext (num.trans (congrArg Fin.val same))
    exact ident ▸ belongs
  · intro belongs
    exact ⟨i.val,(buckets.exact key i.val).mpr ⟨i,rfl,belongs⟩,rfl⟩

private theorem OrdinalBuckets.indices_ordered {tag : Fin m → Nat} (buckets : OrdinalBuckets tag)
    (key : Nat) : (buckets.indices key).Pairwise (fun a b => b.val < a.val) := by
  unfold indices
  rw [List.pairwise_pmap]
  exact (buckets.ordered key).imp (fun lt _ _ => lt)

private theorem OrdinalBuckets.indices_length_le {tag : Fin m → Nat} (buckets : OrdinalBuckets tag)
    (key : Nat) : (buckets.indices key).length ≤ m := by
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

variable {base : ClosedView k} {classify : Fin k → Nat}

def ClassDirectory.empty (base : ClosedView k) (classify : Fin k → Nat) : ClassDirectory base classify 0 :=
  ⟨compile base [],rfl,OrdinalBuckets.empty _,OrdinalBuckets.empty _⟩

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
    p.ends.extend _ (fun i => by simp [updated])⟩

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

private def selectedHits (ordinals : List (Fin m)) (bits : List Bool) : List (Fin m) :=
  (ordinals.zip bits).filterMap fun (i,bit) => if bit then some i else none

private theorem selectedHits_map (ordinals : List (Fin m)) (read : Fin m → Bool) :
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
