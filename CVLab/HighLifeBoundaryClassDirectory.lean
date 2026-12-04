import CVLab.HighLifeBoundaryRectangles
import Std.Data.TreeSet.Lemmas

namespace CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles

variable {k m : Nat}

/-- A classification is safe for skipping only if every base path stays in one class. -/
def ClosedView.PreservesClasses (base : ClosedView k) (classify : Fin k → Nat) : Prop :=
  ∀ i j, base.reaches i j = true → classify i = classify j

/-- The two directories index the classes of the current source and target occurrences. -/
structure ClassDirectory (base : ClosedView k) (classify : Fin k → Nat) (m : Nat) where
  index : Index k m
  private base_eq : index.base = base
  private starts : Std.TreeSet Nat
  private ends : Std.TreeSet Nat
  private starts_exact : ∀ key, starts.contains key = true ↔ ∃ i, classify (index.edges.get i).1 = key
  private ends_exact : ∀ key, ends.contains key = true ↔ ∃ i, classify (index.edges.get i).2 = key

variable {base : ClosedView k} {classify : Fin k → Nat}

def ClassDirectory.empty (base : ClosedView k) (classify : Fin k → Nat) : ClassDirectory base classify 0 :=
  have missing (f : Fin 0 → Nat) (key : Nat) : ((∅ : Std.TreeSet Nat).contains key = true) ↔ ∃ i, f i = key := by
    simp only [Std.TreeSet.contains_emptyc,Bool.false_eq_true,false_iff]
    exact fun ⟨i,_⟩ => Fin.elim0 i
  ⟨compile base [],rfl,∅,∅,missing _,missing _⟩

def ClassDirectory.skipIncoming (p : ClassDirectory base classify m) (edge : Edge k) : Bool :=
  !p.ends.contains (classify edge.1)

def ClassDirectory.skipOutgoing (p : ClassDirectory base classify m) (edge : Edge k) : Bool :=
  !p.starts.contains (classify edge.2)

theorem ClassDirectory.skipIncoming_iff (p : ClassDirectory base classify m) (edge : Edge k) :
    p.skipIncoming edge = true ↔ ∀ i, classify (p.index.edges.get i).2 ≠ classify edge.1 := by
  simp only [skipIncoming,Bool.not_eq_true',Bool.eq_false_iff,Ne,p.ends_exact,not_exists]

theorem ClassDirectory.skipOutgoing_iff (p : ClassDirectory base classify m) (edge : Edge k) :
    p.skipOutgoing edge = true ↔ ∀ i, classify (p.index.edges.get i).1 ≠ classify edge.2 := by
  simp only [skipOutgoing,Bool.not_eq_true',Bool.eq_false_iff,Ne,p.starts_exact,not_exists]

private theorem ClassDirectory.incoming_empty (p : ClassDirectory base classify m)
    (stays : base.PreservesClasses classify) (edge : Edge k) (skip : p.skipIncoming edge = true)
    (i : Fin m) : p.index.incoming edge i = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  have edgePath : base.reaches (p.index.edges.get i).2 edge.1 = true := by
    simpa only [Index.incoming,p.base_eq] using hit
  exact (p.skipIncoming_iff edge).mp skip i (stays _ _ edgePath)

private theorem ClassDirectory.outgoing_empty (p : ClassDirectory base classify m)
    (stays : base.PreservesClasses classify) (edge : Edge k) (skip : p.skipOutgoing edge = true)
    (i : Fin m) : p.index.outgoing edge i = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  have edgePath : base.reaches edge.2 (p.index.edges.get i).1 = true := by
    simpa only [Index.outgoing,p.base_eq] using hit
  exact (p.skipOutgoing_iff edge).mp skip i (stays _ _ edgePath).symm

private theorem extend_directory (seen : Std.TreeSet Nat) (old : Fin m → Nat)
    (exact : ∀ key, seen.contains key = true ↔ ∃ i, old i = key)
    (last : Nat) (next : Fin (m+1) → Nat) (prior : ∀ i, next i.castSucc = old i)
    (final : next (Fin.last m) = last) (key : Nat) :
    (seen.insert last).contains key = true ↔ ∃ i, next i = key := by
  simp only [Std.TreeSet.contains_insert,Bool.or_eq_true_iff,beq_iff_eq,Std.compare_eq_iff_eq,exact]
  constructor
  · rintro (same | ⟨i,seen⟩)
    · exact ⟨Fin.last m,final.trans same⟩
    · exact ⟨i.castSucc,(prior i).trans seen⟩
  · rintro ⟨i,seen⟩
    induction i using Fin.lastCases with
    | last => exact .inl (final.symm.trans seen)
    | cast i => exact .inr ⟨i,(prior i).symm.trans seen⟩

/-- The scheduled base path reads for this update. A skipped direction allocates no seed vector. -/
def ClassDirectory.baseReads (p : ClassDirectory base classify m) (edge : Edge k) : Nat :=
  (if p.skipIncoming edge then 0 else m) + (if p.skipOutgoing edge then 0 else m)

def ClassDirectory.push (p : ClassDirectory base classify m)
    (stays : base.PreservesClasses classify) (edge : Edge k) : ClassDirectory base classify (m+1) :=
  let updated := p.index.pushWithEmpty edge (p.skipIncoming edge) (p.skipOutgoing edge)
    (p.incoming_empty stays edge) (p.outgoing_empty stays edge)
  ⟨updated,p.base_eq,p.starts.insert (classify edge.1),p.ends.insert (classify edge.2),
    extend_directory _ _ p.starts_exact _ _ (fun i => by simp [updated]) (by simp [updated]),
    extend_directory _ _ p.ends_exact _ _ (fun i => by simp [updated]) (by simp [updated])⟩

theorem ClassDirectory.push_exact (p : ClassDirectory base classify m)
    (stays : base.PreservesClasses classify) (edge : Edge k) :
    (p.push stays edge).index.view = (p.index.pushView edge).view :=
  p.index.pushWithEmpty_view edge (p.skipIncoming edge) (p.skipOutgoing edge)
    (p.incoming_empty stays edge) (p.outgoing_empty stays edge)

theorem ClassDirectory.push_checkpoint (p : ClassDirectory base classify m)
    (stays : base.PreservesClasses classify) (edge : Edge k) :
    (p.push stays edge).index.checkpoint = p.index.push edge :=
  p.index.pushWithEmpty_checkpoint edge (p.skipIncoming edge) (p.skipOutgoing edge)
    (p.incoming_empty stays edge) (p.outgoing_empty stays edge)

theorem ClassDirectory.push_bits_le (p : ClassDirectory base classify m)
    (stays : base.PreservesClasses classify) (edge : Edge k) :
    (p.push stays edge).index.linkBits ≤ p.index.linkBits + p.baseReads edge := by
  have bound := p.index.pushWithEmpty_bits_le edge (p.skipIncoming edge) (p.skipOutgoing edge)
    (p.incoming_empty stays edge) (p.outgoing_empty stays edge)
  change (p.push stays edge).index.linkBits ≤ _ at bound
  simpa only [ClassDirectory.baseReads,Nat.add_assoc] using bound

theorem ClassDirectory.push_no_payload (p : ClassDirectory base classify m)
    (stays : base.PreservesClasses classify) (edge : Edge k) (noIn : p.skipIncoming edge = true)
    (noOut : p.skipOutgoing edge = true) :
    (p.push stays edge).index.linkBits = p.index.linkBits := by
  exact p.index.pushWithEmpty_zero_bits edge (p.skipIncoming edge) (p.skipOutgoing edge)
    (p.incoming_empty stays edge) (p.outgoing_empty stays edge) noIn noOut

/-- Class key counts are independent of the number of logical ports. -/
def ClassDirectory.classCounts (p : ClassDirectory base classify m) : Nat × Nat :=
  (p.starts.size,p.ends.size)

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

/-- With only a fixed list of base-path probes, an exact incoming-emptiness test must inspect every
    old-to-fresh candidate. The witnesses are closed relations with at most one nonreflexive pair. -/
theorem incoming_empty_requires_pair (queries : List (Fin (m+1) × Fin (m+1))) (answer : List Bool → Bool)
    (exact : ∀ view : ClosedView (m+1),
      answer (queries.map fun (i,j) => view.reaches i j) = incomingEmpty view) (i : Fin m) :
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
  have none := (exact (candidateView (none : Option (Fin m)))).trans (candidateEmpty m)
  have some := (exact (candidateView (some i))).trans (candidateNonempty i)
  rw [agrees,some] at none
  contradiction

theorem incoming_empty_probe_lower (queries : List (Fin (m+1) × Fin (m+1))) (answer : List Bool → Bool)
    (exact : ∀ view : ClosedView (m+1),
      answer (queries.map fun (i,j) => view.reaches i j) = incomingEmpty view) : m ≤ queries.length := by
  let required := (List.finRange m).map fun i => (i.castSucc,Fin.last m)
  have length : required.length = m := by simp [required]
  refine Nat.le_trans (Nat.le_of_eq length.symm) (nodup_length_of_subset required queries ?_ ?_)
  · simp only [required,List.Nodup,List.pairwise_map]
    exact (finRange_distinct m).imp fun different equal => different (Fin.ext
      (congrArg (fun pair : Fin (m+1) × Fin (m+1) => pair.1.val) equal))
  · rintro pair given
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp given
    exact incoming_empty_requires_pair queries answer exact i

end CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles
