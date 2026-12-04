import CVLab.FiniteCutDetour

namespace CVLab.FiniteCapacityFlow.CutReuse

variable {n source sink : Nat} {base reduced : List WeightedArc}

/-- A decomposition of the capacity difference with enough original slots to hold the compact changes.
The retained inventory is a thunk because its reference list may be much larger than the changes. -/
structure BatchDecrease (n : Nat) (base reduced : List WeightedArc) where
  kept : Thunk (List WeightedArc)
  removed : List WeightedArc
  padding : Nat
  keptBounded : ∀ a ∈ kept.get, a.bounded n
  removedBounded : ∀ a ∈ removed, a.bounded n
  reducedBounded : ∀ a ∈ reduced, a.bounded n
  length_eq : kept.get.length+padding+removed.length = base.length
  reducedLength : reduced.length = base.length
  before_eq : Network.ofArcs n base = Network.ofArcs n (kept.get++removed)
  after_eq : Network.ofArcs n reduced = Network.ofArcs n kept.get

theorem BatchDecrease.capacity (edit : BatchDecrease n base reduced) (i j : Nat) :
    (Network.ofArcs n base).capacity i j =
      (Network.ofArcs n reduced).capacity i j+(Network.ofArcs n edit.removed).capacity i j := by
  rw [edit.before_eq,edit.after_eq,Network.capacity_ofArcs_append n _ _ edit.keptBounded]

/-- A decrease with two positive directed entries cannot be represented by one single-arc edit.
The two entries may be opposite orientations of the same undirected pair. -/
theorem BatchDecrease.no_single (edit : BatchDecrease n base reduced) (i j u v : Nat)
    (different : (i,j) ≠ (u,v))
    (first : 0 < (Network.ofArcs n edit.removed).capacity i j)
    (second : 0 < (Network.ofArcs n edit.removed).capacity u v) :
    ¬ Nonempty (DecreaseEdit n base reduced) := by
  rintro ⟨single⟩
  have atFirst := edit.capacity i j
  have atSecond := edit.capacity u v
  have singleFirst := single.capacity i j
  have singleSecond := single.capacity u v
  rw [Network.capacity_singleArc n _ single.bounded] at singleFirst singleSecond
  have hitFirst : single.removed.tail = i ∧ single.removed.head = j := by
    by_cases same : single.removed.tail = i ∧ single.removed.head = j
    · exact same
    · rw [if_neg same] at singleFirst
      omega
  have hitSecond : single.removed.tail = u ∧ single.removed.head = v := by
    by_cases same : single.removed.tail = u ∧ single.removed.head = v
    · exact same
    · rw [if_neg same] at singleSecond
      omega
  exact different (Prod.ext (hitFirst.1.symm.trans hitSecond.1) (hitFirst.2.symm.trans hitSecond.2))

/-- Transport a session through capacity and occurrence-count equality without changing its runtime state. -/
@[inline] private def Session.rebaseInventory (session : Session n base source sink)
    (bounded : ∀ a ∈ reduced, a.bounded n) (same : Network.ofArcs n base = Network.ofArcs n reduced)
    (length : reduced.length = base.length) : Session n reduced source sink := by
  refine ⟨bounded,session.sourceBound,session.sinkBound,session.distinct,
    session.rows.rebaseNetwork n session.bounded bounded same,session.run,
    same ▸ session.conserved,session.symmetric,session.keysBounded,session.terminal,session.closed,
    length.symm ▸ session.slots_le,session.minimum,?_⟩
  rw [session.minimum_exact,same,Network.cutCost_ofArcs n _ bounded]

-- These padded lists are reference inventories. Keep their construction behind the thunk.
@[noinline] private def ledger (kept : Thunk (List WeightedArc)) (u v padding : Nat)
    (pending : List WeightedArc) (_ : Unit) : List WeightedArc :=
  kept.get ++ List.replicate padding ⟨u,v,0⟩ ++ pending

private theorem ledger_bounded (kept : Thunk (List WeightedArc)) {u v padding : Nat} {pending : List WeightedArc}
    (core : ∀ a ∈ kept.get, a.bounded n) (tail : ∀ a ∈ pending, a.bounded n) (uBound : u < n) (vBound : v < n) :
    ∀ a ∈ ledger kept u v padding pending (), a.bounded n := by
  intro a used
  simp only [ledger,List.mem_append,List.append_assoc] at used
  rcases used with main | pad | rest
  · exact core a main
  · rw [(List.mem_replicate.mp pad).2]
    exact ⟨uBound,vBound⟩
  · exact tail a rest

private theorem padding_capacity (u v k : Nat) (bounded : (⟨u,v,0⟩ : WeightedArc).bounded n) (i j : Nat) :
    (Network.ofArcs n (List.replicate k ⟨u,v,0⟩)).capacity i j = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ,Network.capacity_ofArcs_cons n _ _ bounded,ih]
    split <;> rfl

private theorem ledger_network (kept : Thunk (List WeightedArc)) (u v k : Nat) (pending : List WeightedArc)
    (core : ∀ a ∈ kept.get, a.bounded n) (neutral : (⟨u,v,0⟩ : WeightedArc).bounded n) :
    Network.ofArcs n (ledger kept u v k pending ()) = Network.ofArcs n (kept.get++pending) := by
  apply SparseNetwork.dense_ext (by simp [Network.size_ofArcs]) (Network.square_ofArcs _ _) (Network.square_ofArcs _ _)
  intro i j _ _
  simp only [ledger,List.append_assoc]
  rw [Network.capacity_ofArcs_append n _ _ core,Network.capacity_ofArcs_append n _ _ core,
    Network.capacity_ofArcs_append n _ _ (fun a h => (List.mem_replicate.mp h).2 ▸ neutral),
    padding_capacity u v k neutral,Nat.zero_add]

/-- Apply each compact directed change to the inherited residual and neighbor rows. -/
private def sweep (kept : Thunk (List WeightedArc)) (core : ∀ a ∈ kept.get, a.bounded n) :
    (pending : List WeightedArc) → (pad : Nat) → (∀ a ∈ pending, a.bounded n) →
      Session n (ledger kept source sink pad pending ()) source sink →
      Session n (ledger kept source sink (pad+pending.length) [] ()) source sink
  | [],pad,_,session => session
  | a::rest,pad,bounded,session => by
    have head := bounded a List.mem_cons_self
    have tail : ∀ b ∈ rest, b.bounded n := fun b h => bounded b (List.mem_cons_of_mem _ h)
    have neutral : (⟨source,sink,0⟩ : WeightedArc).bounded n := ⟨session.sourceBound,session.sinkBound⟩
    let before : Thunk (List WeightedArc) := ⟨ledger kept source sink pad (a::rest)⟩
    let after : Thunk (List WeightedArc) := ⟨ledger kept source sink (pad+1) rest⟩
    let edit : DecreaseEdit n before.get after.get := by
      refine ⟨a,head,ledger_bounded kept core tail neutral.1 neutral.2,?_,?_⟩
      · change (ledger kept source sink (pad+1) rest ()).length =
          (ledger kept source sink pad (a::rest) ()).length
        simp [ledger]
        omega
      · intro i j
        change (Network.ofArcs n (ledger kept source sink pad (a::rest) ())).capacity i j = _
        have beforeEq := ledger_network kept source sink pad (a::rest) core neutral
        have afterEq := ledger_network kept source sink (pad+1) rest core neutral
        change (Network.ofArcs n (ledger kept source sink pad (a::rest) ())).capacity i j =
          (Network.ofArcs n (ledger kept source sink (pad+1) rest ())).capacity i j+(Network.ofArcs n [a]).capacity i j
        rw [beforeEq,afterEq,Network.capacity_ofArcs_append n _ _ core,Network.capacity_ofArcs_append n _ _ core,
          Network.capacity_ofArcs_cons n a rest head,Network.capacity_singleArc n _ head]
        omega
    have total : (pad+1)+rest.length = pad+(a::rest).length := by simp; omega
    exact total ▸ sweep kept core rest (pad+1) tail (session.decreaseDeferred before after edit)

/-- Solve a batch by replaying one warm edit per compact arc and installing the certified final inventory. -/
@[inline] def Session.decreaseBatch (session : Session n base source sink) (edit : BatchDecrease n base reduced) :
    Session n reduced source sink := by
  let kept := edit.kept
  let pad := edit.padding
  let pending := edit.removed
  have neutral : (⟨source,sink,0⟩ : WeightedArc).bounded n := ⟨session.sourceBound,session.sinkBound⟩
  let seed := session.rebaseInventory (ledger_bounded kept edit.keptBounded edit.removedBounded neutral.1 neutral.2)
    (edit.before_eq.trans (ledger_network kept source sink pad pending edit.keptBounded neutral).symm)
    (by simpa only [ledger,List.length_append,List.length_replicate] using edit.length_eq)
  let final := sweep kept edit.keptBounded pending pad edit.removedBounded seed
  have capacity := ledger_network kept source sink (pad+pending.length) [] edit.keptBounded neutral
  rw [List.append_nil] at capacity
  exact final.rebaseInventory edit.reducedBounded (capacity.trans edit.after_eq.symm) (by
    calc
      reduced.length = base.length := edit.reducedLength
      _ = kept.get.length+pad+pending.length := edit.length_eq.symm
      _ = _ := by simp [ledger]; omega)

end CVLab.FiniteCapacityFlow.CutReuse
