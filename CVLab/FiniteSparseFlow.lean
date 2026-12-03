import CVLab.FiniteCapacityBound
import CVLab.PersistentFlowNeighbors
import Std.Data.TreeMap.Lemmas

namespace CVLab.FiniteCapacityFlow

open Std

/-- A residual network with a fixed set of ordered slots, including each reverse slot. -/
structure SparseNetwork where
  size : Nat
  slots : TreeMap Arc Nat

def SparseNetwork.capacity (net : SparseNetwork) (i j : Nat) : Nat := net.slots.getD (i,j) 0

def SparseNetwork.slotCount (net : SparseNetwork) : Nat := net.slots.size

private def SparseNetwork.addArc (net : SparseNetwork) (a : WeightedArc) : SparseNetwork :=
  let slots := net.slots.insert (a.tail,a.head) (net.capacity a.tail a.head+a.capacity)
  ⟨net.size,slots.insertIfNew (a.head,a.tail) 0⟩

/-- Parallel input arcs share the same accumulator. Explicit reverse slots start at zero. -/
def SparseNetwork.ofArcs (size : Nat) (arcs : List WeightedArc) : SparseNetwork :=
  arcs.foldr (fun a net => net.addArc a) ⟨size,∅⟩

@[simp] theorem SparseNetwork.size_ofArcs (n : Nat) (arcs : List WeightedArc) :
    (ofArcs n arcs).size = n := by
  induction arcs with
  | nil => rfl
  | cons a rest ih => exact ih

private theorem SparseNetwork.addArc_mem (net : SparseNetwork) (a : WeightedArc) (p : Arc) :
    p ∈ (net.addArc a).slots ↔ flipArc (a.tail,a.head) = p ∨ (a.tail,a.head) = p ∨ p ∈ net.slots := by
  simp [SparseNetwork.addArc,TreeMap.mem_insertIfNew,TreeMap.mem_insert,compare_eq_iff_eq,flipArc]

private theorem SparseNetwork.addArc_capacity (net : SparseNetwork) (a : WeightedArc) (i j : Nat) :
    (net.addArc a).capacity i j = net.capacity i j + (if a.tail = i ∧ a.head = j then a.capacity else 0) := by
  let updated := net.slots.insert (a.tail,a.head) (net.capacity a.tail a.head+a.capacity)
  unfold SparseNetwork.addArc SparseNetwork.capacity
  change (updated.insertIfNew (a.head,a.tail) 0).getD (i,j) 0 = _
  simp only [TreeMap.getD_insertIfNew,compare_eq_iff_eq]
  have keep : (if (a.head,a.tail) = (i,j) ∧ (a.head,a.tail) ∉ updated then 0 else updated.getD (i,j) 0) =
      updated.getD (i,j) 0 := by
    split
    · rename_i h
      exact (TreeMap.getD_eq_fallback (h.1 ▸ h.2)).symm
    · rfl
  rw [keep]
  unfold updated
  simp only [TreeMap.getD_insert,compare_eq_iff_eq,Prod.mk.injEq]
  split
  · next h => rw [h.1,h.2]; rfl
  · simp

theorem SparseNetwork.slots_ofArcs_le (n : Nat) (arcs : List WeightedArc) :
    (ofArcs n arcs).slotCount ≤ 2*arcs.length := by
  induction arcs with
  | nil => simp [ofArcs,SparseNetwork.slotCount]
  | cons a rest ih =>
    let smaller := ofArcs n rest
    let table := smaller.slots.insert (a.tail,a.head) (smaller.capacity a.tail a.head+a.capacity)
    have left := TreeMap.size_insert_le (t := smaller.slots) (k := (a.tail,a.head))
      (v := smaller.capacity a.tail a.head+a.capacity)
    have right := TreeMap.size_insertIfNew_le (t := table) (k := (a.head,a.tail)) (v := 0)
    change (table.insertIfNew (a.head,a.tail) 0).size ≤ 2*(rest.length+1)
    change table.size ≤ smaller.slots.size+1 at left
    change smaller.slots.size ≤ 2*rest.length at ih
    omega

def SparseNetwork.Symmetric (net : SparseNetwork) : Prop :=
  ∀ a : Arc, a ∈ net.slots → flipArc a ∈ net.slots

def SparseNetwork.KeysBounded (net : SparseNetwork) : Prop :=
  ∀ p ∈ net.slots, p.1 < net.size ∧ p.2 < net.size

private theorem SparseNetwork.ofArcs_symmetric (n : Nat) (arcs : List WeightedArc) :
    (ofArcs n arcs).Symmetric := by
  induction arcs with
  | nil => intro a h; simp [ofArcs] at h
  | cons a rest ih =>
    intro p hp
    change p ∈ ((ofArcs n rest).addArc a).slots at hp
    change flipArc p ∈ ((ofArcs n rest).addArc a).slots
    rw [SparseNetwork.addArc_mem] at hp ⊢
    rcases hp with rfl | rfl | existing
    · exact .inr (.inl rfl)
    · exact .inl rfl
    · exact .inr (.inr (ih p existing))

private theorem SparseNetwork.addArc_bounded (net : SparseNetwork) (a : WeightedArc) (old : net.KeysBounded)
    (inside : a.bounded net.size) : (net.addArc a).KeysBounded := by
  intro p used
  rcases (net.addArc_mem a p).mp used with rfl | rfl | present
  · exact ⟨inside.2,inside.1⟩
  · exact inside
  · exact old p present

theorem SparseNetwork.ofArcs_bounded (n : Nat) (arcs : List WeightedArc) (bounded : ∀ a ∈ arcs, a.bounded n) :
    (ofArcs n arcs).KeysBounded := by
  induction arcs with
  | nil => intro p used; simp [ofArcs] at used
  | cons a rest ih =>
    apply (ofArcs n rest).addArc_bounded a (ih (fun b used => bounded b (List.mem_cons_of_mem _ used)))
    simpa using bounded a List.mem_cons_self

theorem SparseNetwork.capacity_outside (net : SparseNetwork) (valid : net.KeysBounded) {i j : Nat}
    (outside : ¬ (i < net.size ∧ j < net.size)) : net.capacity i j = 0 :=
  TreeMap.getD_eq_fallback (fun hit => outside (valid (i,j) hit))

/-- Physically remove a zero-capacity pair. Both directions are removed together. -/
def SparseNetwork.erasePair (net : SparseNetwork) (u v : Nat) : SparseNetwork :=
  ⟨net.size,(net.slots.erase (u,v)).erase (v,u)⟩

theorem SparseNetwork.erasePair_capacity (net : SparseNetwork) {u v : Nat}
    (forward : net.capacity u v = 0) (reverse : net.capacity v u = 0) (i j : Nat) :
    (net.erasePair u v).capacity i j = net.capacity i j := by
  simp only [erasePair,capacity,TreeMap.getD_erase,compare_eq_iff_eq,Prod.mk.injEq]
  split
  · rename_i equal
    obtain ⟨rfl,rfl⟩ := equal
    exact reverse.symm
  · split
    · rename_i equal
      obtain ⟨rfl,rfl⟩ := equal
      exact forward.symm
    · rfl

theorem SparseNetwork.erasePair_symmetric (net : SparseNetwork) (u v : Nat) (valid : net.Symmetric) :
    (net.erasePair u v).Symmetric := by
  intro p used
  rcases p with ⟨i,j⟩
  simp only [erasePair,TreeMap.mem_erase,ne_eq,compare_eq_iff_eq,Prod.mk.injEq,flipArc] at used ⊢
  exact ⟨fun h => used.2.1 ⟨h.2,h.1⟩,fun h => used.1 ⟨h.2,h.1⟩,valid (i,j) used.2.2⟩

theorem SparseNetwork.erasePair_bounded (net : SparseNetwork) (u v : Nat) (valid : net.KeysBounded) :
    (net.erasePair u v).KeysBounded := by
  intro p used
  exact valid p (TreeMap.mem_of_mem_erase (TreeMap.mem_of_mem_erase used))

theorem SparseNetwork.erasePair_slots (net : SparseNetwork) (u v : Nat) :
    (net.erasePair u v).slotCount ≤ net.slotCount :=
  Nat.le_trans TreeMap.size_erase_le TreeMap.size_erase_le

/-- Dense materialization for comparison in proofs and diagnostics. -/
def SparseNetwork.dense (net : SparseNetwork) : Network := Network.ofFn net.size net.capacity

@[simp] theorem SparseNetwork.dense_size (net : SparseNetwork) : net.dense.size = net.size :=
  Network.size_ofFn ..

theorem SparseNetwork.dense_square (net : SparseNetwork) : net.dense.Square :=
  @Network.square_ofFn net.size net.capacity

theorem SparseNetwork.dense_capacity (net : SparseNetwork) {i j : Nat}
    (insideI : i < net.size) (insideJ : j < net.size) : net.dense.capacity i j = net.capacity i j :=
  Network.capacity_ofFn _ _ insideI insideJ

theorem SparseNetwork.dense_ext {x y : Network} (size : x.size = y.size) (squareX : x.Square) (squareY : y.Square)
    (values : ∀ i j, i < x.size → j < x.size → x.capacity i j = y.capacity i j) : x = y := by
  have eqRows : x.rows = y.rows := by
    apply Array.ext size
    intro i hx hy
    have rowX : x.rows[i]? = some x.rows[i] := by simp [getElem?_def,hx]
    have rowY : y.rows[i]? = some y.rows[i] := by simp [getElem?_def,hy]
    have widthX := squareX rowX
    have widthY := squareY rowY
    apply Array.ext (widthX.trans (size.trans widthY.symm))
    intro j jx jy
    have eq := values i j hx (widthX ▸ jx)
    simpa [Network.capacity,rowX,rowY,getElem?_def,jx,jy] using eq
  cases x; cases y; cases eqRows; rfl

theorem SparseNetwork.erasePair_dense (net : SparseNetwork) {u v : Nat}
    (forward : net.capacity u v = 0) (reverse : net.capacity v u = 0) : (net.erasePair u v).dense = net.dense := by
  apply dense_ext (x := (net.erasePair u v).dense) (y := net.dense) (by simp [erasePair])
    (net.erasePair u v).dense_square net.dense_square
  intro i j hi hj
  have left : i < net.size := by simpa [erasePair] using hi
  have right : j < net.size := by simpa [erasePair] using hj
  exact ((net.erasePair u v).dense_capacity left right).trans
    ((net.erasePair_capacity forward reverse i j).trans (net.dense_capacity left right).symm)

private theorem SparseNetwork.capacity_ofArcs (n : Nat) (arcs : List WeightedArc)
    (bounded : ∀ a ∈ arcs, a.bounded n) (i j : Nat) (hi : i < n) (hj : j < n) :
    (ofArcs n arcs).capacity i j = (Network.ofArcs n arcs).capacity i j := by
  induction arcs with
  | nil =>
    change (∅ : TreeMap Arc Nat).getD (i,j) 0 = (Network.ofFn n (fun _ _ => 0)).capacity i j
    rw [Network.capacity_ofFn _ _ hi hj]
    simp
  | cons a rest ih =>
    change ((ofArcs n rest).addArc a).capacity i j = (Network.ofArcs n (a::rest)).capacity i j
    rw [SparseNetwork.addArc_capacity,Network.capacity_ofArcs_cons n a rest (bounded a List.mem_cons_self),
      ih (fun b used => bounded b (List.mem_cons_of_mem _ used))]

theorem SparseNetwork.dense_ofArcs (n : Nat) (arcs : List WeightedArc) (bounded : ∀ a ∈ arcs, a.bounded n) :
    (ofArcs n arcs).dense = Network.ofArcs n arcs := by
  apply SparseNetwork.dense_ext (by simp [Network.size_ofArcs]) (SparseNetwork.dense_square _) (@Network.square_ofArcs n arcs)
  intro i j hi hj
  simp only [SparseNetwork.dense_size,SparseNetwork.size_ofArcs] at hi hj
  rw [SparseNetwork.dense_capacity _ (by simpa) (by simpa)]
  exact SparseNetwork.capacity_ofArcs n arcs bounded i j hi hj


/-- Updating a residual slot only changes the value. The set of keys is fixed after compilation. -/
private def SparseNetwork.replace (net : SparseNetwork) (p : Arc) (amount : Nat) : SparseNetwork :=
  if p ∈ net.slots then ⟨net.size,net.slots.insert p amount⟩ else net

@[simp] private theorem SparseNetwork.replace_size (net : SparseNetwork) (p : Arc) (amount : Nat) :
    (net.replace p amount).size = net.size := by simp [SparseNetwork.replace]; split <;> rfl

@[simp] private theorem SparseNetwork.replace_mem (net : SparseNetwork) (p q : Arc) (amount : Nat) :
    q ∈ (net.replace p amount).slots ↔ q ∈ net.slots := by
  by_cases yes : p ∈ net.slots
  · simp only [SparseNetwork.replace,if_pos yes,TreeMap.mem_insert,compare_eq_iff_eq]
    exact ⟨fun h => h.elim (fun same => same ▸ yes) id,Or.inr⟩
  · simp [SparseNetwork.replace,yes]

@[simp] private theorem SparseNetwork.replace_count (net : SparseNetwork) (p : Arc) (amount : Nat) :
    (net.replace p amount).slotCount = net.slotCount := by
  by_cases yes : p ∈ net.slots
  · have hit : net.slots.contains p = true := yes
    simp [SparseNetwork.replace,SparseNetwork.slotCount,yes,TreeMap.size_insert,hit]
  · simp [SparseNetwork.replace,yes]

private theorem SparseNetwork.replace_capacity (net : SparseNetwork) {p : Arc} (present : p ∈ net.slots)
    (amount : Nat) (q : Arc) :
    (net.replace p amount).capacity q.1 q.2 = if p = q then amount else net.capacity q.1 q.2 := by
  cases q
  simp [SparseNetwork.replace,SparseNetwork.capacity,present,TreeMap.getD_insert,compare_eq_iff_eq]

/-- Subtract capacity from one existing slot, retaining its address and its reverse slot. -/
def SparseNetwork.reduce (net : SparseNetwork) (change : WeightedArc) : SparseNetwork :=
  if change.capacity = 0 then net
  else net.replace (change.tail,change.head) (net.capacity change.tail change.head-change.capacity)

@[simp] theorem SparseNetwork.reduce_size (net : SparseNetwork) (change : WeightedArc) :
    (net.reduce change).size = net.size := by
  unfold reduce
  split <;> simp

@[simp] theorem SparseNetwork.reduce_slots (net : SparseNetwork) (change : WeightedArc) :
    (net.reduce change).slotCount = net.slotCount := by
  unfold reduce
  split <;> simp

theorem SparseNetwork.reduce_symmetric (net : SparseNetwork) (change : WeightedArc) (symmetry : net.Symmetric) :
    (net.reduce change).Symmetric := by
  unfold reduce
  split
  · exact symmetry
  · intro p used
    simpa only [replace_mem] using symmetry p (by simpa only [replace_mem] using used)

theorem SparseNetwork.reduce_bounded (net : SparseNetwork) (change : WeightedArc) (old : net.KeysBounded) :
    (net.reduce change).KeysBounded := by
  unfold reduce
  split
  · exact old
  · intro p used
    simpa only [replace_size] using old p (by simpa only [replace_mem] using used)

theorem SparseNetwork.reduce_capacity (net : SparseNetwork) (c : WeightedArc) (i j : Nat) :
    (net.reduce c).capacity i j = net.capacity i j-(if c.tail = i ∧ c.head = j then c.capacity else 0) := by
  unfold reduce
  by_cases zero : c.capacity = 0
  · simp [zero]
  rw [if_neg zero]
  by_cases present : (c.tail,c.head) ∈ net.slots
  · simpa only [Prod.mk.injEq] using (net.replace_capacity present (net.capacity c.tail c.head-c.capacity) (i,j)).trans
      (by by_cases same : (c.tail,c.head) = (i,j)
          · obtain ⟨a,b⟩ := Prod.mk.inj same
            simp [a,b]
          · have other : ¬(c.tail = i ∧ c.head = j) := fun h => same (Prod.ext h.1 h.2)
            simp [same,other])
  · rw [replace,if_neg present]
    by_cases same : c.tail = i ∧ c.head = j
    · obtain ⟨rfl,rfl⟩ := same
      have absent : net.capacity c.tail c.head = 0 := TreeMap.getD_eq_fallback present
      simp [absent]
    · simp [same]

private def SparseNetwork.augmentArc (net : SparseNetwork) (amount : Nat) (arc : Arc) : SparseNetwork :=
  let forward := net.replace arc (net.capacity arc.1 arc.2 - amount)
  forward.replace (flipArc arc) (forward.capacity arc.2 arc.1 + amount)

@[simp] private theorem SparseNetwork.augmentArc_size (net : SparseNetwork) (amount : Nat) (p : Arc) :
    (net.augmentArc amount p).size = net.size := by simp [SparseNetwork.augmentArc]

@[simp] private theorem SparseNetwork.augmentArc_mem (net : SparseNetwork) (amount : Nat) (p q : Arc) :
    q ∈ (net.augmentArc amount p).slots ↔ q ∈ net.slots := by simp [SparseNetwork.augmentArc]

@[simp] private theorem SparseNetwork.augmentArc_count (net : SparseNetwork) (amount : Nat) (p : Arc) :
    (net.augmentArc amount p).slotCount = net.slotCount := by simp [SparseNetwork.augmentArc]

private theorem SparseNetwork.augmentArc_dense (net : SparseNetwork) (amount : Nat) (p : Arc)
    (hi : p.1 < net.size) (hj : p.2 < net.size) (different : flipArc p ≠ p)
    (forward : p ∈ net.slots) (reverse : flipArc p ∈ net.slots) :
    (net.augmentArc amount p).dense = net.dense.augmentArc amount p := by
  have prev : net.dense.Square := net.dense_square
  have next : (net.dense.augmentArc amount p).Square := net.dense.square_augment prev amount [p]
  have same : (net.augmentArc amount p).dense.size = (net.dense.augmentArc amount p).size := by
    have size := net.dense.size_augment amount [p]
    simpa [Network.augment] using size.symm
  apply SparseNetwork.dense_ext same (SparseNetwork.dense_square _) next
  intro i j liveI liveJ
  have boundI : i < net.size := by simpa using liveI
  have boundJ : j < net.size := by simpa using liveJ
  have bounded : p.1 < net.dense.size ∧ p.2 < net.dense.size := by simpa using And.intro hi hj
  let dec := net.replace p (net.capacity p.1 p.2-amount)
  have hit : flipArc p ∈ dec.slots := by simpa [dec] using reverse
  rw [SparseNetwork.dense_capacity _ (by simpa) (by simpa),
    Network.augmentArc_capacity prev amount bounded different (i,j)]
  rw [SparseNetwork.augmentArc]
  change (dec.replace (flipArc p) (dec.capacity p.2 p.1+amount)).capacity i j = _
  rw [show (dec.replace (flipArc p) (dec.capacity p.2 p.1+amount)).capacity i j = _ from
    dec.replace_capacity hit _ (i,j)]
  have debit (a b : Nat) := net.replace_capacity forward (net.capacity p.1 p.2-amount) (a,b)
  have reverseValue : dec.capacity p.2 p.1 = net.capacity p.2 p.1 := by
    have separate : p ≠ (p.2,p.1) := Ne.symm different
    simpa only [dec,Prod.fst,Prod.snd,if_neg separate] using debit p.2 p.1
  rw [reverseValue,debit i j,net.dense_capacity boundI boundJ]
  by_cases eq : p = (i,j)
  · have rev : flipArc p ≠ (i,j) := fun hit => different (hit.trans eq.symm)
    rw [if_neg rev,if_pos eq,if_pos eq]
    rw [eq]
  · by_cases rev : flipArc p = (i,j)
    · rw [if_neg eq,if_pos rev,if_pos rev]
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj rev.symm
      exact (if_neg eq).symm
    · simp [eq,rev]

def SparseNetwork.augment (net : SparseNetwork) (amount : Nat) (path : List Arc) : SparseNetwork :=
  path.foldl (fun residual arc => residual.augmentArc amount arc) net

@[simp] theorem SparseNetwork.augment_count (net : SparseNetwork) (amount : Nat) (path : List Arc) :
    (net.augment amount path).slotCount = net.slotCount := by
  induction path generalizing net with
  | nil => rfl
  | cons a rest ih => exact (ih (net.augmentArc amount a)).trans (net.augmentArc_count amount a)

@[simp] theorem SparseNetwork.augment_size (net : SparseNetwork) (amount : Nat) (path : List Arc) :
    (net.augment amount path).size = net.size := by
  induction path generalizing net with
  | nil => rfl
  | cons a rest ih => exact (ih (net.augmentArc amount a)).trans (net.augmentArc_size amount a)

@[simp] private theorem SparseNetwork.augment_mem (net : SparseNetwork) (amount : Nat) (path : List Arc) (p : Arc) :
    p ∈ (net.augment amount path).slots ↔ p ∈ net.slots := by
  induction path generalizing net with
  | nil => rfl
  | cons a rest ih => exact (ih (net.augmentArc amount a)).trans (net.augmentArc_mem amount a p)

theorem SparseNetwork.augment_symmetric (net : SparseNetwork) (amount : Nat) (path : List Arc)
    (initial : net.Symmetric) : (net.augment amount path).Symmetric := by
  intro p present
  simpa using initial p (by simpa using present)

theorem SparseNetwork.augment_bounded (net : SparseNetwork) (amount : Nat) (path : List Arc)
    (old : net.KeysBounded) : (net.augment amount path).KeysBounded := by
  intro p present
  simpa only [augment_size] using old p (by simpa only [augment_mem] using present)

private theorem SparseNetwork.dense_augment_aux (net : SparseNetwork) (amount : Nat) (path : List Arc)
    (inside : ∀ p ∈ path, p.1 < net.size ∧ p.2 < net.size)
    (different : ∀ p ∈ path, flipArc p ≠ p)
    (supported : ∀ p ∈ path, p ∈ net.slots ∧ flipArc p ∈ net.slots) :
    (net.augment amount path).dense = net.dense.augment amount path := by
  induction path generalizing net with
  | nil => rfl
  | cons a rest ih =>
    have ha := inside a List.mem_cons_self
    have slots := supported a List.mem_cons_self
    let next := net.augmentArc amount a
    have eq : next.dense = net.dense.augmentArc amount a :=
      net.augmentArc_dense amount a ha.1 ha.2 (different a List.mem_cons_self) slots.1 slots.2
    change (next.augment amount rest).dense = (net.dense.augmentArc amount a).augment amount rest
    rw [← eq]
    apply ih next
    · intro p used
      simpa [next] using inside p (List.mem_cons_of_mem _ used)
    · exact fun p used => different p (List.mem_cons_of_mem _ used)
    · intro p used
      simpa [next] using supported p (List.mem_cons_of_mem _ used)

theorem SparseNetwork.dense_augment (net : SparseNetwork) (amount : Nat) {path : List Arc}
    (symmetric : net.Symmetric) (good : AugmentingPath net.dense path) :
    (net.augment amount path).dense = net.dense.augment amount path := by
  have bounds (p : Arc) (used : p ∈ path) : p.1 < net.size ∧ p.2 < net.size := by
    simpa using Network.capacity_bounds net.dense_square (good.positive p used)
  apply net.dense_augment_aux amount path bounds
  · exact fun p used same => good.noReverse p used (same.symm ▸ used)
  · intro p used
    obtain ⟨hi,hj⟩ := bounds p used
    have positive := good.positive p used
    rw [net.dense_capacity hi hj] at positive
    have forward : p ∈ net.slots := by
      by_cases h : p ∈ net.slots
      · exact h
      · have zero := TreeMap.getD_eq_fallback (t := net.slots) (fallback := 0) h
        change net.slots.getD (p.1,p.2) 0 > 0 at positive
        rw [show (p.1,p.2) = p from Prod.eta p,zero] at positive
        omega
    exact ⟨forward,symmetric p forward⟩


def SparseNetwork.bottleneck (net : SparseNetwork) : List Arc → Nat
  | [] => 0
  | a::rest => minimumFrom (fun p => net.capacity p.1 p.2) (net.capacity a.1 a.2) rest

theorem SparseNetwork.bottleneck_dense (net : SparseNetwork) (path : List Arc)
    (inside : ∀ p ∈ path, p.1 < net.size ∧ p.2 < net.size) :
    net.bottleneck path = net.dense.bottleneck path := by
  have tail (xs : List Arc) (bounded : ∀ p ∈ xs, p.1 < net.size ∧ p.2 < net.size) (start : Nat) :
      minimumFrom (fun p => net.capacity p.1 p.2) start xs =
        minimumFrom (fun p => net.dense.capacity p.1 p.2) start xs := by
    induction xs generalizing start with
    | nil => rfl
    | cons a rest ih =>
      have ha := bounded a List.mem_cons_self
      simp only [minimumFrom,net.dense_capacity ha.1 ha.2]
      exact ih (fun p used => bounded p (List.mem_cons_of_mem _ used)) _
  cases path with
  | nil => rfl
  | cons a rest =>
    have ha := inside a List.mem_cons_self
    simp only [SparseNetwork.bottleneck,Network.bottleneck,net.dense_capacity ha.1 ha.2]
    exact tail rest (fun p used => inside p (List.mem_cons_of_mem _ used)) _

structure SparseResult where
  residual : SparseNetwork
  cut : Search
  augmentations : Nat

def SparseResult.dense (result : SparseResult) : Result :=
  ⟨result.residual.dense,result.cut,result.augmentations⟩

private def sparseLoop (vertices : Nat → List Nat) (source sink : Nat) :
    Nat → Nat → SparseNetwork → Option SparseResult
  | 0, _, _ => none
  | fuel+1, round, net =>
    let search := searchWithCapacity net.size net.capacity source sink vertices
    if !search.reached sink then some ⟨net,search,round⟩ else
      match search.path source sink with
      | none => none
      | some path =>
        let amount := net.bottleneck path
        if amount == 0 then none
        else sparseLoop vertices source sink fuel (round+1) (net.augment amount path)

private theorem sparseLoop_count (vertices : Nat → List Nat) (source sink fuel round : Nat) (net : SparseNetwork)
    {result : SparseResult} (ok : sparseLoop vertices source sink fuel round net = some result) :
    result.residual.slotCount = net.slotCount := by
  induction fuel generalizing net round with
  | zero => contradiction
  | succ fuel ih =>
    rw [sparseLoop] at ok
    dsimp only at ok
    split at ok
    · obtain rfl := Option.some.inj ok
      rfl
    · split at ok
      · contradiction
      · split at ok
        · contradiction
        · simpa using ih _ _ ok

private theorem sparseLoop_exact {original : Network} (index : Neighbors original) {source sink : Nat}
    (distinct : source ≠ sink) (fuel round : Nat) (net : SparseNetwork) (symmetric : net.Symmetric)
    (size : net.dense.size = original.size) (fromBound : source < net.dense.size) (toBound : sink < net.dense.size)
    (pairs : ∀ i j, net.dense.capacity i j+net.dense.capacity j i = original.capacity i j+original.capacity j i) :
    (sparseLoop index.vertices source sink fuel round net).map SparseResult.dense =
      saturateFrom source sink fuel round net.dense := by
  induction fuel generalizing round net with
  | zero => rfl
  | succ fuel ih =>
    have hops : searchWithCapacity net.size net.capacity source sink index.vertices = net.dense.search source sink := by
      calc
        _ = searchWithCapacity net.size net.dense.capacity source sink index.vertices :=
          searchWithCapacity_congr _ _ _ _ (fun _ _ a b => (net.dense_capacity a b).symm)
        _ = _ := by
          rw [← net.dense_size]
          exact Network.searchWith_exact (net := net.dense) index size pairs source sink
    rw [sparseLoop,saturateFrom]
    dsimp only
    rw [hops]
    split
    · rfl
    · rename_i unseen
      have reached : (net.dense.search source sink).reached sink = true := by simpa using unseen
      cases found : (net.dense.search source sink).path source sink with
      | none => rfl
      | some path =>
        obtain ⟨other,read,good⟩ := net.dense.search_augmenting_path fromBound toBound distinct reached
        have same := Option.some.inj (read.symm.trans found)
        subst other
        have bounded (p : Arc) (used : p ∈ path) : p.1 < net.size ∧ p.2 < net.size := by
          simpa using Network.capacity_bounds net.dense_square (good.positive p used)
        dsimp only
        rw [net.bottleneck_dense path bounded]
        by_cases zero : (net.dense.bottleneck path == 0) = true
        · simp [zero]
        · simp only [if_neg zero]
          let amount := net.dense.bottleneck path
          have fits := (net.dense.bottleneck_exact path good.nonempty amount).mp (Nat.le_refl _)
          have after := net.dense_augment amount symmetric good
          rw [← after]
          have sameSize : (net.augment amount path).dense.size = net.dense.size := by simp
          apply ih (round+1) _ (net.augment_symmetric amount path symmetric) (sameSize.trans size)
            (sameSize.symm ▸ fromBound) (sameSize.symm ▸ toBound)
          intro i j
          rw [after]
          exact (Network.augment_pair net.dense_square amount good fits i j).trans (pairs i j)

/-- Prepare ordered neighbors once and share them with the sparse result. -/
def SparseNetwork.runIndexedArcs (n : Nat) (arcs : List WeightedArc) (source sink : Nat) :
    PersistentNeighbors arcs × Option SparseResult :=
  let rows := PersistentNeighbors.ofArcs arcs
  (rows,sparseLoop rows.vertices source sink (n^3+1) 0 (ofArcs n arcs))

@[inline] def SparseNetwork.runArcs (n : Nat) (arcs : List WeightedArc) (bounded : ∀ a ∈ arcs, a.bounded n)
    (source sink : Nat) : Neighbors (Network.ofArcs n arcs) × Option SparseResult :=
  let (rows,result) := runIndexedArcs n arcs source sink
  (rows.index n bounded,result)

/-- Saturate an arc list while retaining only its forward and reverse residual slots. -/
def SparseNetwork.saturateArcs (n : Nat) (arcs : List WeightedArc) (bounded : ∀ a ∈ arcs, a.bounded n)
    (source sink : Nat) : Option SparseResult := (runArcs n arcs bounded source sink).2

theorem SparseNetwork.saturateArcs_exact (n : Nat) (arcs : List WeightedArc) (bounded : ∀ a ∈ arcs, a.bounded n)
    {source sink : Nat} (fromBound : source < n) (toBound : sink < n) (distinct : source ≠ sink) :
    (saturateArcs n arcs bounded source sink).map SparseResult.dense = (Network.ofArcs n arcs).saturate source sink := by
  let net := ofArcs n arcs
  let reference := Network.ofArcs n arcs
  let index := (PersistentNeighbors.ofArcs arcs).index n bounded
  have representation : net.dense = reference := dense_ofArcs n arcs bounded
  have size : net.dense.size = reference.size := congrArg Network.size representation
  have square : net.dense.size = n := by simp [net]
  have replay := sparseLoop_exact index distinct (n^3+1) 0 net (ofArcs_symmetric n arcs) size
    (square.symm ▸ fromBound) (square.symm ▸ toBound)
    (fun i j => by rw [representation])
  have length : reference.size = n := Network.size_ofArcs n arcs
  rw [representation] at replay
  unfold Network.saturate
  rw [length]
  exact replay

theorem SparseNetwork.saturateArcs_total (n : Nat) (arcs : List WeightedArc) (bounded : ∀ a ∈ arcs, a.bounded n)
    {source sink : Nat} (fromBound : source < n) (toBound : sink < n) (distinct : source ≠ sink) :
    (saturateArcs n arcs bounded source sink).isSome = true := by
  let net := Network.ofArcs n arcs
  have exactRun := saturateArcs_exact n arcs bounded fromBound toBound distinct
  have size : net.size = n := Network.size_ofArcs n arcs
  obtain ⟨r,hr⟩ := net.saturate_total (Network.square_ofArcs n arcs) (size.symm ▸ fromBound) (size.symm ▸ toBound) distinct
  change (saturateArcs n arcs bounded source sink).map SparseResult.dense = net.saturate source sink at exactRun
  rw [hr] at exactRun
  cases outcome : saturateArcs n arcs bounded source sink with
  | none => simp [outcome] at exactRun
  | some r => rfl

theorem SparseNetwork.saturateArcs_slots (n : Nat) (arcs : List WeightedArc) (bounded : ∀ a ∈ arcs, a.bounded n)
    (source sink : Nat) {result : SparseResult} (ok : saturateArcs n arcs bounded source sink = some result) :
    result.residual.slotCount = (ofArcs n arcs).slotCount :=
  sparseLoop_count _ _ _ _ _ _ ok


/-- Add arcs to an already stored residual. Updating a parallel arc preserves the prior flow. -/
def SparseNetwork.grow (net : SparseNetwork) (added : List WeightedArc) : SparseNetwork :=
  added.foldr (fun a state => state.addArc a) net

@[simp] theorem SparseNetwork.grow_size (net : SparseNetwork) (added : List WeightedArc) :
    (net.grow added).size = net.size := by
  induction added with
  | nil => rfl
  | cons a tail ih => exact ih

theorem SparseNetwork.grow_slots (net : SparseNetwork) (added : List WeightedArc) :
    (net.grow added).slotCount ≤ net.slotCount+2*added.length := by
  induction added with
  | nil => simp [grow]
  | cons a rest ih =>
    let smaller := net.grow rest
    let table := smaller.slots.insert (a.tail,a.head) (smaller.capacity a.tail a.head+a.capacity)
    have left := TreeMap.size_insert_le (t := smaller.slots) (k := (a.tail,a.head))
      (v := smaller.capacity a.tail a.head+a.capacity)
    have right := TreeMap.size_insertIfNew_le (t := table) (k := (a.head,a.tail)) (v := 0)
    change (table.insertIfNew (a.head,a.tail) 0).size ≤ net.slotCount+2*(rest.length+1)
    change table.size ≤ smaller.slots.size+1 at left
    change smaller.slots.size ≤ net.slotCount+2*rest.length at ih
    omega

theorem SparseNetwork.grow_symmetric (net : SparseNetwork) (added : List WeightedArc) (symmetric : net.Symmetric) :
    (net.grow added).Symmetric := by
  induction added with
  | nil => exact symmetric
  | cons a rest ih =>
    intro p hp
    change p ∈ ((net.grow rest).addArc a).slots at hp
    change flipArc p ∈ ((net.grow rest).addArc a).slots
    rw [SparseNetwork.addArc_mem] at hp ⊢
    rcases hp with rfl | rfl | existing
    · exact .inr (.inl rfl)
    · exact .inl rfl
    · exact .inr (.inr (ih p existing))

theorem SparseNetwork.grow_bounded (net : SparseNetwork) (added : List WeightedArc) (old : net.KeysBounded)
    (fits : ∀ a ∈ added, a.bounded net.size) : (net.grow added).KeysBounded := by
  induction added with
  | nil => exact old
  | cons a rest ih =>
    apply (net.grow rest).addArc_bounded a (ih (fun b used => fits b (List.mem_cons_of_mem _ used)))
    simpa using fits a List.mem_cons_self

private theorem SparseNetwork.grow_capacity (net : SparseNetwork) (added : List WeightedArc)
    (bounded : ∀ a ∈ added, a.bounded net.size) (i j : Nat) (hi : i < net.size) (hj : j < net.size) :
    (net.grow added).capacity i j = net.capacity i j + (Network.ofArcs net.size added).capacity i j := by
  induction added with
  | nil => change net.capacity i j = net.capacity i j + (Network.ofFn net.size (fun _ _ => 0)).capacity i j
           rw [Network.capacity_ofFn _ _ hi hj,Nat.add_zero]
  | cons a rest ih =>
    change ((net.grow rest).addArc a).capacity i j = _
    rw [SparseNetwork.addArc_capacity,Network.capacity_ofArcs_cons net.size a rest (bounded a List.mem_cons_self),
      ih (fun b used => bounded b (List.mem_cons_of_mem _ used)),Nat.add_assoc]

theorem SparseNetwork.grow_dense (net : SparseNetwork) (added : List WeightedArc)
    (bounded : ∀ a ∈ added, a.bounded net.size) (i j : Nat) :
    (net.grow added).dense.capacity i j = net.dense.capacity i j+(Network.ofArcs net.size added).capacity i j := by
  by_cases inside : i < net.size ∧ j < net.size
  · rw [SparseNetwork.dense_capacity _ (by simpa using inside.1) (by simpa using inside.2),net.dense_capacity inside.1 inside.2,
      net.grow_capacity added bounded i j inside.1 inside.2]
  · rw [Network.capacity_outside ((net.grow added).dense_square) (by simpa using inside),
      Network.capacity_outside net.dense_square (by simpa using inside),
      Network.capacity_outside (Network.square_ofArcs _ _) (by simpa [Network.size_ofArcs] using inside)]

private theorem sparseLoop_symmetric (vertices : Nat → List Nat) (source sink fuel round : Nat) (net : SparseNetwork)
    (symmetric : net.Symmetric) {result : SparseResult} (ok : sparseLoop vertices source sink fuel round net = some result) :
    result.residual.Symmetric := by
  induction fuel generalizing net round with
  | zero => contradiction
  | succ fuel ih =>
    rw [sparseLoop] at ok
    dsimp only at ok
    split at ok
    · obtain rfl := Option.some.inj ok
      exact symmetric
    · split at ok
      · contradiction
      · split at ok
        · contradiction
        · exact ih _ _ (net.augment_symmetric _ _ symmetric) ok

theorem SparseNetwork.saturateArcs_symmetric (n : Nat) (arcs : List WeightedArc)
    (bounded : ∀ a ∈ arcs, a.bounded n) (source sink : Nat) {result : SparseResult}
    (ok : saturateArcs n arcs bounded source sink = some result) : result.residual.Symmetric :=
  sparseLoop_symmetric _ _ _ _ _ _ (ofArcs_symmetric n arcs) ok

private theorem sparseLoop_bounded (vertices : Nat → List Nat) (source sink fuel round : Nat) (net : SparseNetwork)
    (bounded : net.KeysBounded) {result : SparseResult} (ok : sparseLoop vertices source sink fuel round net = some result) :
    result.residual.KeysBounded := by
  induction fuel generalizing net round with
  | zero => contradiction
  | succ fuel ih =>
    rw [sparseLoop] at ok
    dsimp only at ok
    split at ok
    · obtain rfl := Option.some.inj ok
      exact bounded
    · split at ok
      · contradiction
      · split at ok
        · contradiction
        · exact ih _ _ (net.augment_bounded _ _ bounded) ok

theorem SparseNetwork.saturateArcs_bounded (n : Nat) (arcs : List WeightedArc)
    (bounded : ∀ a ∈ arcs, a.bounded n) (source sink : Nat) {result : SparseResult}
    (ok : saturateArcs n arcs bounded source sink = some result) : result.residual.KeysBounded :=
  sparseLoop_bounded _ _ _ _ _ _ (ofArcs_bounded n arcs bounded) ok

/-- The continuation has a closed result, the same stored slots, and the reference execution. -/
structure SparseNetwork.Continuation (seed : SparseNetwork) (source sink : Nat) where
  run : SparseResult
  exact : seed.dense.saturate source sink = some run.dense
  symmetric : run.residual.Symmetric
  sameSlots : run.residual.slotCount = seed.slotCount
  keysBounded : seed.KeysBounded → run.residual.KeysBounded

/-- Run shortest augmentations from a sparse feasible seed with a compatible adjacency. -/
def SparseNetwork.resume {original : Network} {source sink : Nat} (net : SparseNetwork) (index : Neighbors original)
    (seeded : Conserved original net.dense source sink) (symmetric : net.Symmetric)
    (sourceBound : source < net.size) (sinkBound : sink < net.size) (distinct : source ≠ sink) :
    Continuation net source sink := by
  let out := sparseLoop index.vertices source sink (net.size^3+1) 0 net
  have exactRun : out.map SparseResult.dense = net.dense.saturate source sink := by
    unfold Network.saturate
    rw [net.dense_size]
    exact sparseLoop_exact index distinct _ _ net symmetric seeded.size (by simpa) (by simpa) seeded.pairs
  have returned : out.isSome = true := by
    obtain ⟨r,found⟩ := net.dense.saturate_total net.dense_square (by simpa) (by simpa) distinct
    rw [found] at exactRun
    cases outcome : out with
    | none => simp [outcome] at exactRun
    | some r => rfl
  let run := out.get returned
  have found : out = some run := by simp [run]
  refine ⟨run,?_,sparseLoop_symmetric _ _ _ _ _ _ symmetric found,sparseLoop_count _ _ _ _ _ _ found,
    fun bounded => sparseLoop_bounded _ _ _ _ _ _ bounded found⟩
  rw [← exactRun,found]
  rfl

end CVLab.FiniteCapacityFlow
