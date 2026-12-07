import Std

namespace CVLab

/-- A partition of consecutive requests into groups of at most `cap` requests.
A group with `moves` shifts contains `moves+1` requests. -/
inductive SlidingPartition (cap : Nat) : Nat → Type where
  | done : SlidingPartition cap 0
  | take {n : Nat} (moves : Fin (n+1)) (bounded : moves.val < cap)
      (tail : SlidingPartition cap (n-moves.val)) : SlidingPartition cap (n+1)

namespace SlidingPartition

variable {cap n : Nat}

def groups : {n : Nat} → SlidingPartition cap n → List Nat
  | _, .done => []
  | _, .take moves _ tail => (moves.val+1) :: tail.groups

theorem groups_sum (partition : SlidingPartition cap n) : partition.groups.sum = n := by
  induction partition with
  | done => rfl
  | take moves _ _ ih =>
    simp only [groups,List.sum_cons,ih]
    have valid := moves.isLt
    omega

/-- The price of a group may depend on the number of requests remaining
as well as its own number of shifts. -/
def cost (price : Nat → Nat → Nat) : {n : Nat} → SlidingPartition cap n → Nat
  | _, .done => 0
  | _, @take _ n moves _ tail => price (n+1) moves.val + tail.cost price

theorem cost_congr (partition : SlidingPartition cap n) (first second : Nat → Nat → Nat)
    (same : ∀ remaining ≤ n, ∀ moves, first remaining moves = second remaining moves) :
    partition.cost first = partition.cost second := by
  induction partition with
  | done => rfl
  | take moves _ _ ih =>
    simp only [cost]
    rw [same _ (Nat.le_refl _) _,ih (fun remaining bound => same remaining (by omega))]

structure Priced (cap : Nat) (price : Nat → Nat → Nat) (n : Nat) where
  partition : SlidingPartition cap n
  value : Nat
  exactCost : value = partition.cost price

structure Minimum (cap : Nat) (price : Nat → Nat → Nat) (n : Nat) extends Priced cap price n where
  minimal : ∀ other : SlidingPartition cap n, value ≤ other.cost price

private def Priced.prefer (a b : Priced cap price n) : Priced cap price n :=
  if b.value < a.value then b else a

private theorem Priced.prefer_value (a b : Priced cap price n) :
    (a.prefer b).value = min a.value b.value := by
  unfold prefer
  split
  · next less => exact (Nat.min_eq_right (Nat.le_of_lt less)).symm
  · next noLess => exact (Nat.min_eq_left (Nat.le_of_not_gt noLess)).symm

private theorem Priced.fold_le_initial {α : Type} (f : α → Priced cap price n)
    (xs : List α) (initial : Priced cap price n) :
    (xs.foldl (fun best i => best.prefer (f i)) initial).value ≤ initial.value := by
  induction xs generalizing initial with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    exact Nat.le_trans (ih (initial.prefer (f a)))
      (by rw [prefer_value]; exact Nat.min_le_left ..)

private theorem Priced.fold_le_member {α : Type} (f : α → Priced cap price n)
    (xs : List α) (initial : Priced cap price n) {i : α} (member : i ∈ xs) :
    (xs.foldl (fun best j => best.prefer (f j)) initial).value ≤ (f i).value := by
  induction xs generalizing initial with
  | nil => simp at member
  | cons a xs ih =>
    rcases List.mem_cons.mp member with rfl | member
    · exact Nat.le_trans (fold_le_initial f xs _) (by rw [prefer_value]; exact Nat.min_le_right ..)
    · exact ih _ member

private structure Table (cap : Nat) (price : Nat → Nat → Nat) (size : Nat) where
  slots : Vector (Σ n, Minimum cap price n) size
  indexed : ∀ i : Fin size, (slots.get i).1 = i.val

private def Table.get (table : Table cap price size) (i : Fin size) : Minimum cap price i.val :=
  table.indexed i ▸ (table.slots.get i).2

private def Table.empty : Table cap price 0 :=
  ⟨#v[],fun i => i.elim0⟩

private def Table.push (table : Table cap price size) (cell : Minimum cap price size) :
    Table cap price (size+1) :=
  ⟨table.slots.push ⟨size,cell⟩,fun i => by
    change ((table.slots.push ⟨size,cell⟩)[i.val]).1 = i.val
    by_cases old : i.val < size
    · rw [Vector.getElem_push_lt old]
      exact table.indexed ⟨i.val,old⟩
    · have last : i.val = size := by have bound := i.isLt; omega
      simp only [last,Vector.getElem_push_eq]⟩

private def emptyMinimum : Minimum cap price 0 :=
  ⟨⟨.done,0,rfl⟩,fun other => by cases other; exact Nat.le_refl _⟩

/-- A row supplies prices for the legal first-group lengths of one suffix. -/
structure PriceRow (cap : Nat) (price : Nat → Nat → Nat) (requests : Nat) where
  get : Fin (min cap requests) → Nat
  exactPrice : ∀ i, get i = price requests i.val

private theorem PriceRow.same (a b : PriceRow cap price n) : a = b := by
  have same : a.get = b.get := funext fun i => (a.exactPrice i).trans (b.exactPrice i).symm
  cases a
  cases b
  cases same
  rfl

/-- A source may reuse data from the preceding row without changing the price specification. -/
structure PriceSource (cap : Nat) (price : Nat → Nat → Nat) (requests : Nat) where
  State : Nat → Type
  initial : State 0
  next : ∀ {filled}, State filled → filled < requests → State (filled+1) × PriceRow cap price (filled+1)

private def selectNext (table : Table cap price (n+1)) (positive : 0 < cap)
    (row : PriceRow cap price (n+1)) : Minimum cap price (n+1) :=
  let options := min cap (n+1)
  have inside (i : Fin options) : i.val < n+1 :=
    Nat.lt_of_lt_of_le i.isLt (Nat.min_le_right ..)
  have within (i : Fin options) : i.val < cap :=
    Nat.lt_of_lt_of_le i.isLt (Nat.min_le_left ..)
  let candidate (i : Fin options) : Priced cap price (n+1) :=
    let tail := table.get ⟨n-i.val,by omega⟩
    ⟨.take ⟨i.val,inside i⟩ (within i) tail.partition,
      row.get i+tail.value,by
        simp only [cost,row.exactPrice]
        exact congrArg (price (n+1) i.val + ·) tail.exactCost⟩
  let first : Fin options := ⟨0,Nat.lt_min.mpr ⟨positive,by omega⟩⟩
  let others := (List.finRange (options-1)).map fun i =>
    (⟨i.val+1,by have bound := i.isLt; omega⟩ : Fin options)
  let best := others.foldl (fun answer i => answer.prefer (candidate i)) (candidate first)
  ⟨best,fun other => by
    cases other with
    | take moves bounded tail =>
      let i : Fin options := ⟨moves.val,Nat.lt_min.mpr ⟨bounded,moves.isLt⟩⟩
      have chosen : best.value ≤ (candidate i).value := by
        by_cases initial : i.val = 0
        · have same : i = first := Fin.ext initial
          rw [same]
          exact Priced.fold_le_initial candidate others (candidate first)
        · have member : i ∈ others := by
            apply List.mem_map.mpr
            let next : Fin (options-1) := ⟨i.val-1,by have bound := i.isLt; omega⟩
            refine ⟨next,?_,Fin.ext (by dsimp [next]; omega)⟩
            simp [List.finRange]
          exact Priced.fold_le_member candidate others (candidate first) member
      apply Nat.le_trans chosen
      simp only [candidate,row.exactPrice,cost]
      exact Nat.add_le_add_left ((table.get ⟨n-moves.val,by omega⟩).minimal tail) _⟩

private def fill (positive : 0 < cap) (source : PriceSource cap price requests) {filled : Nat}
    (table : Table cap price (filled+1)) (state : source.State filled) :
    (remaining : Nat) → filled+remaining = requests → Table cap price (filled+1+remaining)
  | 0, _ => table
  | remaining+1, fit =>
    let supplied := source.next state (by omega)
    let next := table.push (selectNext table positive supplied.2)
    have size : (filled+1)+1+remaining = (filled+1)+(remaining+1) := by omega
    size ▸ fill positive source next supplied.1 remaining (by omega)
termination_by remaining => remaining

/-- Changing the implementation of price rows preserves the complete selected partition,
including the deterministic decisions in ties. -/
private theorem fill_same (positive : 0 < cap) (a b : PriceSource cap price requests) (remaining : Nat)
    {filled : Nat} (table : Table cap price (filled+1)) (first : a.State filled) (second : b.State filled)
    (fit : filled+remaining = requests) : fill positive a table first remaining fit = fill positive b table second remaining fit := by
  induction remaining generalizing filled with
  | zero => simp only [fill]
  | succ remaining ih =>
    have bound : filled < requests := by omega
    have same : (a.next first bound).2 = (b.next second bound).2 := PriceRow.same ..
    simp only [fill,same]
    rw [ih]

/-- Compute an optimum using one certified price row at a time. -/
def minimizeWith (cap : Nat) (positive : 0 < cap) (price : Nat → Nat → Nat) (requests : Nat)
    (source : PriceSource cap price requests) : Minimum cap price requests :=
  let initial : Table cap price 1 := Table.empty.push emptyMinimum
  (fill positive source initial source.initial requests (by omega)).get ⟨requests,by omega⟩

/-- Find the least additive cost over all consecutive partitions with cap `cap`.
Each suffix optimum is stored once and its selected tail is shared. -/
def minimize (cap : Nat) (positive : 0 < cap) (price : Nat → Nat → Nat) (requests : Nat) :
    Minimum cap price requests :=
  minimizeWith cap positive price requests
    ⟨fun _ => Unit,(),fun {filled} _ _ => ⟨(),⟨fun i => price (filled+1) i.val,fun _ => rfl⟩⟩⟩

theorem minimizeWith_eq_minimize (cap : Nat) (positive : 0 < cap) (price : Nat → Nat → Nat)
    (requests : Nat) (source : PriceSource cap price requests) :
    minimizeWith cap positive price requests source = minimize cap positive price requests := by
  simp only [minimize,minimizeWith]
  rw [fill_same]

end SlidingPartition
end CVLab
