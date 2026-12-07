import CVLab.HighLifeBoundarySlidingSchedule
import CVLab.SlidingWindowPartition

namespace CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles

variable {k n : Nat} {base : ClosedView k}

private theorem add_empty (a : WindowGeometry) : a.add {} = a := by
  cases a
  simp [WindowGeometry.add]

private theorem empty_add (a : WindowGeometry) : ({} : WindowGeometry).add a = a := by
  cases a
  simp [WindowGeometry.add]

private theorem add_assoc (a b c : WindowGeometry) : (a.add b).add c = a.add (b.add c) := by
  cases a
  cases b
  cases c
  simp [WindowGeometry.add,Nat.add_assoc]

private theorem fold_seed {α : Type} (xs : List α) (f : α → WindowGeometry) (seed : WindowGeometry) :
    xs.foldl (fun work i => work.add (f i)) seed =
      seed.add (xs.foldl (fun work i => work.add (f i)) {}) := by
  induction xs generalizing seed with
  | nil => simp [add_empty]
  | cons i xs ih =>
    simp only [List.foldl_cons,empty_add]
    rw [ih (seed.add (f i)),ih (f i),add_assoc]

private theorem add_fringe_parts (seed left right leftTail rightTail : WindowGeometry) :
    (((seed.add left).add right).add leftTail).add rightTail =
      (seed.add (left.add leftTail)).add (right.add rightTail) := by
  cases seed
  cases left
  cases right
  cases leftTail
  cases rightTail
  simp [WindowGeometry.add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem fold_fringes {α : Type} (xs : List α) (left right : α → WindowGeometry) (seed : WindowGeometry) :
    xs.foldl (fun work i => (work.add (left i)).add (right i)) seed =
      (seed.add (xs.foldl (fun work i => work.add (left i)) {})).add
        (xs.foldl (fun work i => work.add (right i)) {}) := by
  induction xs generalizing seed with
  | nil => simp [add_empty]
  | cons i xs ih =>
    simp only [List.foldl_cons,empty_add]
    rw [ih ((seed.add (left i)).add (right i)),fold_seed xs left (left i),fold_seed xs right (right i)]
    exact add_fringe_parts ..

private def geometryPrefix (f : Nat → WindowGeometry) (moves : Nat) : WindowGeometry :=
  (List.finRange (moves+1)).foldl (fun work i => work.add (f i.val)) {}

private theorem geometryPrefix_zero (f : Nat → WindowGeometry) :
    geometryPrefix f 0 = f 0 := by
  simp [geometryPrefix,List.finRange_succ,empty_add]

private theorem geometryPrefix_last (f : Nat → WindowGeometry) (moves : Nat) :
    geometryPrefix f (moves+1) = (geometryPrefix f moves).add (f (moves+1)) := by
  unfold geometryPrefix
  rw [List.finRange_succ_last]
  simp [List.foldl_map]

private theorem geometryPrefix_first (f : Nat → WindowGeometry) (moves : Nat) :
    geometryPrefix f (moves+1) = (f 0).add (geometryPrefix (fun i => f (i+1)) moves) := by
  unfold geometryPrefix
  rw [List.finRange_succ]
  simp only [List.foldl_cons,Fin.val_zero,empty_add,List.foldl_map,Fin.val_succ]
  exact fold_seed _ _ _

private def leftGeometry (geometry : Nat → Nat → WindowGeometry) (start moves : Nat) : WindowGeometry :=
  geometryPrefix (fun i => geometry (start+i) (moves-i)) moves

private theorem leftGeometry_zero (geometry : Nat → Nat → WindowGeometry) (start : Nat)
    (empty : ∀ a, geometry a 0 = {}) : leftGeometry geometry start 0 = {} := by
  simp [leftGeometry,geometryPrefix_zero,empty]

private theorem leftGeometry_succ (geometry : Nat → Nat → WindowGeometry) (start moves : Nat) :
    leftGeometry geometry start (moves+1) =
      (geometry start (moves+1)).add (leftGeometry geometry (start+1) moves) := by
  unfold leftGeometry
  rw [geometryPrefix_first]
  have same : (fun i => geometry (start+(i+1)) (moves+1-(i+1))) =
      (fun i => geometry (start+1+i) (moves-i)) := by
    funext i
    congr 1 <;> omega
  rw [same,Nat.add_zero,Nat.sub_zero]

private def assembleGeometry (direct core left right : WindowGeometry) (moves : Nat) : SlidingEstimate :=
  let fringes := (core.add left).add right
  ⟨direct,{fringes with joins := fringes.joins+2*moves}⟩

private theorem slidingEstimate_parts (forest : OccurrenceForest base n) (start width moves : Nat) :
    forest.slidingEstimate start width moves = assembleGeometry
      (geometryPrefix (fun i => forest.windowGeometry (start+i) width) moves)
      (forest.windowGeometry (start+moves) (width-moves))
      (leftGeometry forest.windowGeometry start moves)
      (geometryPrefix (fun i => forest.windowGeometry (start+width) i) moves) moves := by
  simp only [OccurrenceForest.slidingEstimate,assembleGeometry,leftGeometry,geometryPrefix]
  rw [fold_fringes]

private structure Prefixes (f : Nat → WindowGeometry) (size : Nat) where
  entries : Vector WindowGeometry size
  exactAt : ∀ i : Fin size, entries.get i = geometryPrefix f i.val

private def Prefixes.push (prefixes : Prefixes f (size+1)) : Prefixes f (size+1+1) :=
  let last := prefixes.entries.get ⟨size,by omega⟩
  let added := last.add (f (size+1))
  ⟨prefixes.entries.push added,fun i => by
    change (prefixes.entries.push added)[i.val] = _
    by_cases old : i.val < size+1
    · rw [Vector.getElem_push_lt old]
      exact prefixes.exactAt ⟨i.val,old⟩
    · have index : i.val = size+1 := by have fits := i.isLt; omega
      simp only [index,Vector.getElem_push_eq,added,last,geometryPrefix_last,prefixes.exactAt]⟩

private def fillPrefixes {filled : Nat} (prefixes : Prefixes f (filled+1)) :
    (remaining : Nat) → Prefixes f (filled+1+remaining)
  | 0 => prefixes
  | remaining+1 =>
    have size : (filled+1)+1+remaining = (filled+1)+(remaining+1) := by omega
    size ▸ fillPrefixes prefixes.push remaining
termination_by remaining => remaining

private def prefixes (f : Nat → WindowGeometry) : (size : Nat) → Prefixes f size
  | 0 => ⟨#v[],fun i => i.elim0⟩
  | remaining+1 =>
    let first : Prefixes f 1 := ⟨#v[f 0],fun i => by
      have zero : i = 0 := Fin.ext (by have bound := i.isLt; omega)
      rw [zero]
      change _ = geometryPrefix f 0
      rw [geometryPrefix_zero]
      rfl⟩
    have size : 1+remaining = remaining+1 := by omega
    size ▸ fillPrefixes first remaining

private structure LeftRow (geometry : Nat → Nat → WindowGeometry) (start width remaining : Nat) where
  entries : Vector WindowGeometry (min width remaining)
  exactAt : ∀ i : Fin (min width remaining), entries.get i = leftGeometry geometry start i.val

private def LeftRow.advance {geometry : Nat → Nat → WindowGeometry}
    (prior : LeftRow geometry (start+1) width remaining) (empty : ∀ a, geometry a 0 = {}) :
    LeftRow geometry start width (remaining+1) :=
  let entry (i : Fin (min width (remaining+1))) : WindowGeometry :=
    match h : i.val with
    | 0 => {}
    | moves+1 =>
      have fits := i.isLt
      have bound : moves < min width remaining := by omega
      (geometry start (moves+1)).add (prior.entries.get ⟨moves,bound⟩)
  ⟨Vector.ofFn entry,fun i => by
    change (Vector.ofFn entry)[i.val] = _
    rw [Vector.getElem_ofFn]
    change entry i = _
    unfold entry
    split
    · next zero => rw [zero,leftGeometry_zero _ _ empty]
    · next moves same =>
      dsimp only
      simp only [prior.exactAt,Fin.val_mk,same,leftGeometry_succ]⟩

/-- A candidate uses either independent windows or their shared common interval. -/
def OccurrenceForest.slidingGroupPrice (forest : OccurrenceForest base n) (start width requests : Nat)
    (prices : WindowPrices) (remaining moves : Nat) : Nat :=
  (forest.slidingEstimate (start+(requests-remaining)) width moves).chosenCost prices

/-- Calculate successive price rows using two within-row prefix sums and the previous
row's left fringes. The old row is released after its uses in the next row. -/
def OccurrenceForest.slidingPriceSource (forest : OccurrenceForest base n) (start width requests : Nat)
    (prices : WindowPrices) : SlidingPartition.PriceSource width (forest.slidingGroupPrice start width requests prices) requests :=
  let offset (remaining : Nat) := start+(requests-remaining)
  ⟨fun remaining => LeftRow forest.windowGeometry (offset remaining) width remaining,
    ⟨by simpa using (#v[] : Vector WindowGeometry 0),fun i => by have fits := i.isLt; omega⟩,
    fun {filled} prior bound =>
      let anchor := offset (filled+1)
      have staggered : offset filled = anchor+1 := by dsimp [anchor,offset]; omega
      let left := (staggered ▸ prior : LeftRow forest.windowGeometry (anchor+1) width filled).advance
        forest.windowGeometry_empty
      let direct := prefixes (fun i => forest.windowGeometry (anchor+i) width) (min width (filled+1))
      let right := prefixes (fun i => forest.windowGeometry (anchor+width) i) (min width (filled+1))
      let estimate (i : Fin (min width (filled+1))) := assembleGeometry
        (direct.entries.get i) (forest.windowGeometry (anchor+i.val) (width-i.val))
        (left.entries.get i) (right.entries.get i) i.val
      ⟨left,⟨fun i => (estimate i).chosenCost prices,fun i => by
        simp only [estimate,direct.exactAt,left.exactAt,right.exactAt,slidingGroupPrice]
        rw [slidingEstimate_parts]⟩⟩⟩

end CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles
