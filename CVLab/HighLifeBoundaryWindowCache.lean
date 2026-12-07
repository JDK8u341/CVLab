import CVLab.HighLifeBoundaryBlocks

namespace CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles

variable {k : Nat}
variable {base : ClosedView k}
variable {original scope earlier later : List (Edge k)}
variable {anchor offset count width : Nat}

/-- A cached block aligned with a slice of the original ordinal inventory. -/
structure AlignedBlock (base : ClosedView k) (original : List (Edge k)) (offset count : Nat) where
  block : OccurrenceBlock base count
  order : ∀ i : Fin count, original[offset+i.val]? = some (block.ports.edge i)

/-- Under this embedding, successful reads within a block have the same value at their global offset. -/
def InventoryOffset (original scope : List (Edge k)) (anchor : Nat) : Prop :=
  ∀ i edge, scope[i]? = some edge → original[anchor+i]? = some edge

theorem InventoryOffset.root (original : List (Edge k)) : InventoryOffset original original 0 := by
  intro i edge same
  simpa using same

theorem InventoryOffset.left (embed : InventoryOffset original scope anchor)
    (split : scope = earlier ++ later) : InventoryOffset original earlier anchor := by
  intro i edge hit
  have inside := (List.getElem?_eq_some_iff.mp hit).1
  apply embed i edge
  rw [split,List.getElem?_append_left inside]
  exact hit

theorem InventoryOffset.right (embed : InventoryOffset original scope anchor)
    (split : scope = earlier ++ later) (cut : earlier.length = width) :
    InventoryOffset original later (anchor+width) := by
  intro i edge hit
  have shifted : scope[width+i]? = some edge := by
    rw [split,List.getElem?_append_right (by omega)]
    have atLocal : width+i-earlier.length = i := by omega
    rwa [atLocal]
  simpa only [Nat.add_assoc] using embed (width+i) edge shifted

@[inline] def AlignedBlock.place (found : AlignedBlock base scope offset count)
    (embed : InventoryOffset original scope anchor) : AlignedBlock base original (anchor+offset) count :=
  ⟨found.block,fun i => by
    simpa only [Nat.add_assoc] using embed (offset+i.val) _ (found.order i)⟩

@[inline] def AlignedBlock.restrict (found : AlignedBlock base original (anchor+offset) count)
    (embed : InventoryOffset original scope anchor) (within : offset+count ≤ scope.length) :
    AlignedBlock base scope offset count :=
  ⟨found.block,fun i => by
    have bound : offset+i.val < scope.length := by have slot := i.isLt; omega
    have read : scope[offset+i.val]? = some scope[offset+i.val] := List.getElem?_eq_getElem bound
    have global := embed _ _ read
    have saved : original[anchor+(offset+i.val)]? = some (found.block.ports.edge i) := by
      simpa only [Nat.add_assoc] using found.order i
    rw [saved] at global
    exact read.trans global.symm⟩

/-- The joined reader keeps the global ordinal certificate of both adjacent slices. -/
@[inline] def AlignedBlock.stitch {leftWidth rightWidth : Nat} {classify : Fin k → Nat}
    (left : AlignedBlock base original offset leftWidth)
    (right : AlignedBlock base original (offset+leftWidth) rightWidth) {memo : BridgeMemo base}
    (connected : left.block.Join right.block classify memo) :
    AlignedBlock base original offset (leftWidth+rightWidth) :=
  ⟨connected.block,fun i => by
    induction i using Fin.addCases with
    | left j => simpa [connected.portOrder] using left.order j
    | right j => simpa [connected.portOrder,Nat.add_assoc] using right.order j⟩

/-- A change in the composition of a fixed interval preserves all its reads. -/
theorem AlignedBlock.sameRead (first second : AlignedBlock base original offset count) :
    first.block.closure.reaches = second.block.closure.reaches := by
  funext x y
  apply first.block.sameReader rfl _ x y
  intro i
  exact Option.some.inj ((first.order i).symm.trans (second.order i))

/-- A contained window only removes possible intermediate vertices from a path.
Consequently, a negative answer on the larger window also holds in the smaller one. -/
theorem AlignedBlock.reaches_mono {shift : Nat}
    (small : AlignedBlock base original (offset+shift) count)
    (large : AlignedBlock base original offset width)
    (inside : shift+count ≤ width) (i j : Fin count) :
    let lift := fun t : Fin count => (⟨shift+t.val,by have bound := t.isLt; omega⟩ : Fin width)
    small.block.closure.reaches i j = true → large.block.closure.reaches (lift i) (lift j) = true := by
  dsimp only
  let lift := fun t : Fin count => (⟨shift+t.val,by have bound := t.isLt; omega⟩ : Fin width)
  have sameEdge (t : Fin count) : small.block.ports.edge t = large.block.ports.edge (lift t) := by
    have smallOrder := small.order t
    have largeOrder := large.order (lift t)
    change original[offset+(shift+t.val)]? = some (large.block.ports.edge (lift t)) at largeOrder
    rw [Nat.add_assoc] at smallOrder
    exact Option.some.inj (smallOrder.symm.trans largeOrder)
  intro path
  refine small.block.least (fun a b => large.block.closure.reaches (lift a) (lift b))
    (fun a => large.block.closure.refl (lift a)) large.block.closure.trans ?_ path
  intro a b edge
  apply large.block.step
  simpa only [← sameEdge] using edge

private def ValidWindowEntry (original : List (Edge k)) (key : Nat × Nat)
    (stored : Sigma (OccurrenceBlock base)) : Prop :=
  stored.1 = key.2 ∧ ∀ i : Fin stored.1, original[key.1+i.val]? = some (stored.2.ports.edge i)

/-- Only an exact compiled span may be retained under its global start and count. -/
structure WindowJoinCache (base : ClosedView k) (original : List (Edge k)) where
  private table : Std.TreeMap (Nat × Nat) (Sigma (OccurrenceBlock base))
  private sound : ∀ key stored, table[key]? = some stored → ValidWindowEntry original key stored

@[inline] def WindowJoinCache.empty (base : ClosedView k) (original : List (Edge k)) :
    WindowJoinCache base original :=
  ⟨∅,by intro key stored found; simp at found⟩

@[inline] def WindowJoinCache.size (cache : WindowJoinCache base original) : Nat :=
  cache.table.size

@[inline] def WindowJoinCache.contains (cache : WindowJoinCache base original) (offset count : Nat) : Bool :=
  cache.table.contains (offset,count)

@[inline] def WindowJoinCache.lookup (cache : WindowJoinCache base original) (offset count : Nat) :
    Option (AlignedBlock base original offset count) :=
  match found : cache.table[(offset,count)]? with
  | none => none
  | some ⟨width,block⟩ =>
    have valid := cache.sound (offset,count) ⟨width,block⟩ found
    some (by
      have equal : width = count := valid.1
      cases equal
      exact ⟨block,valid.2⟩)

@[inline] def WindowJoinCache.record (cache : WindowJoinCache base original)
    (window : AlignedBlock base original offset count) : WindowJoinCache base original :=
  ⟨cache.table.insert (offset,count) ⟨count,window.block⟩,fun key stored found => by
    rw [Std.TreeMap.getElem?_insert] at found
    split at found
    · rename_i compare
      have same : (offset,count) = key := Std.compare_eq_iff_eq.mp compare
      subst key
      cases Option.some.inj found
      exact ⟨rfl,window.order⟩
    · exact cache.sound key stored found⟩

@[simp] theorem WindowJoinCache.lookup_record (cache : WindowJoinCache base original)
    (window : AlignedBlock base original offset count) :
    (cache.record window).lookup offset count = some window := by
  unfold lookup
  split <;> rename_i found
  · simp [record] at found
  · simp only [record,Std.TreeMap.getElem?_insert_self] at found
    cases found
    rfl

/-- Appending new occurrences preserves the exact captured slices and shares the old table. -/
@[inline] def WindowJoinCache.extend (cache : WindowJoinCache base original)
    (suffix : List (Edge k)) : WindowJoinCache base (original ++ suffix) :=
  ⟨cache.table,fun key stored found => by
    obtain ⟨equal,order⟩ := cache.sound key stored found
    refine ⟨equal,?_⟩
    intro i
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp (order i)).1]
    exact order i⟩

@[simp] theorem WindowJoinCache.extend_size (cache : WindowJoinCache base original) (suffix : List (Edge k)) :
    (cache.extend suffix).size = cache.size := rfl

@[simp] theorem WindowJoinCache.extend_contains (cache : WindowJoinCache base original) (suffix : List (Edge k))
    (offset count : Nat) : (cache.extend suffix).contains offset count = cache.contains offset count := rfl

end CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles
