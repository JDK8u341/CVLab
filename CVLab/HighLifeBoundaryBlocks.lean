import CVLab.HighLifeBoundaryClassDirectory
import Std.Data.TreeSet.Lemmas

namespace CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles

open CVLab.FiniteReachability

variable {k n m : Nat}
variable {base : ClosedView k} {classify : Fin k → Nat}

private def mergePorts (left right : List (Fin k)) : List (Fin k) :=
  (Std.TreeSet.ofList (left ++ right)).toList

private theorem mem_mergePorts (left right : List (Fin k)) (x : Fin k) :
    x ∈ mergePorts left right ↔ x ∈ left ∨ x ∈ right := by
  exact Std.TreeSet.mem_toList.trans (Std.TreeSet.mem_ofList.trans (List.contains_iff_mem.trans List.mem_append))

private theorem mergePorts_ordered (left right : List (Fin k)) :
    (mergePorts left right).Pairwise (· < ·) :=
  (Std.TreeSet.ordered_toList (t := Std.TreeSet.ofList (left ++ right))).imp (fun h => Nat.compare_eq_lt.mp h)

private def appendOrdinals (left : List (Fin n)) (right : List (Fin m)) : List (Fin (n+m)) :=
  left.map (Fin.castAdd m) ++ right.map (Fin.natAdd n)

private theorem mem_appendOrdinals (left : List (Fin n)) (right : List (Fin m)) (i : Fin (n+m)) :
    i ∈ appendOrdinals left right ↔ (splitOrdinal i).elim (· ∈ left) (· ∈ right) := by
  constructor
  · intro member
    rcases List.mem_append.mp member with first | second
    · obtain ⟨a,listed,rfl⟩ := List.mem_map.mp first
      simpa using listed
    · obtain ⟨b,listed,rfl⟩ := List.mem_map.mp second
      simpa using listed
  · match side : splitOrdinal i with
    | .inl a =>
      intro listed
      exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨a,listed,splitOrdinal_eq_left i a side⟩))
    | .inr b =>
      intro listed
      exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨b,listed,splitOrdinal_eq_right i b side⟩))

private theorem mergePorts_exact (first : Fin n → Fin k) (second : Fin m → Fin k)
    (left right : List (Fin k)) (x : Fin k)
    (l : x ∈ left ↔ ∃ i, first i = x) (r : x ∈ right ↔ ∃ j, second j = x) :
    x ∈ mergePorts left right ↔ ∃ i : Fin (n+m), (splitOrdinal i).elim first second = x := by
  rw [mem_mergePorts,l,r]
  constructor
  · rintro (⟨i,eq⟩ | ⟨j,eq⟩)
    · exact ⟨i.castAdd m,by simpa using eq⟩
    · exact ⟨j.natAdd n,by simpa using eq⟩
  · rintro ⟨i,eq⟩
    induction i using Fin.addCases with
    | left a => exact .inl ⟨a,by simpa using eq⟩
    | right b => exact .inr ⟨b,by simpa using eq⟩

private theorem apply_split {α : Type} {β : Type} (f : α → β)
    (left : Fin n → α) (right : Fin m → α) (i : Fin (n+m)) :
    f ((splitOrdinal i).elim left right) =
      (splitOrdinal i).elim (fun j => f (left j)) (fun j => f (right j)) := by
  cases splitOrdinal i <;> rfl

/-- Union the physical keys and retain child ordinal lists until a winning bridge needs them. -/
def OccurrencePorts.append (left : OccurrencePorts k n) (right : OccurrencePorts k m) :
    OccurrencePorts k (n+m) where
  edge := fun i => (splitOrdinal i).elim left.edge right.edge
  startPorts := mergePorts left.startPorts right.startPorts
  endPorts := mergePorts left.endPorts right.endPorts
  startsAt := fun x => appendOrdinals (left.startsAt x) (right.startsAt x)
  endsAt := fun x => appendOrdinals (left.endsAt x) (right.endsAt x)
  mem_startPorts := fun x => by
    simp only [apply_split]
    exact
      mergePorts_exact (fun i => (left.edge i).1) (fun j => (right.edge j).1)
        _ _ x (left.mem_startPorts x) (right.mem_startPorts x)
  mem_endPorts := fun x => by
    simp only [apply_split]
    exact
      mergePorts_exact (fun i => (left.edge i).2) (fun j => (right.edge j).2)
        _ _ x (left.mem_endPorts x) (right.mem_endPorts x)
  mem_startsAt := fun x i => by
    rw [mem_appendOrdinals]
    cases splitOrdinal i <;> simp [left.mem_startsAt,right.mem_startsAt]
  mem_endsAt := fun x i => by
    rw [mem_appendOrdinals]
    cases splitOrdinal i <;> simp [left.mem_endsAt,right.mem_endsAt]
  startOrder := mergePorts_ordered ..
  endOrder := mergePorts_ordered ..

def OccurrencePorts.empty (k : Nat) : OccurrencePorts k 0 where
  edge := Fin.elim0
  startPorts := []
  endPorts := []
  startsAt := fun _ => []
  endsAt := fun _ => []
  mem_startPorts := fun _ => by simp; intro i; exact i.elim0
  mem_endPorts := fun _ => by simp; intro i; exact i.elim0
  mem_startsAt := fun _ i => i.elim0
  mem_endsAt := fun _ i => i.elim0
  startOrder := .nil
  endOrder := .nil

@[simp] theorem OccurrencePorts.append_edge_left (left : OccurrencePorts k n) (right : OccurrencePorts k m)
    (i : Fin n) : (left.append right).edge (i.castAdd m) = left.edge i := by simp [append]

@[simp] theorem OccurrencePorts.append_edge_right (left : OccurrencePorts k n) (right : OccurrencePorts k m)
    (i : Fin m) : (left.append right).edge (i.natAdd n) = right.edge i := by simp [append]

theorem OccurrencePorts.mem_append_startPorts (left : OccurrencePorts k n) (right : OccurrencePorts k m)
    (x : Fin k) : x ∈ (left.append right).startPorts ↔ x ∈ left.startPorts ∨ x ∈ right.startPorts :=
  mem_mergePorts _ _ x

theorem OccurrencePorts.mem_append_endPorts (left : OccurrencePorts k n) (right : OccurrencePorts k m)
    (x : Fin k) : x ∈ (left.append right).endPorts ↔ x ∈ left.endPorts ∨ x ∈ right.endPorts :=
  mem_mergePorts _ _ x

/-- An already compiled interval, viewed through endpoint identity and the least
reflexive, transitive relation induced by its direct physical steps. -/
structure OccurrenceBlock (base : ClosedView k) (n : Nat) where
  ports : OccurrencePorts k n
  closure : ClosedView n
  step : ∀ i j, base.reaches (ports.edge i).2 (ports.edge j).1 = true → closure.reaches i j = true
  least : ∀ (read : Fin n → Fin n → Bool),
    (∀ i, read i i = true) →
    (∀ {i j z}, read i j = true → read j z = true → read i z = true) →
    (∀ i j, base.reaches (ports.edge i).2 (ports.edge j).1 = true → read i j = true) →
    ∀ {i j}, closure.reaches i j = true → read i j = true

def ClassDirectory.occurrenceBlock (p : ClassDirectory base classify n) : OccurrenceBlock base n :=
  ⟨p.occurrencePorts,p.index.linkBoundary,
    fun i j edge => p.index.link_step i j (by rwa [p.index_base]),
    by
      intro read refl trans covers i j path
      exact p.index.link_least read refl trans
        (fun a b edge => covers a b (by simpa only [p.index_base] using edge)) path⟩

/-- Only the cross-block bridges are compiled. The child closures are retained as readers. -/
structure OccurrenceBlock.Join (left : OccurrenceBlock base n) (right : OccurrenceBlock base m)
    (classify : Fin k → Nat) (memo : BridgeMemo base) where
  scan : left.ports.ProductScan right.ports classify memo
  block : OccurrenceBlock base (n+m)
  portOrder : block.ports = left.ports.append right.ports
  linkBits : Nat

def OccurrenceBlock.join (left : OccurrenceBlock base n) (right : OccurrenceBlock base m)
    (stays : base.PreservesClasses classify) (memo : BridgeMemo base) : left.Join right classify memo :=
  let scan := left.ports.scanProducts right.ports stays memo
  let p := scan.bridges.compile left.closure right.closure
  let ports := left.ports.append right.ports
  have direct (i j : Fin (n+m)) (edge : base.reaches (ports.edge i).2 (ports.edge j).1 = true) :
      p.reaches i j = true := by
    induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp only [ports,
      OccurrencePorts.append_edge_left,OccurrencePorts.append_edge_right] at edge
    · apply p.contains
      exact (readSeparated_left _ _ _ _).trans (left.step _ _ edge)
    · change (scan.bridges.compile left.closure right.closure).reaches _ _ = true
      rw [scan.bridges.compile_exact]
      exact scan.bridges.expanded.keeps_forward left.closure right.closure _ _ ((scan.forward _ _).mpr edge)
    · change (scan.bridges.compile left.closure right.closure).reaches _ _ = true
      rw [scan.bridges.compile_exact]
      exact scan.bridges.expanded.keeps_backward left.closure right.closure _ _ ((scan.backward _ _).mpr edge)
    · apply p.contains
      exact (readSeparated_right _ _ _ _).trans (right.step _ _ edge)
  ⟨scan,⟨ports,p.pathBoundary,direct,by
    intro read refl trans covers i j path
    apply scan.bridges.least left.closure right.closure read trans _ _ _ _ path
    · intro i j localPath
      exact left.least (fun a b => read (a.castAdd m) (b.castAdd m))
        (fun a => refl _) trans (fun a b edge => covers _ _ (by simpa [ports] using edge)) localPath
    · intro i j localPath
      exact right.least (fun a b => read (a.natAdd n) (b.natAdd n))
        (fun a => refl _) trans (fun a b edge => covers _ _ (by simpa [ports] using edge)) localPath
    · intro a b member
      exact covers _ _ (by simpa [ports] using (scan.forward a b).mp member)
    · intro a b member
      exact covers _ _ (by simpa [ports] using (scan.backward a b).mp member)⟩,rfl,p.linkBits⟩

/-- Two compiled blocks for the same ordered edge inventory agree on every read. -/
theorem OccurrenceBlock.sameReader {left : OccurrenceBlock base n} {right : OccurrenceBlock base m}
    (same : n = m)
    (edges : ∀ i, left.ports.edge i = right.ports.edge (i.cast same)) (i j : Fin n) :
    left.closure.reaches i j = right.closure.reaches (i.cast same) (j.cast same) := by
  subst m
  have sameAt (a : Fin n) : left.ports.edge a = right.ports.edge a := edges a
  apply Bool.eq_iff_iff.mpr
  constructor
  · apply left.least right.closure.reaches right.closure.refl right.closure.trans
    intro a b edge
    exact right.step a b (by simpa only [← sameAt] using edge)
  · apply right.least left.closure.reaches left.closure.refl left.closure.trans
    intro a b edge
    exact left.step a b (by simpa only [sameAt] using edge)

theorem OccurrencePorts.append_edge_assoc {q : Nat} (left : OccurrencePorts k n)
    (middle : OccurrencePorts k m) (right : OccurrencePorts k q) (i : Fin ((n+m)+q)) :
    ((left.append middle).append right).edge i =
      (left.append (middle.append right)).edge (i.cast (Nat.add_assoc n m q)) := by
  induction i using Fin.addCases with
  | left j =>
    induction j using Fin.addCases with
    | left a =>
      have order : ((a.castAdd m).castAdd q).cast (Nat.add_assoc n m q) = a.castAdd (m+q) := Fin.ext rfl
      simp [order]
    | right b =>
      have order : ((b.natAdd n).castAdd q).cast (Nat.add_assoc n m q) = (b.castAdd q).natAdd n := Fin.ext rfl
      simp [order]
  | right c =>
    have order : (c.natAdd (n+m)).cast (Nat.add_assoc n m q) = (c.natAdd m).natAdd n :=
      Fin.ext (Nat.add_assoc n m c.val)
    simp [order]

/-- Rebracketing three compiled blocks preserves their numeric ordinal positions and reads. -/
theorem OccurrenceBlock.Join.reassociate {q : Nat} {left : OccurrenceBlock base n}
    {middle : OccurrenceBlock base m} {right : OccurrenceBlock base q}
    {a b c d : BridgeMemo base} (first : left.Join middle classify a) (second : first.block.Join right classify b)
    (otherFirst : middle.Join right classify c) (otherSecond : left.Join otherFirst.block classify d)
    (i j : Fin ((n+m)+q)) :
    second.block.closure.reaches i j = otherSecond.block.closure.reaches
      (i.cast (Nat.add_assoc n m q)) (j.cast (Nat.add_assoc n m q)) := by
  apply second.block.sameReader (Nat.add_assoc n m q) _ _
  intro r
  rw [second.portOrder,first.portOrder,otherSecond.portOrder,otherFirst.portOrder]
  exact left.ports.append_edge_assoc middle.ports right.ports r

end CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles
