import CVLab.HighLifeBoundaryRectangles

namespace CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles

open CVLab.FiniteReachability

variable {k n m : Nat}

/-- Block-local pins and paths with no crossing edges. -/
def ClosedView.separate (left : ClosedView n) (right : ClosedView m) : ClosedView (n+m) where
  conflict := left.conflict || right.conflict
  positive := fun i => (splitOrdinal i).elim left.positive right.positive
  negative := fun i => (splitOrdinal i).elim left.negative right.negative
  reaches := readSeparated left.reaches right.reaches
  refl := readSeparated_refl left.reaches right.reaches left.refl right.refl
  trans := readSeparated_trans left.reaches right.reaches left.trans right.trans
  propagateOn := by
    intro i j on path
    induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp at on path ⊢
    · exact left.propagateOn on path
    · exact right.propagateOn on path
  propagateOff := by
    intro i j off path
    induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp at off path ⊢
    · exact left.propagateOff off path
    · exact right.propagateOff off path

/-- A disjoint union keeps independent assignments and imposes no cross-block conditions. -/
theorem ClosedView.separate_accepts (left : ClosedView n) (right : ClosedView m)
    (v : Fin (n+m) → Bool) :
    (left.separate right).Accepts v ↔
      left.Accepts (fun i => v (i.castAdd m)) ∧ right.Accepts (fun j => v (j.natAdd n)) := by
  constructor
  · intro joined
    have sides := Bool.or_eq_false_iff.mp joined.1
    refine ⟨⟨sides.1,?_,?_,?_⟩,⟨sides.2,?_,?_,?_⟩⟩
    · intro i on
      exact joined.2.1 (i.castAdd m) (by simpa [separate] using on)
    · intro i off
      exact joined.2.2.1 (i.castAdd m) (by simpa [separate] using off)
    · intro i j step on
      exact joined.2.2.2 (i.castAdd m) (j.castAdd m) (by simpa [separate] using step) on
    · intro i on
      exact joined.2.1 (i.natAdd n) (by simpa [separate] using on)
    · intro i off
      exact joined.2.2.1 (i.natAdd n) (by simpa [separate] using off)
    · intro i j step on
      exact joined.2.2.2 (i.natAdd n) (j.natAdd n) (by simpa [separate] using step) on
  · rintro ⟨l,r⟩
    refine ⟨Bool.or_eq_false_iff.mpr ⟨l.1,r.1⟩,?_,?_,?_⟩
    · intro i on
      induction i using Fin.addCases
      · exact l.2.1 _ (by simpa [separate] using on)
      · exact r.2.1 _ (by simpa [separate] using on)
    · intro i off
      induction i using Fin.addCases
      · exact l.2.2.1 _ (by simpa [separate] using off)
      · exact r.2.2.1 _ (by simpa [separate] using off)
    · intro i j step on
      change readSeparated left.reaches right.reaches i j = true at step
      induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp at step
      · exact l.2.2.2 _ _ step on
      · exact r.2.2.2 _ _ step on

theorem ClosedView.separate_feasible (left : ClosedView n) (right : ClosedView m) :
    (∃ v, (left.separate right).Accepts v) ↔
      (∃ l, left.Accepts l) ∧ (∃ r, right.Accepts r) := by
  constructor
  · rintro ⟨v,fit⟩
    have sides := (left.separate_accepts right v).mp fit
    exact ⟨⟨_,sides.1⟩,⟨_,sides.2⟩⟩
  · rintro ⟨⟨l,lfit⟩,⟨r,rfit⟩⟩
    refine ⟨fun i => (splitOrdinal i).elim l r, (left.separate_accepts right _).mpr ?_⟩
    exact ⟨by simpa using lfit,by simpa using rfit⟩

/-- Keep bridge occurrences, including repeated equal endpoint pairs, in both directions. -/
structure BridgeList (n m : Nat) where
  forward : List (Fin n × Fin m)
  backward : List (Fin m × Fin n)

def BridgeList.edges (bridges : BridgeList n m) : List (Edge (n+m)) :=
  bridges.forward.map (fun (a,b) => (a.castAdd m,b.natAdd n)) ++
    bridges.backward.map (fun (a,b) => (a.natAdd n,b.castAdd m))

theorem BridgeList.edges_length (bridges : BridgeList n m) :
    bridges.edges.length = bridges.forward.length+bridges.backward.length := by simp [edges]

/-- The auxiliary matrix has one row per bridge occurrence, independent of the block widths. -/
def BridgeList.compile (bridges : BridgeList n m) (left : ClosedView n) (right : ClosedView m) :
    Index (n+m) bridges.edges.length :=
  BoundaryRectangles.compile (left.separate right) bridges.edges

/-- A joint assignment exists exactly when both independent bases are feasible
and bridge propagation creates no contradiction. -/
theorem BridgeList.feasible (bridges : BridgeList n m) (left : ClosedView n) (right : ClosedView m) :
    (∃ v, (bridges.compile left right).view.Accepts v) ↔
      ((∃ l, left.Accepts l) ∧ (∃ r, right.Accepts r)) ∧ (bridges.compile left right).noNewConflict = true := by
  rw [(bridges.compile left right).feasible]
  exact and_congr_left' (left.separate_feasible right)

/-- Feasibility certificates for the two blocks suffice to select the least joint assignment. -/
theorem BridgeList.choose_exact (bridges : BridgeList n m) (left : ClosedView n) (right : ClosedView m)
    (l r : Bool) (lcert : l = true ↔ ∃ v, left.Accepts v) (rcert : r = true ↔ ∃ v, right.Accepts v) :
    let p := bridges.compile left right
    match p.choose (l && r) with
    | none => ¬ ∃ v, p.view.Accepts v
    | some answer => p.view.Accepts answer ∧ ∀ v, p.view.Accepts v → ∀ i, answer i = true → v i = true := by
  dsimp only
  have known : (l && r) = true ↔ ∃ v, (left.separate right).Accepts v := by
    rw [Bool.and_eq_true_iff,lcert,rcert,ClosedView.separate_feasible]
  have exact := (bridges.compile left right).choose_exact (l && r) known
  cases h : (bridges.compile left right).choose (l && r) <;> simpa only [h] using exact

private theorem compiledEdge {w : Nat} (base : ClosedView w) (edges : List (Edge w))
    (i : Fin edges.length) : (compile base edges).edges.get i = edges[i.val] := by
  simp [compile,Vector.get]

private theorem compile_contains_edge {w : Nat} (base : ClosedView w) (edges : List (Edge w)) {edge : Edge w}
    (mem : edge ∈ edges) : (compile base edges).reaches edge.1 edge.2 = true := by
  obtain ⟨i,within,equal⟩ := List.mem_iff_getElem.mp mem
  have source := (compile base edges).inserted ⟨i,within⟩
  rwa [compiledEdge,equal] at source

theorem BridgeList.keeps_forward (bridges : BridgeList n m) (left : ClosedView n) (right : ClosedView m)
    (a : Fin n) (b : Fin m) (mem : (a,b) ∈ bridges.forward) :
    (bridges.compile left right).reaches (a.castAdd m) (b.natAdd n) = true :=
  compile_contains_edge (left.separate right) bridges.edges
    (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨(a,b),mem,rfl⟩)))

theorem BridgeList.keeps_backward (bridges : BridgeList n m) (left : ClosedView n) (right : ClosedView m)
    (a : Fin m) (b : Fin n) (mem : (a,b) ∈ bridges.backward) :
    (bridges.compile left right).reaches (a.natAdd n) (b.castAdd m) = true :=
  compile_contains_edge (left.separate right) bridges.edges
    (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨(a,b),mem,rfl⟩)))

/-- The closed occurrence relation can itself serve as a certified boundary reader. -/
def Index.linkBoundary (p : Index k n) : ClosedView n where
  conflict := false
  positive := fun _ => false
  negative := fun _ => false
  reaches := p.link
  refl := p.link_refl
  trans := p.link_trans
  propagateOn := by simp
  propagateOff := by simp

/-- Exact reduction of the full occurrence closure to local closures and direct crossing steps. -/
theorem Index.link_bridgeClosure (p : Index k (n+m)) (left : Index k n) (right : Index k m)
    (bridges : BridgeList n m) (leftBase : left.base = p.base) (rightBase : right.base = p.base)
    (leftEdges : ∀ i, p.edges.get (i.castAdd m) = left.edges.get i)
    (rightEdges : ∀ j, p.edges.get (j.natAdd n) = right.edges.get j)
    (forward : ∀ i j, (i,j) ∈ bridges.forward ↔ p.base.reaches (left.edges.get i).2 (right.edges.get j).1 = true)
    (backward : ∀ i j, (i,j) ∈ bridges.backward ↔ p.base.reaches (right.edges.get i).2 (left.edges.get j).1 = true) :
    p.link = (bridges.compile left.linkBoundary right.linkBoundary).reaches := by
  let q := bridges.compile left.linkBoundary right.linkBoundary
  have carryLeft {i j : Fin n} (h : left.link i j = true) :
      p.link (i.castAdd m) (j.castAdd m) = true :=
    left.link_least (fun a b => p.link (a.castAdd m) (b.castAdd m))
      (fun a => p.link_refl _) (fun ab bc => p.link_trans ab bc)
      (fun a b edge => p.link_step _ _ (by simpa only [leftEdges,← leftBase] using edge)) h
  have carryRight {i j : Fin m} (h : right.link i j = true) :
      p.link (i.natAdd n) (j.natAdd n) = true :=
    right.link_least (fun a b => p.link (a.natAdd n) (b.natAdd n))
      (fun a => p.link_refl _) (fun ab bc => p.link_trans ab bc)
      (fun a b edge => p.link_step _ _ (by simpa only [rightEdges,← rightBase] using edge)) h
  funext i j
  apply Bool.eq_iff_iff.mpr
  change p.link i j = true ↔ q.reaches i j = true
  constructor
  · apply p.link_least q.reaches q.refl q.trans
    intro a b edge
    induction a using Fin.addCases <;> induction b using Fin.addCases
    · apply q.contains
      change readSeparated left.link right.link (_ : Fin (n+m)) _ = true
      rw [readSeparated_left]
      apply left.link_step
      simpa only [leftEdges,← leftBase] using edge
    · apply bridges.keeps_forward
      exact (forward _ _).mpr (by simpa only [leftEdges,rightEdges] using edge)
    · apply bridges.keeps_backward
      exact (backward _ _).mpr (by simpa only [leftEdges,rightEdges] using edge)
    · apply q.contains
      change readSeparated left.link right.link (_ : Fin (n+m)) _ = true
      rw [readSeparated_right]
      apply right.link_step
      simpa only [rightEdges,← rightBase] using edge
  · apply q.least p.link p.link_trans
    · intro a b h
      change readSeparated left.link right.link a b = true at h
      induction a using Fin.addCases <;> induction b using Fin.addCases <;> simp at h
      · exact carryLeft h
      · exact carryRight h
    · intro occurrence
      change p.link ((compile _ bridges.edges).edges.get occurrence).1
        ((compile _ bridges.edges).edges.get occurrence).2 = true
      rw [compiledEdge]
      have mem : bridges.edges[occurrence.val] ∈ bridges.edges := List.getElem_mem _
      change bridges.edges[occurrence.val] ∈
        bridges.forward.map (fun (a,b) => (a.castAdd m,b.natAdd n)) ++
          bridges.backward.map (fun (a,b) => (a.natAdd n,b.castAdd m)) at mem
      rcases List.mem_append.mp mem with fromLeft | fromRight
      · obtain ⟨⟨a,b⟩,listed,edge⟩ := List.mem_map.mp fromLeft
        rw [← edge]
        apply p.link_step
        simpa only [leftEdges,rightEdges] using (forward a b).mp listed
      · obtain ⟨⟨a,b⟩,listed,edge⟩ := List.mem_map.mp fromRight
        rw [← edge]
        apply p.link_step
        simpa only [leftEdges,rightEdges] using (backward a b).mp listed

end CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles
