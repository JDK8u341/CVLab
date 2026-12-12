import CVLab.FrontSixthExactSolve

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Diagram.Bucket

open SeparatorTree (childBoundary mem_childBoundary mem_join_scope restrict mem_restrict)

variable {n k : Nat} {done : List CVLab.Point} {ds : List (Diagram n)}

def fold : List (Diagram n) → Diagram n
  | [] => .empty
  | d :: rest => .join d (fold rest)

def active (done : List CVLab.Point) (d : Diagram n) :=
  d.tree.scope.filter (fun p => !done.contains p)

/-- A finished identity can belong to at most one component. -/
def Separate (done : List CVLab.Point) (ds : List (Diagram n)) :=
  ds.Pairwise (fun a b => ∀ p ∈ a.tree.scope, p ∈ b.tree.scope → p ∉ done)

/-- Both the table width and the number of bits in a local witness
    search fit the budget at any duplicate-free active interface. -/
def Narrow (done : List CVLab.Point) (k : Nat) (d : Diagram n) :=
  ∀ b : List CVLab.Point, b.Nodup → b ⊆ active done d →
    d.tree.width b ≤ k ∧ d.tree.witnessWidth b ≤ k

theorem mem_active (done : List CVLab.Point) (d : Diagram n) (p : CVLab.Point) :
    p ∈ active done d ↔ p ∈ d.tree.scope ∧ p ∉ done := by
  simp [active]

theorem mem_fold (ds : List (Diagram n)) (p : CVLab.Point) :
    p ∈ (fold ds).tree.scope ↔ ∃ d ∈ ds, p ∈ d.tree.scope := by
  induction ds with
  | nil => simp [fold,tree,SeparatorTree.scope]
  | cons d rest ih =>
    rw [fold,tree,mem_join_scope,ih]
    simp

private theorem child_distinct {α : Type} [DecidableEq α] {b c : List α} (s : List α)
    (outer : b.Nodup) (inner : c.Nodup) : (childBoundary b c s).Nodup :=
  regionUnion_distinct _ _ (outer.filter _) (inner.filter _)

private theorem child_active (d e : Diagram n) {b : List CVLab.Point}
    (outside : ∀ p ∈ b, p ∉ done)
    (shared : ∀ p ∈ d.tree.scope, p ∈ e.tree.scope → p ∉ done) :
    childBoundary b d.tree.scope e.tree.scope ⊆ active done d := by
  intro p h
  obtain ⟨inside,either⟩ := mem_childBoundary.mp h
  exact (mem_active ..).mpr ⟨inside,either.elim (outside p) (shared p inside)⟩

/-- The active scope covers the incoming boundary and every variable
    shared across the split. This bounds the joint witness search too. -/
theorem fold_narrow (sep : Separate done ds) (all : ∀ d ∈ ds, Narrow done k d)
    (small : (active done (fold ds)).length ≤ k) : Narrow done k (fold ds) := by
  induction ds with
  | nil =>
    intro b nd inside
    have size := Nat.le_trans (nodup_length_of_subset _ _ nd (fun _ h => inside h)) small
    change max b.length 0 ≤ k ∧ (regionUnion b []).length ≤ k
    simpa [regionUnion] using size
  | cons d rest ih =>
    obtain ⟨hd,tail⟩ := List.pairwise_cons.mp sep
    let e := fold rest
    have ndD := d.tree.scope_nodup d.distinct
    have ndE := e.tree.scope_nodup e.distinct
    have shared (p : CVLab.Point) (l : p ∈ d.tree.scope) (r : p ∈ e.tree.scope) : p ∉ done := by
      obtain ⟨other,h,m⟩ := (mem_fold rest p).mp r
      exact hd other h p l m
    have sub : active done e ⊆ active done (fold (d :: rest)) := by
      intro p h
      obtain ⟨r,fresh⟩ := (mem_active ..).mp h
      exact (mem_active ..).mpr ⟨(mem_join_scope ..).mpr (.inr r),fresh⟩
    have rem := ih tail (fun x h => all x (List.mem_cons_of_mem _ h))
      (Nat.le_trans (nodup_length_of_subset _ _ (ndE.filter _) (fun _ h => sub h)) small)
    intro b nd inside
    have outside (p : CVLab.Point) (h : p ∈ b) := ((mem_active ..).mp (inside h)).2
    obtain ⟨lw,lw'⟩ := all d List.mem_cons_self _ (child_distinct _ nd ndD)
      (child_active d e outside shared)
    obtain ⟨rw,rw'⟩ := rem _ (child_distinct _ nd ndE)
      (child_active e d outside (fun p r l => shared p l r))
    have size := Nat.le_trans (nodup_length_of_subset _ _ nd (fun _ h => inside h)) small
    have budget : (regionUnion b (restrict d.tree.scope e.tree.scope)).length ≤ k := by
      apply Nat.le_trans _ small
      apply nodup_length_of_subset _ _ (regionUnion_distinct _ _ nd (ndD.filter _))
      intro p h
      rcases (mem_regionUnion ..).mp h with exposed | overlap
      · exact inside exposed
      · obtain ⟨l,r⟩ := (mem_restrict ..).mp overlap
        exact (mem_active ..).mpr ⟨(mem_join_scope ..).mpr (.inl l),shared p l r⟩
    exact ⟨Nat.max_le.mpr ⟨size,Nat.max_le.mpr ⟨lw,rw⟩⟩,
      Nat.max_le.mpr ⟨budget,Nat.max_le.mpr ⟨lw',rw'⟩⟩⟩

theorem atom_narrow (c : Clause n) (k : Nat) (le : 3 ≤ k) : Narrow [] k (.atom c) := by
  intro b nd inside
  have sub (p : CVLab.Point) (h : p ∈ b) : p ∈ sites c := ((mem_active ..).mp (inside h)).1
  have bound : (sites c).length ≤ k := by
    apply Nat.le_trans _ le
    exact nodup_length_of_subset _ [addr c.i,addr c.j,addr c.k] (sites_distinct c)
      (fun p h => by simpa using (mem_sites c p).mp h)
  have size := Nat.le_trans (nodup_length_of_subset _ _ nd sub) bound
  refine ⟨Nat.max_le.mpr ⟨size,bound⟩,Nat.le_trans ?_ bound⟩
  apply nodup_length_of_subset _ _ (regionUnion_distinct _ _ nd (sites_distinct c))
  exact fun p h => ((mem_regionUnion ..).mp h).elim (sub p) id

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Diagram.Bucket
