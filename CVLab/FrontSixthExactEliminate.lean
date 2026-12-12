import CVLab.FrontSixthExactBucket

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Diagram.Bucket

variable {n k : Nat} {done : List CVLab.Point} {ds : List (Diagram n)}

/-- The procedure changes only the grouping. An identity may leave the
    interface once all components mentioning it have been gathered. -/
def touches (p : CVLab.Point) (d : Diagram n) := d.tree.scope.contains p

def gather (p : CVLab.Point) (ds : List (Diagram n)) := fold (ds.filter (touches p))

def rest (p : CVLab.Point) (ds : List (Diagram n)) :=
  ds.filter (fun d => !touches p d)

def step (p : CVLab.Point) (ds : List (Diagram n)) := gather p ds :: rest p ds

private theorem outside {p : CVLab.Point} {a : Diagram n} (m : a ∈ rest p ds) :
    p ∉ a.tree.scope := by
  simpa only [touches,Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem] using
    (List.mem_filter.mp m).2

theorem step_separate (sep : Separate done ds) (p : CVLab.Point) :
    Separate (p::done) (step p ds) := by
  have pair : Separate done (ds.filter (touches p) ++ rest p ds) :=
    ((List.filter_append_perm (touches p) ds).pairwise_iff
      (R := fun (a b : Diagram n) => ∀ q ∈ a.tree.scope, q ∈ b.tree.scope → q ∉ done)
      (fun h q x y => h q y x)).mpr sep
  obtain ⟨_,tail,cross⟩ := List.pairwise_append.mp pair
  refine List.pairwise_cons.mpr ⟨?_,?_⟩
  · intro a ha q here there mem
    obtain ⟨b,hb,x⟩ := (mem_fold ..).mp here
    rcases List.mem_cons.mp mem with eq | old
    · exact outside ha (eq ▸ there)
    · exact cross b hb a ha q x there old
  · apply tail.imp_of_mem
    intro a b ha _ prev q here there mem
    rcases List.mem_cons.mp mem with eq | old
    · exact outside ha (eq ▸ here)
    · exact prev q here there old

theorem step_narrow (sep : Separate done ds) (all : ∀ d ∈ ds, Narrow done k d)
    (p : CVLab.Point) (small : (active done (gather p ds)).length ≤ k) :
    ∀ d ∈ step p ds, Narrow (p::done) k d := by
  intro d mem
  have old : Narrow done k d := by
    rcases List.mem_cons.mp mem with rfl|m
    · exact fold_narrow (List.Pairwise.filter _ sep) (fun a h => all a (List.mem_filter.mp h).1) small
    · exact all d (List.mem_filter.mp m).1
  intro b nd sub
  apply old _ nd
  intro q h
  obtain ⟨used,hidden⟩ := (mem_active ..).mp (sub h)
  exact (mem_active ..).mpr ⟨used,fun m => hidden (List.mem_cons_of_mem _ m)⟩

structure Schedule (n : Nat) where
  diagram : Diagram n
  peak : Nat

/-- No assignment enumeration during scheduling. The last bucket joins
    any remaining factors, so a partial or repeated order is legal. -/
def plan (done : List CVLab.Point) (ds : List (Diagram n)) : List CVLab.Point → Schedule n
  | [] =>
    let d := fold ds
    ⟨d,(active done d).length⟩
  | p :: ps =>
    let g := gather p ds
    let next := plan (p::done) (g :: rest p ds) ps
    ⟨next.diagram,max (active done g).length next.peak⟩

theorem plan_narrow (order : List CVLab.Point) (sep : Separate done ds)
    (all : ∀ d ∈ ds, Narrow done k d) (small : (plan done ds order).peak ≤ k) :
    Narrow (order ++ done) k (plan done ds order).diagram := by
  induction order generalizing done ds with
  | nil => exact fold_narrow sep all small
  | cons p ps ih =>
    change max (active done (gather p ds)).length (plan (p::done) (step p ds) ps).peak ≤ k at small
    obtain ⟨a,b⟩ := Nat.max_le.mp small
    have next := ih (step_separate sep p) (step_narrow sep all p a) b
    intro port nd sub
    apply next port nd
    intro q h
    obtain ⟨mem,fresh⟩ := (mem_active ..).mp (sub h)
    refine (mem_active ..).mpr ⟨mem,?_⟩
    simp only [List.mem_append,List.mem_cons] at fresh ⊢
    exact fun e => fresh (e.elim (fun x => .inl (.inr x))
      (fun x => x.elim (fun y => .inl (.inl y)) .inr))

theorem fold_clauses (ds : List (Diagram n)) : (fold ds).clauses = ds.flatMap clauses := by
  induction ds with
  | nil => rfl
  | cons _ _ ih => rw [fold,clauses,ih,List.flatMap_cons]

private theorem map_perm {a b : List (Diagram n)} (h : a.Perm b) :
    (a.flatMap clauses).Perm (b.flatMap clauses) := by
  induction h with
  | nil => exact .nil
  | cons _ _ ih => exact (List.Perm.refl _).append ih
  | swap a b ds =>
    simp only [List.flatMap_cons,← List.append_assoc]
    exact List.perm_append_comm.append (List.Perm.refl _)
  | trans _ _ a b => exact a.trans b

theorem plan_perm (done : List CVLab.Point) (ds : List (Diagram n)) (order : List CVLab.Point) :
    (plan done ds order).diagram.clauses.Perm (ds.flatMap clauses) := by
  induction order generalizing done ds with
  | nil => rw [plan,fold_clauses]
  | cons p ps ih =>
    apply (ih (p::done) (step p ds)).trans
    rw [step,List.flatMap_cons,gather,fold_clauses,← List.flatMap_append]
    exact map_perm (List.filter_append_perm _ _)

/-- Total nodes including the empty tail of a fold. -/
def mass : List (Diagram n) → Nat
  | [] => 0
  | d::ds => d.tree.nodeCount + 1 + mass ds

private theorem mass_split (p : CVLab.Point) (ds : List (Diagram n)) :
    mass (ds.filter (touches p)) + mass (rest p ds) = mass ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    unfold rest at *
    cases h : touches p d <;> simp [h,mass] <;> omega

theorem fold_nodes (ds : List (Diagram n)) : (fold ds).tree.nodeCount = mass ds + 1 := by
  induction ds with
  | nil => rfl
  | cons d ds ih => rw [fold,tree,SeparatorTree.nodeCount,ih,mass]; omega

theorem plan_nodes (done : List CVLab.Point) (ds : List (Diagram n)) (order : List CVLab.Point) :
    (plan done ds order).diagram.tree.nodeCount = mass ds + 2 * order.length + 1 := by
  induction order generalizing done ds with
  | nil => simpa [plan] using fold_nodes ds
  | cons p ps ih =>
    change (plan (p::done) (step p ds) ps).diagram.tree.nodeCount = _
    rw [ih,step,mass,gather,fold_nodes,List.length_cons]
    have := mass_split p ds
    omega

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Diagram.Bucket
