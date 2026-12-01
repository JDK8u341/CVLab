import CVLab.NamedTreeRestrictions

namespace CVLab.NamedTreeCounts

/-- Logical state, local incoming choice, and distance from the root. -/
structure OrdinalLabel (d : Nat) where
  state : Fin d
  mark : Nat
  depth : Nat
  deriving Repr, DecidableEq

mutual
  def Tree.labels : (t : Tree d) → (s : Fin d) → t.Witness s → Nat → List (OrdinalLabel d)
    | .node _ f,s,w,depth => f.labels s w.2 depth

  def Forest.labels : (f : Forest d) → (s : Fin d) → f.Witness s → Nat → List (OrdinalLabel d)
    | .empty,_,_,_ => []
    | .add _ a b,s,⟨⟨k,mark,body⟩,rest⟩,depth =>
      ⟨k,mark.val,depth+1⟩ :: (a.labels k body (depth+1) ++ b.labels s rest depth)
end

mutual
  def Tree.slots : Tree d → Nat
    | .node _ f => f.slots

  def Forest.slots : Forest d → Nat
    | .empty => 0
    | .add _ a b => (a.slots+1)+b.slots
end

abbrev Cursor (row : Row d) := (s : Fin d) × Fin (row.get s)

/-- Every sibling retains the same source cursor. Its local suffix can be
    recovered by a remainder because its count divides the whole forest count. -/
private structure SuffixSource (m : Nat) (row : Row d) where
  original : Row d
  read : Fin m → Cursor original
  divides : ∀ s, row.get s ∣ original.get s

private def SuffixSource.direct (read : Fin m → Cursor row) : SuffixSource m row :=
  ⟨row,read,fun _ => Nat.dvd_refl _⟩

private def reduceCursor {whole : Row d} (row : Row d) (divides : ∀ s, row.get s ∣ whole.get s) :
    Cursor whole → Cursor row
  | ⟨s,k⟩ => ⟨s,⟨k.val % row.get s,
      Nat.mod_lt _ (Nat.pos_of_dvd_of_pos (divides s) (Nat.zero_lt_of_lt k.isLt))⟩⟩

private def SuffixSource.project (source : SuffixSource m row) (key : Fin m) : Cursor row :=
  reduceCursor row source.divides (source.read key)

private theorem SuffixSource.project_direct (read : Fin m → Cursor row) (key : Fin m) :
    (SuffixSource.direct read).project key = read key := by
  have same : ∀ c : Cursor row, reduceCursor row (fun _ => Nat.dvd_refl _) c = c
    | ⟨s,k⟩ => congrArg (Sigma.mk s) (Fin.ext (Nat.mod_eq_of_lt k.isLt))
  exact same (read key)

private def SuffixSource.narrow {row : Row d} (source : SuffixSource m row) (subrow : Row d)
    (divides : ∀ s, subrow.get s ∣ row.get s) : SuffixSource m subrow :=
  ⟨source.original,source.read,fun s => Nat.dvd_trans (divides s) (source.divides s)⟩

private theorem SuffixSource.project_remainder {row : Row d} (source : SuffixSource m row) (subrow : Row d)
    (head : Fin d → Nat) (count : ∀ s, row.get s = head s * subrow.get s)
    (divides : ∀ s, subrow.get s ∣ row.get s) (key : Fin m) :
    (source.narrow subrow divides).project key =
      let c := source.project key
      ⟨c.1,(unrankPair (Fin.cast (count c.1) c.2)).2⟩ := by
  have same : ∀ c : Cursor source.original,
      reduceCursor subrow (fun s => Nat.dvd_trans (divides s) (source.divides s)) c =
        let reduced := reduceCursor row source.divides c
        ⟨reduced.1,(unrankPair (Fin.cast (count reduced.1) reduced.2)).2⟩
    | ⟨s,k⟩ => congrArg (Sigma.mk s) (Fin.ext (Nat.mod_mod_of_dvd _ (divides s)).symm)
  exact same (source.read key)

private abbrev Probe (m d : Nat) := Fin m → OrdinalLabel d

/-- Defer child construction so a single loop can flatten even a long sibling chain. -/
private inductive ProbePlan (m d : Nat)
  | empty
  | add (here : Probe m d) (child siblings : Unit → ProbePlan m d)

private def ProbePlan.toList : ProbePlan m d → List (Probe m d)
  | .empty => []
  | .add here child siblings => here :: (ProbePlan.toList (child ()) ++ ProbePlan.toList (siblings ()))

private def workSize (jobs : List (Unit → ProbePlan m d)) : Nat :=
  (jobs.map (fun job => 2*(job ()).toList.length+1)).sum

private def emitProbes : Nat → List (Unit → ProbePlan m d) → Array (Probe m d) → Array (Probe m d)
  | 0, _, out => out
  | _+1, [], out => out
  | fuel+1, job::rest, out =>
    match job () with
    | .empty => emitProbes fuel rest out
    | .add here child siblings => emitProbes fuel (child::siblings::rest) (out.push here)

private theorem emitProbes_exact (fuel : Nat) (jobs : List (Unit → ProbePlan m d)) (out : Array (Probe m d))
    (enough : workSize jobs ≤ fuel) :
    (emitProbes fuel jobs out).toList = out.toList ++ jobs.flatMap (fun job => (job ()).toList) := by
  induction fuel generalizing jobs out with
  | zero =>
    cases jobs with
    | nil => simp [emitProbes]
    | cons job rest => simp only [workSize,List.map_cons,List.sum_cons] at enough; omega
  | succ fuel prior =>
    cases jobs with
    | nil => simp [emitProbes]
    | cons job rest =>
      rw [emitProbes]
      cases h : job () with
      | empty =>
        rw [prior]
        · simp [h,ProbePlan.toList]
        · simp [workSize,h,ProbePlan.toList] at enough ⊢
          omega
      | add here child siblings =>
        rw [prior]
        · simp [h,ProbePlan.toList,List.append_assoc]
        · simp only [workSize,List.map_cons,List.sum_cons,h,ProbePlan.toList,List.length_cons,List.length_append]
            at enough ⊢
          omega

private structure IndexChart {d : Nat} (W : Fin d → Type) (labels : (s : Fin d) → W s → Nat → List (OrdinalLabel d))
    (slots : Nat) where
  chart : Chart W
  size : Nat
  size_exact : size = slots
  plan : {m : Nat} → SuffixSource m chart.row → Nat → ProbePlan m d
  plan_length : ∀ {m} (source : SuffixSource m chart.row) (depth : Nat),
    (plan source depth).toList.length = slots
  plan_exact : ∀ {m} (source : SuffixSource m chart.row) (depth : Nat) (key : Fin m),
    (plan source depth).toList.map (fun probe => probe key) =
      let ⟨s,k⟩ := source.project key
      labels s ((chart.code s).unrank k) depth

private abbrev Tree.IndexBuilder (t : Tree d) (r : t.Restriction) :=
  IndexChart (t.Allowed r) (fun s w => t.labels s w.val) t.slots

private abbrev Forest.IndexBuilder (f : Forest d) (r : f.Restriction) :=
  IndexChart (f.Allowed r) (fun s w => f.labels s w.val) f.slots

private def indexedNode (weight : Fin d → Nat) (f : Forest d)
    (test : (s : Fin d) → Fin (weight s) → Bool) (r : f.Restriction)
    (children : f.IndexBuilder r) :
    (Tree.node weight f).IndexBuilder ⟨test,r⟩ :=
  let chart := filteredNodeChart weight f test r children.chart
  have count (s : Fin d) : chart.row.get s = acceptCount (test s) * children.chart.row.get s :=
    filteredNodeChart_row weight f test r children.chart s
  have divides (s : Fin d) : children.chart.row.get s ∣ chart.row.get s := by
    rw [count]
    exact Nat.dvd_mul_left _ _
  ⟨chart,children.size,children.size_exact,
    fun source => children.plan (source.narrow children.chart.row divides),
    fun source depth => children.plan_length (source.narrow children.chart.row divides) depth,
    fun source depth key => by
      rw [children.plan_exact,SuffixSource.project_remainder source children.chart.row _ count divides]
      have same (c : Cursor chart.row) :
          f.labels c.1 ((children.chart.code c.1).unrank
            (unrankPair (Fin.cast (count c.1) c.2)).2).val depth =
          (Tree.node weight f).labels c.1 ((chart.code c.1).unrank c.2).val depth := by
        rcases c with ⟨s,k⟩
        rw [Tree.labels,filteredNodeChart_children]
      exact same (source.project key)⟩

private def indexedBranch (weight : Fin d → Fin d → Nat) (a : Tree d) (b : Forest d)
    (test : (s t : Fin d) → Fin (weight s t) → Bool) (r : a.Restriction) (v : b.Restriction)
    (child : a.IndexBuilder r) (siblings : b.IndexBuilder v) :
    (Forest.add weight a b).IndexBuilder ⟨test,r,v⟩ :=
  let chart := filteredBranchChart weight a b test r v child.chart siblings.chart
  let edges := fun s k => acceptCount (test s k)
  have count (s : Fin d) : chart.row.get s = pass edges child.chart.row s * siblings.chart.row.get s :=
    filteredBranchChart_row weight a b test r v child.chart siblings.chart s
  have divides (s : Fin d) : siblings.chart.row.get s ∣ chart.row.get s := by
    rw [count]
    exact Nat.dvd_mul_left _ _
  let split (s : Fin d) (k : Fin (chart.row.get s)) := unrankPair (Fin.cast (count s) k)
  let choose (c : Cursor chart.row) : (s : Fin d) × (Fin (edges c.1 s) × Fin (child.chart.row.get s)) :=
    filteredBranchChoice test child.chart.row c.1 (split c.1 c.2).1
  let plan {m : Nat} (source : SuffixSource m chart.row) (depth : Nat) : ProbePlan m d :=
    let next := fun k => choose (source.project k)
    let below := SuffixSource.direct (row := child.chart.row) fun k =>
      let selected := next k
      ⟨selected.1,selected.2.2⟩
    let here : Probe m d := fun key =>
      let current := source.project key
      let selected := choose current
      let mark := ((localCode (test current.1 selected.1)).unrank selected.2.1).val.val
      ⟨selected.1,mark,depth+1⟩
    .add here (fun _ => child.plan below (depth+1)) (fun _ => siblings.plan (source.narrow siblings.chart.row divides) depth)
  ⟨chart,(child.size+1)+siblings.size,by simp only [NamedTreeCounts.Forest.slots,child.size_exact,siblings.size_exact],
    plan,fun source depth => by
      unfold plan
      rw [ProbePlan.toList,List.length_cons,List.length_append,child.plan_length,siblings.plan_length]
      change a.slots + b.slots + 1 = a.slots + 1 + b.slots
      omega,
    fun source depth key => by
      unfold plan
      rw [ProbePlan.toList,List.map_cons,List.map_append,child.plan_exact,siblings.plan_exact,
        SuffixSource.project_direct,SuffixSource.project_remainder source siblings.chart.row _ count divides]
      have same (c : Cursor chart.row) :
          (let branch := choose c
           let mark := ((localCode (test c.1 branch.1)).unrank branch.2.1).val.val
           (⟨branch.1,mark,depth+1⟩ : OrdinalLabel d) ::
             (a.labels branch.1 ((child.chart.code branch.1).unrank branch.2.2).val (depth+1) ++
              b.labels c.1 ((siblings.chart.code c.1).unrank (split c.1 c.2).2).val depth)) =
          (Forest.add weight a b).labels c.1 ((chart.code c.1).unrank c.2).val depth := by
        rcases c with ⟨s,k⟩
        dsimp only
        rw [filteredBranchChart_unrank]
        rfl
      exact same (source.project key)⟩

mutual
  private def Tree.prepareIndexBuilder : (t : Tree d) → (r : t.Restriction) → t.IndexBuilder r
    | .node w below,⟨test,r⟩ => indexedNode w below test r (below.prepareIndexBuilder r)

  private def Forest.prepareIndexBuilder : (f : Forest d) → (r : f.Restriction) → f.IndexBuilder r
    | .empty,r => ⟨(Forest.empty : Forest d).prepareRestricted r,0,rfl,fun _ _ => .empty,
        fun _ _ => rfl,fun _ _ _ => rfl⟩
    | .add w a b,⟨test,r,v⟩ => indexedBranch w a b test r v (a.prepareIndexBuilder r) (b.prepareIndexBuilder v)
end

mutual
  private theorem Tree.prepareIndexBuilder_chart : (t : Tree d) → (r : t.Restriction) →
      (t.prepareIndexBuilder r).chart = t.prepareRestricted r
    | .node w below,⟨test,r⟩ => by
      change filteredNodeChart w below test r (below.prepareIndexBuilder r).chart =
        filteredNodeChart w below test r (below.prepareRestricted r)
      rw [Forest.prepareIndexBuilder_chart]

  private theorem Forest.prepareIndexBuilder_chart : (f : Forest d) → (r : f.Restriction) →
      (f.prepareIndexBuilder r).chart = f.prepareRestricted r
    | .empty,_ => rfl
    | .add w a b,⟨test,r,v⟩ => by
      change filteredBranchChart w a b test r v (a.prepareIndexBuilder r).chart (b.prepareIndexBuilder v).chart =
        filteredBranchChart w a b test r v (a.prepareRestricted r) (b.prepareRestricted v)
      rw [Tree.prepareIndexBuilder_chart,Forest.prepareIndexBuilder_chart]
end

def Tree.rootedLabels (t : Tree d) (s : Fin d) (w : t.Witness s) : List (OrdinalLabel d) :=
  ⟨s,0,0⟩ :: t.labels s w 0

/-- A flat preorder array of closures. All children of a vertex share its
    source cursor, so projecting a distant sibling does not traverse the siblings. -/
structure Tree.OrdinalIndex (t : Tree d) (r : t.Restriction) where
  chart : Chart (t.Allowed r)
  probes : Vector (Fin (t.restrictedCatalogUsing r chart).count → OrdinalLabel d) (t.slots+1)
  probes_exact : ∀ key, probes.toList.map (fun probe => probe key) =
    let w := ((t.restrictedCatalogUsing r chart).code.unrank key).val
    t.rootedLabels w.1 w.2

def Tree.prepareOrdinalIndex (t : Tree d) (r : t.Restriction) : t.OrdinalIndex r :=
  let ready := t.prepareIndexBuilder r
  let root := WeightedChoiceCode.decode ready.chart.row.get
  let rootProbe := fun key => ⟨(root key).1,0,0⟩
  let job := fun _ : Unit => ready.plan (SuffixSource.direct root) 0
  let all := emitProbes (2*ready.size+1) [job] #[rootProbe]
  have emitted : all.toList = rootProbe :: (job ()).toList := by
    unfold all
    rw [emitProbes_exact]
    · simp
    · simp [workSize,job,ready.plan_length,ready.size_exact]
  have size : all.size = t.slots+1 := by
    rw [← Array.length_toList,emitted,List.length_cons]
    congr 1
    exact ready.plan_length ..
  ⟨ready.chart,⟨all,size⟩,fun key => by
    change all.toList.map (fun probe => probe key) = _
    rw [emitted,List.map_cons,ready.plan_exact,SuffixSource.project_direct]
    rfl⟩

theorem Tree.prepareOrdinalIndex_chart (t : Tree d) (r : t.Restriction) :
    (t.prepareOrdinalIndex r).chart = t.prepareRestricted r :=
  t.prepareIndexBuilder_chart r

def Tree.OrdinalIndex.read {t : Tree d} {r : t.Restriction} (index : t.OrdinalIndex r)
    (key : Fin (t.restrictedCatalogUsing r index.chart).count) (i : Fin (t.slots+1)) : OrdinalLabel d :=
  index.probes.get i key

theorem Tree.OrdinalIndex.read?_exact {t : Tree d} {r : t.Restriction} (index : t.OrdinalIndex r)
    (key : Fin (t.restrictedCatalogUsing r index.chart).count) (i : Fin (t.slots+1)) :
    some (index.read key i) =
      let w := ((t.restrictedCatalogUsing r index.chart).code.unrank key).val
      (t.rootedLabels w.1 w.2)[i.val]? := by
  dsimp only
  rw [← index.probes_exact key,List.getElem?_map]
  have inside : i.val < index.probes.toList.length := by simp
  rw [List.getElem?_eq_getElem inside]
  rfl

end CVLab.NamedTreeCounts
