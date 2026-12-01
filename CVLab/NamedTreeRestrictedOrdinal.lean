import CVLab.NamedTreeOrdinal
import CVLab.NamedTreeRestrictions

namespace CVLab.NamedTreeCounts

abbrev Tree.RestrictedPath (t : Tree d) (r : t.Restriction) :=
  PathChart (t.Allowed r) t.Location (fun s w p => t.observe s w.val p) t.visits

abbrev Forest.RestrictedPath (f : Forest d) (r : f.Restriction) :=
  PathChart (f.Allowed r) f.Location (fun s w p => f.observe s w.val p) f.visits

private theorem arrayRead (f : Fin n → α) (i : Fin n) : (Vector.ofFn f).get i = f i :=
  Vector.getElem_ofFn i.isLt

private theorem unrankCast {n m : Nat} (codec : Code A n) (same : n = m) (i : Fin m) :
    (same ▸ codec : Code A m).unrank i = codec.unrank (Fin.cast same.symm i) := by cases same; rfl

private def filteredNode (weight : Fin d → Nat) (below : Forest d)
    (test : (s : Fin d) → Fin (weight s) → Bool) (r : below.Restriction)
    (child : below.RestrictedPath r) :
    (Tree.node weight below).RestrictedPath ⟨test,r⟩ :=
  let chart := filteredNodeChart weight below test r child.chart
  have count (s : Fin d) : chart.row.get s = acceptCount (test s)*child.chart.row.get s := arrayRead _ _
  let tail (s : Fin d) (key : Fin (chart.row.get s)) := (unrankPair (Fin.cast (count s) key)).2
  have tailRead (s : Fin d) (key : Fin (chart.row.get s)) :
      ((chart.code s).unrank key).val.2 = ((child.chart.code s).unrank (tail s key)).val := by
    let whole := (localCode (test s)).filteredPair (child.chart.code s)
    change (((count s).symm ▸ whole).unrank key).val.2 = _
    rw [unrankCast]
    rfl
  ⟨chart,fun s k p => match p with
    | none => ⟨s.val,1⟩
    | some rest => (child.lookup s (tail s k) rest).enter,
    fun s k p => by
      cases p with
      | none => rfl
      | some rest =>
        change (child.lookup s (tail s k) rest).enter =
          ⟨below.observe s ((chart.code s).unrank k).val.2 rest,below.visits rest+1⟩
        rw [tailRead,child.lookup_exact]
        rfl⟩

private def filteredBranch (weight : Fin d → Fin d → Nat) (a : Tree d) (b : Forest d)
    (test : (s t : Fin d) → Fin (weight s t) → Bool) (r : a.Restriction) (v : b.Restriction)
    (child : a.RestrictedPath r) (siblings : b.RestrictedPath v) :
    (Forest.add weight a b).RestrictedPath ⟨test,r,v⟩ :=
  let chart := filteredBranchChart weight a b test r v child.chart siblings.chart
  let edges := fun s k => acceptCount (test s k)
  have count (s : Fin d) : chart.row.get s = pass edges child.chart.row s*siblings.chart.row.get s :=
    arrayRead _ _
  let split (s : Fin d) (k : Fin (chart.row.get s)) := unrankPair (Fin.cast (count s) k)
  let choose (s : Fin d) (k : Fin (pass edges child.chart.row s)) :=
    WeightedChoiceCode.decode (fun x => edges s x * child.chart.row.get x) k
  have splitRead (s : Fin d) (k : Fin (chart.row.get s)) :
      ((chart.code s).unrank k).val =
        let fork := split s k
        let branch := choose s fork.1
        let part := unrankPair branch.2
        (⟨branch.1,((localCode (test s branch.1)).unrank part.1).val,
          ((child.chart.code branch.1).unrank part.2).val⟩,
          ((siblings.chart.code s).unrank fork.2).val) := by
    let first := Code.filteredChoice fun x => (localCode (test s x)).filteredPair (child.chart.code x)
    let whole := first.filteredPair (siblings.chart.code s)
    change (((count s).symm ▸ whole).unrank k).val = _
    rw [unrankCast]
    rfl
  ⟨chart,fun s k p =>
    let fork := split s k
    match p with
    | .inr rest => (siblings.lookup s fork.2 rest).enter
    | .inl branch =>
      let selected := choose s fork.1
      let part := unrankPair selected.2
      match branch with
      | none => ⟨((localCode (test s selected.1)).unrank part.1).val.val,1⟩
      | some rest => (child.lookup selected.1 part.2 rest).enter,
    fun s k p => by
      cases p with
      | inr rest =>
        change (siblings.lookup s (split s k).2 rest).enter =
          ⟨b.observe s ((chart.code s).unrank k).val.2 rest,b.visits rest+1⟩
        rw [splitRead]
        dsimp only
        rw [siblings.lookup_exact]
        rfl
      | inl branch =>
        cases branch with
        | none =>
          change _ = (⟨((chart.code s).unrank k).val.1.2.1.val,1⟩ : Reading)
          rw [splitRead]
        | some rest =>
          change _ = (⟨a.observe ((chart.code s).unrank k).val.1.1
            ((chart.code s).unrank k).val.1.2.2 rest,a.visits rest+1⟩ : Reading)
          rw [splitRead]
          dsimp only
          rw [child.lookup_exact]
          rfl⟩

mutual
  def Tree.prepareRestrictedPath : (t : Tree d) → (r : t.Restriction) → t.RestrictedPath r
    | .node w below,⟨test,r⟩ => filteredNode w below test r (below.prepareRestrictedPath r)

  def Forest.prepareRestrictedPath : (f : Forest d) → (r : f.Restriction) → f.RestrictedPath r
    | .empty,r => ⟨(Forest.empty : Forest d).prepareRestricted r,fun _ _ p => p.elim,fun _ _ p => p.elim⟩
    | .add w a b,⟨test,r,v⟩ => filteredBranch w a b test r v (a.prepareRestrictedPath r) (b.prepareRestrictedPath v)
end

mutual
  theorem Tree.prepareRestrictedPath_chart : (t : Tree d) → (r : t.Restriction) →
      (t.prepareRestrictedPath r).chart = t.prepareRestricted r
    | .node w below,⟨test,r⟩ => by
      change filteredNodeChart w below test r (below.prepareRestrictedPath r).chart =
        filteredNodeChart w below test r (below.prepareRestricted r)
      rw [below.prepareRestrictedPath_chart r]

  theorem Forest.prepareRestrictedPath_chart : (f : Forest d) → (r : f.Restriction) →
      (f.prepareRestrictedPath r).chart = f.prepareRestricted r
    | .empty,_ => rfl
    | .add w a b,⟨test,r,v⟩ => by
      change filteredBranchChart w a b test r v (a.prepareRestrictedPath r).chart (b.prepareRestrictedPath v).chart =
        filteredBranchChart w a b test r v (a.prepareRestricted r) (b.prepareRestricted v)
      rw [a.prepareRestrictedPath_chart r,b.prepareRestrictedPath_chart v]
end


/-- An ordinal probe uses the same root weights as the catalog, then follows only the requested path. -/
@[inline] def Tree.readRestrictedOrdinal (t : Tree d) {r : t.Restriction} (cache : t.RestrictedPath r)
    (key : Fin (t.restrictedCatalogUsing r cache.chart).count) (site : t.Location) : Reading :=
  cache.read key site

theorem Tree.readRestrictedOrdinal_exact {t : Tree d} {r : t.Restriction} (cache : t.RestrictedPath r)
    (key : Fin (t.restrictedCatalogUsing r cache.chart).count) (site : t.Location) :
    t.readRestrictedOrdinal cache key site =
      let answer := ((t.restrictedCatalogUsing r cache.chart).code.unrank key).val
      ⟨t.observe answer.1 answer.2 site,t.visits site⟩ := by
  unfold Tree.readRestrictedOrdinal PathChart.read
  dsimp only [Tree.restrictedCatalogUsing,Code.filteredChoice,Code.transport,Code.choice]
  exact cache.lookup_exact _ _ _

end CVLab.NamedTreeCounts
