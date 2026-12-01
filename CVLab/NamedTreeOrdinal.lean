import CVLab.NamedTreeCounts

namespace CVLab.NamedTreeCounts

mutual
  def Tree.Location : Tree d → Type
    | .node _ children => Option children.Location

  /-- The empty left path reads the decoration of the incoming edge.
      A nonempty left path enters its child. -/
  def Forest.Location : Forest d → Type
    | .empty => Empty
    | .add _ child siblings => Sum (Option child.Location) siblings.Location
end

mutual
  def Tree.observe : (t : Tree d) → (s : Fin d) → t.Witness s → t.Location → Nat
    | .node _ _, s, _, none => s.val
    | .node _ children, s, w, some p => children.observe s w.2 p

  def Forest.observe : (f : Forest d) → (s : Fin d) → f.Witness s → f.Location → Nat
    | .empty, _, _, p => p.elim
    | .add _ _ _, _, w, .inl none => w.1.2.1.val
    | .add _ child _, _, w, .inl (some p) => child.observe w.1.1 w.1.2.2 p
    | .add _ _ siblings, s, w, .inr p => siblings.observe s w.2 p
end

mutual
  def Tree.visits : (t : Tree d) → t.Location → Nat
    | .node _ _, none => 1
    | .node _ children, some p => children.visits p + 1

  def Forest.visits : (f : Forest d) → f.Location → Nat
    | .empty, p => p.elim
    | .add _ _ _, .inl none => 1
    | .add _ child _, .inl (some p) => child.visits p + 1
    | .add _ _ siblings, .inr p => siblings.visits p + 1
end

structure Reading where
  value : Nat
  visits : Nat
  deriving Repr, DecidableEq

def Reading.enter (child : Reading) : Reading := ⟨child.value,child.visits+1⟩

/-- The lookup closure reads a single path. Its chart counts and orders
    the same witnesses as the full codec. -/
structure PathChart (W : Fin d → Type) (L : Type) (observe : (s : Fin d) → W s → L → Nat)
    (visits : L → Nat) where
  chart : Chart W
  lookup : (s : Fin d) → Fin (chart.row.get s) → L → Reading
  lookup_exact : ∀ s k p, lookup s k p = ⟨observe s ((chart.code s).unrank k) p,visits p⟩

private theorem get_ofFn (f : Fin n → α) (i : Fin n) : (Vector.ofFn f).get i = f i :=
  Vector.getElem_ofFn i.isLt

private def nodeChart {W : Fin d → Type} (weight : Fin d → Nat) (child : Chart W) :
    Chart (fun s => Fin (weight s) × W s) :=
  let row := Vector.ofFn fun s => weight s * child.row.get s
  ⟨row,fun s =>
    have count : row.get s = weight s * child.row.get s := get_ofFn _ _
    count ▸ (Code.identity (weight s)).product (child.code s)⟩

private def branchChart {W U : Fin d → Type} (edge : Fin d → Fin d → Nat) (a : Chart W) (b : Chart U) :
    Chart (fun s => ((next : Fin d) × Fin (edge s next) × W next) × U s) :=
  let row := Vector.ofFn fun s => pass edge a.row s * b.row.get s
  ⟨row,fun s =>
    have count : row.get s = pass edge a.row s * b.row.get s := get_ofFn _ _
    let choice := Code.choice fun k => (Code.identity (edge s k)).product (a.code k)
    count ▸ choice.product (b.code s)⟩

private theorem unrank_cast {n m : Nat} (codec : Code A n) (same : n = m) (i : Fin m) :
    (same ▸ codec : Code A m).unrank i = codec.unrank (Fin.cast same.symm i) := by
  cases same
  rfl

private def nodePath (weight : Fin d → Nat) (children : Forest d)
    (under : PathChart children.Witness children.Location children.observe children.visits) :
    PathChart (Tree.node weight children).Witness (Tree.node weight children).Location
      (Tree.node weight children).observe (Tree.node weight children).visits :=
  let chart := nodeChart weight under.chart
  have count (s : Fin d) : chart.row.get s = weight s * under.chart.row.get s := get_ofFn _ _
  ⟨chart,fun s k p => match p with
    | none => ⟨s.val,1⟩
    | some rest => (under.lookup s (unrankPair (Fin.cast (count s) k)).2 rest).enter,
    fun s k p => by
      cases p with
      | none => rfl
      | some rest =>
        change _ = (⟨children.observe s ((chart.code s).unrank k).2 rest,children.visits rest + 1⟩ : Reading)
        simp only [chart,nodeChart,unrank_cast,Code.product]
        rw [under.lookup_exact]
        rfl⟩

private def branchPath (edge : Fin d → Fin d → Nat) (child : Tree d) (siblings : Forest d)
    (a : PathChart child.Witness child.Location child.observe child.visits)
    (b : PathChart siblings.Witness siblings.Location siblings.observe siblings.visits) :
    PathChart (Forest.add edge child siblings).Witness (Forest.add edge child siblings).Location
      (Forest.add edge child siblings).observe (Forest.add edge child siblings).visits :=
  let chart := branchChart edge a.chart b.chart
  have count (s : Fin d) : chart.row.get s = pass edge a.chart.row s * b.chart.row.get s := get_ofFn _ _
  let split (s : Fin d) (k : Fin (chart.row.get s)) := unrankPair (Fin.cast (count s) k)
  let route (s : Fin d) (key : Fin (pass edge a.chart.row s)) :=
    WeightedChoiceCode.decode (fun next => edge s next * a.chart.row.get next) key
  have leftPart (s : Fin d) (k : Fin (chart.row.get s)) :
      ((chart.code s).unrank k).1 =
        let step := route s (split s k).1
        let localCode := unrankPair step.2
        ⟨step.1,localCode.1,(a.chart.code step.1).unrank localCode.2⟩ := by
    let choice := Code.choice fun next => (Code.identity (edge s next)).product (a.chart.code next)
    let whole := choice.product (b.chart.code s)
    change (((count s).symm ▸ whole).unrank k).1 = _
    rw [unrank_cast]
    rfl
  ⟨chart,fun s k p => match p with
    | .inr rest => (b.lookup s (split s k).2 rest).enter
    | .inl rest =>
      let step := route s (split s k).1
      let localCode := unrankPair step.2
      match rest with
      | none => ⟨localCode.1.val,1⟩
      | some loc => (a.lookup step.1 localCode.2 loc).enter,
    fun s k p => by
      cases p with
      | inr rest =>
        change _ = (⟨siblings.observe s ((chart.code s).unrank k).2 rest,siblings.visits rest + 1⟩ : Reading)
        simp only [chart,branchChart,unrank_cast,Code.product]
        rw [b.lookup_exact]
        rfl
      | inl rest =>
        cases rest with
        | none =>
          change _ = (⟨((chart.code s).unrank k).1.2.1.val,1⟩ : Reading)
          rw [leftPart]
        | some loc =>
          change _ = (⟨child.observe ((chart.code s).unrank k).1.1
            ((chart.code s).unrank k).1.2.2 loc, child.visits loc + 1⟩ : Reading)
          rw [leftPart]
          dsimp only
          rw [a.lookup_exact]
          rfl⟩

mutual
  def Tree.preparePath : (t : Tree d) → PathChart t.Witness t.Location t.observe t.visits
    | .node w children => nodePath w children children.preparePath

  def Forest.preparePath : (f : Forest d) → PathChart f.Witness f.Location f.observe f.visits
    | .empty => ⟨(Forest.empty : Forest d).prepare,fun _ _ p => p.elim,fun _ _ p => p.elim⟩
    | .add e a b => branchPath e a b a.preparePath b.preparePath
end

mutual
  theorem Tree.preparePath_chart : (t : Tree d) → t.preparePath.chart = t.prepare
    | .node w children => by
      change nodeChart w children.preparePath.chart = nodeChart w children.prepare
      rw [Forest.preparePath_chart children]

  theorem Forest.preparePath_chart : (f : Forest d) → f.preparePath.chart = f.prepare
    | .empty => rfl
    | .add e a b => by
      change branchChart e a.preparePath.chart b.preparePath.chart = branchChart e a.prepare b.prepare
      rw [Tree.preparePath_chart a,Forest.preparePath_chart b]
end

abbrev Tree.PathCache (t : Tree d) :=
  {p : PathChart t.Witness t.Location t.observe t.visits // p.chart = t.prepare}

def Tree.pathCache (t : Tree d) : t.PathCache := ⟨t.preparePath,t.preparePath_chart⟩

theorem Tree.pathCard (t : Tree d) (cache : t.PathCache) :
    WeightedChoiceCode.total d cache.val.chart.row.get = t.card := by
  rw [cache.property,t.prepare_exact]
  rfl

@[inline] def PathChart.read {W : Fin d → Type} {observe : (s : Fin d) → W s → L → Nat}
    {visits : L → Nat} (chart : PathChart W L observe visits)
    (key : Fin (WeightedChoiceCode.total d chart.chart.row.get)) (p : L) : Reading :=
  let pick := WeightedChoiceCode.decode chart.chart.row.get key
  chart.lookup pick.1 pick.2 p

def Tree.readOrdinal (t : Tree d) (cache : t.PathCache) (key : Fin t.card) (p : t.Location) : Reading :=
  cache.val.read (Fin.cast (t.pathCard cache).symm key) p

theorem Tree.readOrdinal_exact (t : Tree d) (cache : t.PathCache) (key : Fin t.card) (p : t.Location) :
    t.readOrdinal cache key p =
      let w := (t.allCodeUsing t.cache).unrank key
      ⟨t.observe w.1 w.2 p,t.visits p⟩ := by
  have same : (⟨cache.val.chart,by rw [cache.property,t.prepare_exact]⟩ : t.Prepared) = t.cache :=
    Subtype.ext cache.property
  rw [← same]
  let codec := Code.choice cache.val.chart.code
  have read {n : Nat} (good : WeightedChoiceCode.total d cache.val.chart.row.get = n) (k : Fin n) :
      (let pick := WeightedChoiceCode.decode cache.val.chart.row.get (Fin.cast good.symm k)
       cache.val.lookup pick.1 pick.2 p) =
      let w := ((good ▸ codec : Code ((s : Fin d) × t.Witness s) n)).unrank k
      ⟨t.observe w.1 w.2 p,t.visits p⟩ := by
    cases good
    dsimp only [codec,Code.choice,Fin.cast]
    exact cache.val.lookup_exact _ _ _
  exact read (t.pathCard cache) key

end CVLab.NamedTreeCounts
