import CVLab.NamedTreeOrdinal
import CVLab.DelayedBlockTreePrograms

namespace CVLab.DelayedBlocks.Dense.Named.TreeEncoding

open NamedTreeCounts (Reading)
open IndependentEncoding.Path (bitOf)

private def routeCases (zero : α) (succ : Fin n → α) (i : Fin (n+1)) : α :=
  if h : i.val = 0 then zero else succ ⟨i.val-1,by have := i.isLt; omega⟩

@[simp] private theorem routeCases_zero (zero : α) (succ : Fin n → α) :
    routeCases zero succ 0 = zero := rfl

@[simp] private theorem routeCases_succ (zero : α) (succ : Fin n → α) (i : Fin n) :
    routeCases zero succ i.succ = succ i := by
  simp [routeCases]

/-- The Boolean chooses the incoming edge decoration or the vertex state. -/
def forestLocation (allLife : Bool) : (f : Shape) → Bool → Fin f.size → (f.model allLife).Location
  | .empty,_,i => i.elim0
  | .branch below rest,incoming,i =>
    Fin.addCases
      (fun j : Fin (below.size+1) =>
        .inl (Fin.cases (if incoming then none else some none)
          (fun k => some (some (forestLocation allLife below incoming k))) j))
      (fun k : Fin rest.size => .inr (forestLocation allLife rest incoming k)) i

theorem forestLocation_exact (allLife : Bool) (f : Shape) (state : Fin 2)
    (w : (f.model allLife).Witness state) (incoming : Bool) (i : Fin f.size) :
    (f.model allLife).observe state w (forestLocation allLife f incoming i) =
      let data := unpack allLife f state w
      if incoming then data.marks i else (data.values i).val := by
  induction f generalizing state with
  | empty => exact i.elim0
  | branch below rest hb hr =>
    rcases w with ⟨⟨next,mark,_,child⟩,siblings⟩
    let joined := joinAssignment allLife below rest state next mark
      (unpack allLife below next child) (unpack allLife rest state siblings)
    cases i using Fin.addCases
    case left k =>
      cases k using Fin.cases with
      | zero =>
        change _ = if incoming then joined.marks (rootIndex below rest) else (joined.values (rootIndex below rest)).val
        cases incoming <;>
          simp [forestLocation,Shape.model,Fin.addCases_left,NamedTreeCounts.Forest.observe,
            NamedTreeCounts.Tree.observe,joined,joinAssignment]
      | succ k =>
        change _ = if incoming then joined.marks (lowerIndex below rest k) else (joined.values (lowerIndex below rest k)).val
        simp [forestLocation,Shape.model,Fin.addCases_left,NamedTreeCounts.Forest.observe,
          NamedTreeCounts.Tree.observe,joined,joinAssignment,hb]
    case right k =>
      change _ = if incoming then joined.marks (restIndex below rest k) else (joined.values (restIndex below rest k)).val
      simp [forestLocation,Shape.model,Fin.addCases_right,NamedTreeCounts.Forest.observe,
        joined,joinAssignment,hr]

/-- The cached sizes let a query convert a preorder index into a route
    without measuring each subtree again. -/
structure LocationIndex (allLife : Bool) (f : Shape) where
  span : Nat
  locate : Bool → Fin span → (f.model allLife).Location
  size_exact : span = f.size
  locate_exact : ∀ incoming i, locate incoming i = forestLocation allLife f incoming (Fin.cast size_exact i)

def prepareIndex (allLife : Bool) : (f : Shape) → LocationIndex allLife f
  | .empty => ⟨0,fun _ i => i.elim0,rfl,fun _ i => i.elim0⟩
  | .branch below rest =>
    let left := prepareIndex allLife below
    let right := prepareIndex allLife rest
    let size : Nat := (left.span+1)+right.span
    have same : size = (Shape.branch below rest).size := by
      simp [size,Shape.size,left.size_exact,right.size_exact]
    ⟨size,fun incoming i =>
      Fin.addCases
        (fun j : Fin (left.span+1) =>
          .inl (routeCases (if incoming then none else some none)
            (fun k => some (some (left.locate incoming k))) j))
        (fun j : Fin right.span => .inr (right.locate incoming j)) i,
      same,fun incoming i => by
        cases i using Fin.addCases
        case left j =>
          cases j using Fin.cases with
          | zero =>
            have index : Fin.cast same (Fin.castAdd right.span (0 : Fin (left.span+1))) =
                Fin.castAdd rest.size (0 : Fin (below.size+1)) := Fin.ext rfl
            simp [Fin.addCases_left,index,forestLocation]
          | succ j =>
            have index : Fin.cast same (j.succ.castAdd right.span) =
                (Fin.cast left.size_exact j).succ.castAdd rest.size := Fin.ext rfl
            simp [Fin.addCases_left,index,forestLocation,left.locate_exact]
        case right j =>
          have index : Fin.cast same (j.natAdd (left.span+1)) =
              (Fin.cast right.size_exact j).natAdd (below.size+1) :=
            Fin.ext (by simp [left.size_exact])
          simp [Fin.addCases_right,index,forestLocation,right.locate_exact]⟩

structure Access (allLife : Bool) (f : Shape) where
  path : (f.tree allLife).PathCache
  index : LocationIndex allLife f

def prepareAccess (allLife : Bool) (f : Shape) : Access allLife f :=
  ⟨(f.tree allLife).pathCache,prepareIndex allLife f⟩

def LocationIndex.vertexRoute (index : LocationIndex allLife f) (i : Fin (f.size+1)) : (f.tree allLife).Location :=
  let atIndex : Fin (index.span+1) := Fin.cast (congrArg Nat.succ index.size_exact).symm i
  routeCases none (fun j => some (index.locate false j)) atIndex

def LocationIndex.markRoute (index : LocationIndex allLife f) (i : Fin f.size) : (f.tree allLife).Location :=
  some (index.locate true (Fin.cast index.size_exact.symm i))

abbrev Access.vertexRoute (cache : Access allLife f) (i : Fin (f.size+1)) : (f.tree allLife).Location :=
  cache.index.vertexRoute i

abbrev Access.markRoute (cache : Access allLife f) (i : Fin f.size) : (f.tree allLife).Location :=
  cache.index.markRoute i

private def Access.readPath (cache : Access allLife f) (key : Fin (f.tree allLife).card)
    (p : (f.tree allLife).Location) : Reading :=
  cache.path.val.read (Fin.cast ((f.tree allLife).pathCard cache.path).symm key) p

private theorem Access.readPath_exact (cache : Access allLife f) (key : Fin (f.tree allLife).card)
    (p : (f.tree allLife).Location) :
    cache.readPath key p = (f.tree allLife).readOrdinal cache.path key p := rfl

theorem LocationIndex.vertexRoute_zero (index : LocationIndex allLife f) :
    index.vertexRoute 0 = none := by
  unfold LocationIndex.vertexRoute
  rw [show (Fin.cast (congrArg Nat.succ index.size_exact).symm (0 : Fin (f.size+1))) = 0 from
    Fin.ext rfl]
  rfl

theorem LocationIndex.vertexRoute_succ (index : LocationIndex allLife f) (i : Fin f.size) :
    index.vertexRoute i.succ = some (forestLocation allLife f false i) := by
  unfold LocationIndex.vertexRoute
  rw [show Fin.cast (congrArg Nat.succ index.size_exact).symm i.succ =
    (Fin.cast index.size_exact.symm i).succ from Fin.ext rfl]
  simp only [routeCases_succ,index.locate_exact]
  congr 1

theorem LocationIndex.markRoute_exact (index : LocationIndex allLife f) (i : Fin f.size) :
    index.markRoute i = some (forestLocation allLife f true i) := by
  simp only [LocationIndex.markRoute,index.locate_exact]
  congr 1

def Access.readVertex (cache : Access allLife f) (key : Fin (f.tree allLife).card) (i : Fin (f.size+1)) :
    Reading :=
  cache.readPath key (cache.vertexRoute i)

def Access.readMark (cache : Access allLife f) (key : Fin (f.tree allLife).card) (i : Fin f.size) :
    Reading :=
  cache.readPath key (cache.markRoute i)

theorem Access.readVertex_exact (cache : Access allLife f)
    (key : Fin (f.tree allLife).card) (i : Fin (f.size+1)) :
    ((cache.readVertex key i).value == 1) = ((f.code allLife (f.prepare allLife)).unrank key).bits i := by
  rw [Access.readVertex,Access.readPath_exact,NamedTreeCounts.Tree.readOrdinal_exact]
  let w := ((f.tree allLife).allCodeUsing (f.tree allLife).cache).unrank key
  change ((f.tree allLife).observe w.1 w.2 (cache.index.vertexRoute i) == 1) =
    State.bits (⟨w.1,unpack allLife f w.1 w.2.2⟩ : State allLife f) i
  cases i using Fin.cases with
  | zero => rw [cache.index.vertexRoute_zero]; rfl
  | succ j =>
    rw [cache.index.vertexRoute_succ]
    change ((f.model allLife).observe w.1 w.2.2 (forestLocation allLife f false j) == 1) =
      bitOf ((unpack allLife f w.1 w.2.2).values j)
    rw [forestLocation_exact]
    rfl

theorem Access.readMark_exact (cache : Access allLife f) (key : Fin (f.tree allLife).card) (i : Fin f.size) :
    (cache.readMark key i).value = ((f.code allLife (f.prepare allLife)).unrank key).2.marks i := by
  rw [Access.readMark,Access.readPath_exact,NamedTreeCounts.Tree.readOrdinal_exact,
    Access.markRoute,cache.index.markRoute_exact]
  let w := ((f.tree allLife).allCodeUsing (f.tree allLife).cache).unrank key
  change (f.model allLife).observe w.1 w.2.2 (forestLocation allLife f true i) =
    (unpack allLife f w.1 w.2.2).marks i
  rw [forestLocation_exact]
  rfl

theorem Access.vertex_visits (cache : Access allLife f) (key : Fin (f.tree allLife).card) (i : Fin (f.size+1)) :
    (cache.readVertex key i).visits = (f.tree allLife).visits (cache.vertexRoute i) := by
  rw [Access.readVertex,Access.readPath_exact,NamedTreeCounts.Tree.readOrdinal_exact]

theorem Access.mark_visits (cache : Access allLife f) (key : Fin (f.tree allLife).card) (i : Fin f.size) :
    (cache.readMark key i).visits = (f.tree allLife).visits (cache.markRoute i) := by
  rw [Access.readMark,Access.readPath_exact,NamedTreeCounts.Tree.readOrdinal_exact]

end CVLab.DelayedBlocks.Dense.Named.TreeEncoding
