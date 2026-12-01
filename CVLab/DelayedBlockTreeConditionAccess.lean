import CVLab.NamedTreeRestrictedOrdinal
import CVLab.DelayedBlockTreeConditions
import CVLab.DelayedBlockTreeAccess

namespace CVLab.DelayedBlocks.Dense.Named.TreeEncoding

open NamedTreeCounts (Reading Counted)
open IndependentEncoding.Path (bitOf)

/-- The location index and filtered counting chart are both reused across probes. -/
structure ConditionAccess (allLife : Bool) (f : Shape)
    (pins : Fin (f.size+1) → Fin 2 → Bool) (links : EdgeTests f) where
  path : (f.tree allLife).RestrictedPath (treeCondition allLife f pins links)
  index : LocationIndex allLife f

variable {allLife : Bool} {f : Shape} {pins : Fin (f.size+1) → Fin 2 → Bool} {links : EdgeTests f}

def prepareConditionAccess (allLife : Bool) (f : Shape)
    (pins : Fin (f.size+1) → Fin 2 → Bool) (links : EdgeTests f) : ConditionAccess allLife f pins links :=
  ⟨(f.tree allLife).prepareRestrictedPath (treeCondition allLife f pins links),prepareIndex allLife f⟩

def ConditionAccess.catalog (cache : ConditionAccess allLife f pins links) :
    Counted {a : State allLife f // a.condition pins links} :=
  restrictedStatesUsing allLife f pins links cache.path.chart

theorem prepareConditionAccess_catalog (allLife : Bool) (f : Shape)
    (pins : Fin (f.size+1) → Fin 2 → Bool) (links : EdgeTests f) :
    (prepareConditionAccess allLife f pins links).catalog = restrictedStates allLife f pins links := by
  unfold ConditionAccess.catalog prepareConditionAccess restrictedStates
  rw [NamedTreeCounts.Tree.prepareRestrictedPath_chart]

def ConditionAccess.readVertex (cache : ConditionAccess allLife f pins links) (key : Fin cache.catalog.count)
    (i : Fin (f.size+1)) : Reading :=
  (f.tree allLife).readRestrictedOrdinal cache.path key (cache.index.vertexRoute i)

def ConditionAccess.readMark (cache : ConditionAccess allLife f pins links) (key : Fin cache.catalog.count)
    (i : Fin f.size) : Reading :=
  (f.tree allLife).readRestrictedOrdinal cache.path key (cache.index.markRoute i)

theorem ConditionAccess.readVertex_exact (cache : ConditionAccess allLife f pins links)
    (key : Fin cache.catalog.count) (i : Fin (f.size+1)) :
    ((cache.readVertex key i).value == 1) = (cache.catalog.code.unrank key).val.bits i := by
  rw [ConditionAccess.readVertex,NamedTreeCounts.Tree.readRestrictedOrdinal_exact]
  let w := ((f.tree allLife).restrictedCatalogUsing (treeCondition allLife f pins links)
    cache.path.chart).code.unrank key
  change ((f.tree allLife).observe w.val.1 w.val.2 (cache.index.vertexRoute i) == 1) =
    State.bits (⟨w.val.1,unpack allLife f w.val.1 w.val.2.2⟩ : State allLife f) i
  cases i using Fin.cases with
  | zero => rw [cache.index.vertexRoute_zero]; rfl
  | succ j =>
    rw [cache.index.vertexRoute_succ]
    change ((f.model allLife).observe w.val.1 w.val.2.2 (forestLocation allLife f false j) == 1) =
      bitOf ((unpack allLife f w.val.1 w.val.2.2).values j)
    rw [forestLocation_exact]
    rfl

theorem ConditionAccess.readMark_exact (cache : ConditionAccess allLife f pins links)
    (key : Fin cache.catalog.count) (i : Fin f.size) :
    (cache.readMark key i).value = (cache.catalog.code.unrank key).val.2.marks i := by
  rw [ConditionAccess.readMark,NamedTreeCounts.Tree.readRestrictedOrdinal_exact,cache.index.markRoute_exact]
  let w := ((f.tree allLife).restrictedCatalogUsing (treeCondition allLife f pins links)
    cache.path.chart).code.unrank key
  change (f.model allLife).observe w.val.1 w.val.2.2 (forestLocation allLife f true i) =
    (unpack allLife f w.val.1 w.val.2.2).marks i
  rw [forestLocation_exact]
  rfl

theorem ConditionAccess.vertex_visits (cache : ConditionAccess allLife f pins links)
    (key : Fin cache.catalog.count) (i : Fin (f.size+1)) :
    (cache.readVertex key i).visits = (f.tree allLife).visits (cache.index.vertexRoute i) := by
  rw [ConditionAccess.readVertex,NamedTreeCounts.Tree.readRestrictedOrdinal_exact]

theorem ConditionAccess.mark_visits (cache : ConditionAccess allLife f pins links)
    (key : Fin cache.catalog.count) (i : Fin f.size) :
    (cache.readMark key i).visits = (f.tree allLife).visits (cache.index.markRoute i) := by
  rw [ConditionAccess.readMark,NamedTreeCounts.Tree.readRestrictedOrdinal_exact]

def ConditionAccess.bits (cache : ConditionAccess allLife f pins links)
    (key : Fin cache.catalog.count) (i : Fin (f.size+1)) : Bool :=
  (cache.readVertex key i).value == 1

theorem ConditionAccess.bits_exact (cache : ConditionAccess allLife f pins links) (key : Fin cache.catalog.count) :
    cache.bits key = (cache.catalog.code.unrank key).val.bits :=
  funext (cache.readVertex_exact key)

end CVLab.DelayedBlocks.Dense.Named.TreeEncoding
