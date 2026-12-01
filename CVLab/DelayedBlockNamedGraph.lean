import CVLab.DelayedBlockDensePairs
import CVLab.FiniteBlocking

namespace CVLab.DelayedBlocks.Dense.Named

open FiniteBlocking (Flags Notice Network bucket mem_bucket)

def low : Glyph := ⟨true,false⟩
def up : Glyph := ⟨false,true⟩
def both : Glyph := ⟨true,true⟩

/-- An allowed subset of the four glyphs, recorded in four Boolean fields. -/
structure Mask where
  blank : Bool
  low : Bool
  up : Bool
  both : Bool
  deriving DecidableEq, Repr

def Mask.all : Mask := ⟨true,true,true,true⟩

def Mask.allows (mask : Mask) (glyph : Glyph) : Bool :=
  match glyph.below,glyph.above with
  | false,false => mask.blank
  | true,false => mask.low
  | false,true => mask.up
  | true,true => mask.both

def Mask.meet (a b : Mask) : Mask :=
  ⟨a.blank && b.blank,a.low && b.low,a.up && b.up,a.both && b.both⟩

theorem Mask.meet_allows (a b : Mask) (glyph : Glyph) :
    (a.meet b).allows glyph = (a.allows glyph && b.allows glyph) := by
  rcases glyph with ⟨left,right⟩
  cases left <;> cases right <;> rfl

/-- Each physical occurrence of a name must have the same assigned glyph.
    Edge lists can include repetitions and self-edges. -/
structure Graph (n : Nat) where
  domains : Vector Mask n
  east : List (Fin n × Fin n)
  north : List (Fin n × Fin n)

def Graph.Solution (graph : Graph n) (high : Bool) (pick : Fin n → Glyph) : Prop :=
  (∀ i, (graph.domains.get i).allows (pick i) = true) ∧
  (∀ e ∈ graph.east, horizontal high (pick e.1) (pick e.2) = true) ∧
  (∀ e ∈ graph.north, vertical high (pick e.1) (pick e.2) = true)

def Graph.check (graph : Graph n) (high : Bool) (pick : Fin n → Glyph) : Bool :=
  ((List.finRange n).all fun i => (graph.domains.get i).allows (pick i)) &&
  (graph.east.all fun e => horizontal high (pick e.1) (pick e.2)) &&
  (graph.north.all fun e => vertical high (pick e.1) (pick e.2))

theorem Graph.check_exact (graph : Graph n) (high : Bool) (pick : Fin n → Glyph) :
    graph.check high pick = true ↔ graph.Solution high pick := by
  simp [Graph.check,Graph.Solution,Bool.and_eq_true,List.all_eq_true,mem_finRange,and_assoc]

def Graph.network (graph : Graph n) : Network n :=
  ⟨fun i => !(graph.domains.get i).blank,
    fun i => ⟨!(graph.domains.get i).up,!(graph.domains.get i).low⟩,
    bucket ((graph.east.map fun e => (e.2,Notice.mk e.1 true)) ++
      (graph.north.map fun e => (e.1,Notice.mk e.2 false)))⟩

private theorem upper_notice (graph : Graph n) (source target : Fin n) :
    (⟨target,true⟩ : Notice n) ∈ graph.network.outgoing.get source ↔ (target,source) ∈ graph.east := by
  simp only [Graph.network,mem_bucket,List.mem_append,List.mem_map,Prod.mk.injEq,Notice.mk.injEq,heq_eq_eq]
  constructor
  · rintro (⟨⟨a,b⟩,mem,equal⟩|⟨⟨a,b⟩,mem,equal⟩)
    · obtain ⟨rfl,rfl,_⟩ := equal
      exact mem
    · exact False.elim (by have := equal.2.2; contradiction)
  · intro mem
    exact .inl ⟨(target,source),mem,rfl,rfl,True.intro⟩

private theorem lower_notice (graph : Graph n) (source target : Fin n) :
    (⟨target,false⟩ : Notice n) ∈ graph.network.outgoing.get source ↔ (source,target) ∈ graph.north := by
  simp only [Graph.network,mem_bucket,List.mem_append,List.mem_map,Prod.mk.injEq,Notice.mk.injEq,heq_eq_eq]
  constructor
  · rintro (⟨⟨a,b⟩,mem,equal⟩|⟨⟨a,b⟩,mem,equal⟩)
    · exact False.elim (by have := equal.2.2; contradiction)
    · obtain ⟨rfl,rfl,_⟩ := equal
      exact mem
  · intro mem
    exact .inr ⟨(source,target),mem,rfl,rfl,True.intro⟩

private theorem life_east (a b : Glyph) :
    horizontal false a b = true ↔ (a = up → b ≠ both) := by
  rcases a with ⟨a₁,a₂⟩
  rcases b with ⟨b₁,b₂⟩
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> decide

private theorem life_north (a b : Glyph) :
    vertical false a b = true ↔ (a = both → b ≠ low) := by
  rcases a with ⟨a₁,a₂⟩
  rcases b with ⟨b₁,b₂⟩
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> decide

private theorem high_east (a b : Glyph) :
    horizontal true a b = true ↔ (a = both → b ≠ both) := by
  rcases a with ⟨a₁,a₂⟩
  rcases b with ⟨b₁,b₂⟩
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> decide

private theorem upper_block (graph : Graph n) (full : Fin n → Prop) (i : Fin n) :
    graph.network.Blocked full i true ↔ (graph.domains.get i).up = false ∨
      ∃ j, full j ∧ (i,j) ∈ graph.east := by
  change ((!(graph.domains.get i).up) = true ∨
    ∃ j, full j ∧ (⟨i,true⟩ : Notice n) ∈ graph.network.outgoing.get j) ↔ _
  simp [upper_notice]

private theorem lower_block (graph : Graph n) (full : Fin n → Prop) (i : Fin n) :
    graph.network.Blocked full i false ↔ (graph.domains.get i).low = false ∨
      ∃ j, full j ∧ (j,i) ∈ graph.north := by
  change ((!(graph.domains.get i).low) = true ∨
    ∃ j, full j ∧ (⟨i,false⟩ : Notice n) ∈ graph.network.outgoing.get j) ↔ _
  simp [lower_notice]

private theorem solution_closed (graph : Graph n) (pick : Fin n → Glyph) (valid : graph.Solution false pick) :
    graph.network.Closed (fun i => pick i = both) := by
  intro i eligible blockedUp blockedLow
  have noBlank : pick i ≠ Glyph.blank := by
    intro eq
    have notAllowed : (graph.domains.get i).blank = false := by simpa [Graph.network] using eligible
    have yes := valid.1 i
    rw [eq] at yes
    exact (Bool.eq_false_iff.mp notAllowed) yes
  have noUpper : pick i ≠ up := by
    intro eq
    rcases (upper_block graph _ i).mp blockedUp with absent|⟨j,full,edge⟩
    · have yes := valid.1 i
      rw [eq] at yes
      exact (Bool.eq_false_iff.mp absent) yes
    · exact (life_east _ _).mp (valid.2.1 (i,j) edge) eq full
  have noLower : pick i ≠ low := by
    intro eq
    rcases (lower_block graph _ i).mp blockedLow with absent|⟨j,full,edge⟩
    · have yes := valid.1 i
      rw [eq] at yes
      exact (Bool.eq_false_iff.mp absent) yes
    · exact (life_north _ _).mp (valid.2.2 (j,i) edge) full eq
  have four (g : Glyph) : g = Glyph.blank ∨ g = low ∨ g = up ∨ g = both := by
    rcases g with ⟨x,y⟩
    cases x <;> cases y <;> decide
  rcases four (pick i) with h|h|h|h
  · exact (noBlank h).elim
  · exact (noLower h).elim
  · exact (noUpper h).elim
  · exact h

private def lifeReady (m : Mask) (f : Flags) : Bool := !m.blank && f.both

private def lifeChoice (m : Mask) (f : Flags) : Glyph :=
  if lifeReady m f then both else if m.blank then Glyph.blank else if f.upper then low else up

private theorem lifeChoice_contract (m : Mask) (f : Flags) :
    (lifeChoice m f = both ↔ lifeReady m f = true) ∧
    (lifeChoice m f = up → f.upper = false) ∧
    (lifeChoice m f = low → f.lower = false) ∧
    (((m.up = false → f.upper = true) ∧ (m.low = false → f.lower = true) ∧
      (lifeReady m f = true → m.both = true)) → m.allows (lifeChoice m f) = true) := by
  rcases m with ⟨z,l,u,b⟩
  rcases f with ⟨x,y⟩
  cases z <;> cases l <;> cases u <;> cases b <;> cases x <;> cases y <;> decide

def Graph.lifeCandidate (graph : Graph n) : Vector Glyph n :=
  let state := graph.network.solve
  Vector.ofFn fun i => lifeChoice (graph.domains.get i) (state.marked.get i)

private theorem life_pick (graph : Graph n) (i : Fin n) :
    graph.lifeCandidate.get i = lifeChoice (graph.domains.get i) (graph.network.solve.marked.get i) :=
  Vector.getElem_ofFn i.isLt

private theorem full_capacity (graph : Graph n) (pick : Fin n → Glyph) (valid : graph.Solution false pick)
    (i : Fin n) (forced : graph.network.Forced i) : (graph.domains.get i).both = true := by
  have eq := forced (fun j => pick j = both) (solution_closed graph pick valid)
  have allowed := valid.1 i
  rwa [eq] at allowed

theorem Graph.lifeCandidate_valid (graph : Graph n) (allowed : ∀ i, i ∈ graph.network.solve.done →
    (graph.domains.get i).both = true) : graph.Solution false graph.lifeCandidate.get := by
  let net := graph.network
  let state := net.solve
  have block (i : Fin n) (side : Bool) :
      (state.marked.get i).get side = true ↔ net.Blocked (· ∈ state.done) i side := net.marked_exact i side
  have picked (i : Fin n) := lifeChoice_contract (graph.domains.get i) (state.marked.get i)
  have full (i : Fin n) : graph.lifeCandidate.get i = both ↔ i ∈ state.done := by
    rw [life_pick,(picked i).1]
    exact net.ready_exact i
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [life_pick]
    apply (picked i).2.2.2
    refine ⟨?_,?_,?_⟩
    · intro absent
      exact (block i true).mpr ((upper_block graph _ i).mpr (.inl absent))
    · intro absent
      exact (block i false).mpr ((lower_block graph _ i).mpr (.inl absent))
    · intro ready
      exact allowed i ((net.ready_exact i).mp ready)
  · intro ⟨i,j⟩ edge
    apply (life_east _ _).mpr
    intro only fullNext
    have dark : (state.marked.get i).upper = false := (picked i).2.1 ((life_pick graph i).symm.trans only)
    have blocked : (state.marked.get i).upper = true := (block i true).mpr
      ((upper_block graph _ i).mpr (.inr ⟨j,(full j).mp fullNext,edge⟩))
    rw [dark] at blocked
    contradiction
  · intro ⟨i,j⟩ edge
    apply (life_north _ _).mpr
    intro fullPrev only
    have dark : (state.marked.get j).lower = false := (picked j).2.2.1 ((life_pick graph j).symm.trans only)
    have blocked : (state.marked.get j).lower = true := (block j false).mpr
      ((lower_block graph _ j).mpr (.inr ⟨i,(full i).mp fullPrev,edge⟩))
    rw [dark] at blocked
    contradiction

/-- A forced name whose domain excludes the joint template is exactly a
    Life obstruction. The worklist returns all forced names. -/
theorem Graph.life_satisfiable (graph : Graph n) :
    (∃ pick, graph.Solution false pick) ↔
      ∀ i ∈ graph.network.solve.done, (graph.domains.get i).both = true := by
  constructor
  · rintro ⟨pick,valid⟩ i seen
    exact full_capacity graph pick valid i ((graph.network.done_exact i).mp seen)
  · exact fun good => ⟨graph.lifeCandidate.get,graph.lifeCandidate_valid good⟩

private def highChoice (m : Mask) : Glyph :=
  if m.blank then Glyph.blank else if m.low then low else if m.up then up else both

private theorem highChoice_contract (m : Mask) (g : Glyph) (allowed : m.allows g = true) :
    m.allows (highChoice m) = true ∧ (highChoice m = both → g = both) := by
  rcases m with ⟨z,l,u,b⟩
  rcases g with ⟨x,y⟩
  cases z <;> cases l <;> cases u <;> cases b <;> cases x <;> cases y <;> revert allowed <;> decide

def Graph.highCandidate (graph : Graph n) : Vector Glyph n := Vector.ofFn fun i => highChoice (graph.domains.get i)

private theorem high_complete (graph : Graph n) (pick : Fin n → Glyph) (valid : graph.Solution true pick) :
    graph.Solution true graph.highCandidate.get := by
  have candidate (i : Fin n) : graph.highCandidate.get i = highChoice (graph.domains.get i) :=
    Vector.getElem_ofFn i.isLt
  have works (i : Fin n) : (graph.domains.get i).allows (graph.highCandidate.get i) = true ∧
      (graph.highCandidate.get i = both → pick i = both) := by
    rw [candidate]
    exact highChoice_contract _ _ (valid.1 i)
  refine ⟨fun i => (works i).1,?_,?_⟩
  · intro e member
    apply (high_east _ _).mpr
    intro a b
    exact (high_east _ _).mp (valid.2.1 e member) ((works e.1).2 a) ((works e.2).2 b)
  · intro e _
    rfl

structure Witness (graph : Graph n) (high : Bool) where
  values : Vector Glyph n
  valid : graph.Solution high values.get

/-- Construct one exact assignment to names and check its local edges.
    No list of alternative global configurations is generated. -/
def Graph.solve (graph : Graph n) (high : Bool) : Option (Witness graph high) :=
  let picked := if high then graph.highCandidate else graph.lifeCandidate
  if h : graph.check high picked.get = true then some ⟨picked,(graph.check_exact high _).mp h⟩ else none

theorem Graph.solve_exact (graph : Graph n) (high : Bool) :
    (∃ answer, graph.solve high = some answer) ↔ ∃ pick, graph.Solution high pick := by
  constructor
  · rintro ⟨answer,_⟩
    exact ⟨answer.values.get,answer.valid⟩
  · rintro ⟨pick,valid⟩
    cases high
    · have checks := (graph.check_exact false _).mpr
        (graph.lifeCandidate_valid ((graph.life_satisfiable).mp ⟨pick,valid⟩))
      unfold Graph.solve
      simp only [Bool.false_eq_true,if_false,checks,dif_pos]
      exact ⟨_,rfl⟩
    · have checks := (graph.check_exact true _).mpr (high_complete graph pick valid)
      unfold Graph.solve
      simp only [if_true,checks,dif_pos]
      exact ⟨_,rfl⟩

end CVLab.DelayedBlocks.Dense.Named
