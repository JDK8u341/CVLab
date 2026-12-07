import CVLab.HighLifeBoundaryBlocks
import CVLab.HighLifeBoundaryIntervalCache

namespace CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles

variable {k w n m : Nat}
variable {base : ClosedView k} {classify : Fin k → Nat}

/-- A compiled contiguous interval in a particular immutable history. -/
structure ClassDirectory.History.Interval (p : History base classify w) (start length : Nat) where
  within : start+length ≤ w
  block : OccurrenceBlock base length
  ordered : ∀ (i : Fin length) (bound : start+i.val < w),
    block.ports.edge i = p.current.index.edges.get ⟨start+i.val,bound⟩

def ClassDirectory.History.intervalEdges (p : History base classify w) (start length : Nat)
    (within : start+length ≤ w) : Fin length → Edge k :=
  fun i => p.current.index.edges.get ⟨start+i.val,by have bound := i.isLt; omega⟩

structure ClassDirectory.History.IntervalBuild (p : History base classify w) (start length : Nat) where
  interval : p.Interval start length
  next : BridgeMemo base
  reads : Nat
  scheduled : Nat

/-- Compile a fresh leaf interval using the existing ordered replay engine. -/
def ClassDirectory.History.compileInterval (p : History base classify w) (start length : Nat)
    (within : start+length ≤ w) (stays : base.PreservesClasses classify) (memo : BridgeMemo base) :
    p.IntervalBuild start length :=
  let replay := ClassDirectory.replay (p.intervalEdges start length within) stays memo
  ⟨⟨within,replay.directory.occurrenceBlock,fun i _ => replay.exact i⟩,
    replay.next,replay.reads,replay.scheduled⟩

/-- A retained suffix is already a certified interval and can be shared directly. -/
def ClassDirectory.History.Cut.rightInterval {p : History base classify w} {cut : Fin (w+1)}
    {memo : BridgeMemo base} (parts : Cut p.current cut memo) : p.Interval cut.val (w-cut.val) :=
  ⟨by have bound := cut.isLt; omega,parts.suffix.directory.occurrenceBlock,fun i _ => parts.suffix.exact i⟩

/-- A retained prefix supplies the corresponding interval without ordered replay. -/
def ClassDirectory.History.Cut.leftInterval {p : History base classify w} {cut : Fin (w+1)}
    {memo : BridgeMemo base} (parts : Cut p.current cut memo) : p.Interval 0 cut.val :=
  ⟨by have bound := cut.isLt; omega,parts.left.occurrenceBlock,fun i bound => by
    simpa only [Nat.zero_add] using parts.leftEdges i (by simpa using bound)⟩

/-- An interval already present in a history keeps the same compiled block after an append. -/
def ClassDirectory.History.Interval.advance {p : History base classify w} {start length : Nat}
    (interval : p.Interval start length) (stays : base.PreservesClasses classify) (edge : Edge k) :
    (p.push stays edge).Interval start length :=
  ⟨Nat.le_trans interval.within (Nat.le_succ _),interval.block,fun i _ => by
    have inside : start+i.val < w := by have slot := i.isLt; have bound := interval.within; omega
    exact (interval.ordered i inside).trans (p.current.push_old stays edge ⟨start+i.val,inside⟩).symm⟩

@[simp] theorem ClassDirectory.History.Interval.advance_block {p : History base classify w} {start length : Nat}
    (interval : p.Interval start length) (stays : base.PreservesClasses classify) (edge : Edge k) :
    (interval.advance stays edge).block = interval.block := rfl

structure ClassDirectory.History.Interval.Connection (p : History base classify w) (start length : Nat) where
  interval : p.Interval start length
  next : BridgeMemo base
  reads : Nat
  linkBits : Nat

/-- Assemble adjacent intervals, preserving both child closures and the original edge order. -/
def ClassDirectory.History.Interval.join {p : History base classify w} {start : Nat}
    (left : p.Interval start n) (right : p.Interval (start+n) m)
    (stays : base.PreservesClasses classify) (memo : BridgeMemo base) :
    Interval.Connection p start (n+m) :=
  let joined := left.block.join right.block stays memo
  have ordered (i : Fin (n+m)) (bound : start+i.val < w) :
      joined.block.ports.edge i = p.current.index.edges.get ⟨start+i.val,bound⟩ := by
    rw [joined.portOrder]
    induction i using Fin.addCases with
    | left a => simpa only [OccurrencePorts.append_edge_left] using left.ordered a _
    | right b =>
      have inside : start+n+b.val < w := by
        change start+(n+b.val) < w at bound
        omega
      rw [OccurrencePorts.append_edge_right,right.ordered b inside]
      congr 1
      exact Fin.ext (Nat.add_assoc start n b.val)
  ⟨⟨by have fits := right.within; omega,joined.block,ordered⟩,
    joined.scan.next,joined.scan.reads,joined.linkBits⟩

theorem ClassDirectory.History.Interval.sameRange {p : History base classify w} {start length : Nat}
    (left right : p.Interval start length) :
    left.block.closure.reaches = right.block.closure.reaches := by
  funext i j
  apply left.block.sameReader (right := right.block) rfl _ i j
  intro a
  have bound : start+a.val < w := by have inside := a.isLt; have size := left.within; omega
  exact (left.ordered a bound).trans (right.ordered a bound).symm

/-- This certificate compares the interval against any standalone directory for its edge sequence. -/
theorem ClassDirectory.History.Interval.read_exact {p : History base classify w} {start length : Nat}
    (interval : p.Interval start length) (reference : ClassDirectory base classify length)
    (order : ∀ (i : Fin length) (bound : start+i.val < w),
      reference.index.edges.get i = p.current.index.edges.get ⟨start+i.val,bound⟩) :
    interval.block.closure.reaches = reference.index.link := by
  funext i j
  apply interval.block.sameReader (right := reference.occurrenceBlock) rfl _ i j
  intro a
  have bound : start+a.val < w := by have inside := a.isLt; have size := interval.within; omega
  exact (interval.ordered a bound).trans (order a bound).symm

theorem ClassDirectory.History.Interval.full_exact {p : History base classify w}
    (interval : p.Interval 0 w) : interval.block.closure.reaches = p.current.index.link :=
  interval.read_exact p.current fun i _ => by
    congr 1
    exact Fin.ext (Nat.zero_add i.val).symm

end CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles
