import CVLab.HighLifeBoundaryRectangles

namespace CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles

open WitnessWindow (Quotient RowBoundary)

variable {k m n : Nat}

/-- Share the index's readers and make the computed feasibility bit available to every row check. -/
def Index.rowBoundary (p : Index k m) (prior : Bool) : RowBoundary k :=
  ⟨prior && p.noNewConflict,p.positive,p.negative,p.reaches⟩

theorem Index.rowBoundary_represents (p : Index k m) (prior : Bool)
    (known : prior = true ↔ ∃ v, p.base.Accepts v) :
    (p.rowBoundary prior).Represents p.view.materialize := by
  refine ⟨p.consistent_exact prior known,funext ?_,funext ?_,funext fun i => funext fun j => ?_⟩
  · exact fun i => (p.view.materialize_positive i).symm
  · exact fun i => (p.view.materialize_negative i).symm
  · exact (p.view.materialize_reaches i j).symm

theorem Index.rowBoundary_exact (p : Index k m) (prior : Bool) (known : prior = true ↔ ∃ v, p.base.Accepts v) :
    (p.rowBoundary prior).Exact p.view.Accepts := by
  intro left right
  rw [(p.rowBoundary_represents prior known).exact p.view.materialize_closed left right]
  exact ⟨fun sound v fit => sound v ((p.view.materialize_accepts v).mpr fit),
    fun sound v fit => sound v ((p.view.materialize_accepts v).mp fit)⟩

def Index.prepareCache (p : Index k m) (program : WitnessWindow.Program k) (prior : Bool)
    (known : prior = true ↔ ∃ v, p.base.Accepts v) : Quotient program p.view.Accepts :=
  Quotient.prepareReading program (p.rowBoundary prior) (p.rowBoundary_exact prior known)

/-- A stricter revision reuses a valid dictionary and table with zero row checks. -/
def Index.restrictCache (p : Index k m) {program : WitnessWindow.Program k} (q : Quotient program p.base.Accepts) :
    Quotient program p.view.Accepts :=
  q.restrict (fun v fit => ((p.accepts v).mp fit).1)

@[simp] theorem Index.restrictCache_count (p : Index k m) {program : WitnessWindow.Program k}
    (q : Quotient program p.base.Accepts) : (p.restrictCache q).entryCount = q.entryCount := rfl

/-- Compare two revisions using only their readers at the ports requested by the dictionary. -/
def Index.siblingProbe (old : Index k m) (next : Index k n) (i : Fin k) : Bool :=
  old.portChanged i || next.portChanged i

theorem Index.siblingProbe_sound (old : Index k m) (next : Index k n) (shared : old.base = next.base) (prior : Bool) :
    WitnessWindow.PortProbe.Sound (old.rowBoundary prior) (next.rowBoundary prior) (old.siblingProbe next) := by
  intro i clear
  obtain ⟨a,b⟩ := Bool.or_eq_false_iff.mp clear
  obtain ⟨⟨onA,offA⟩,pathA⟩ := (old.portUnchanged i).mp a
  obtain ⟨⟨onB,offB⟩,pathB⟩ := (next.portUnchanged i).mp b
  rw [shared] at onA offA pathA
  exact ⟨⟨onA.symm.trans onB,offA.symm.trans offB⟩,fun j => (pathA j).symm.trans (pathB j)⟩

def Index.retargetSibling (old : Index k m) (next : Index k n) (shared : old.base = next.base)
    {program : WitnessWindow.Program k} (q : Quotient program old.view.Accepts) (prior : Bool)
    (known : prior = true ↔ ∃ v, old.base.Accepts v) : Option (Quotient program next.view.Accepts) × Nat :=
  have nextKnown : prior = true ↔ ∃ v, next.base.Accepts v := shared ▸ known
  q.retargetReading (old.rowBoundary prior) (next.rowBoundary prior)
    (old.rowBoundary_exact prior known) (next.rowBoundary_exact prior nextKnown)
    (old.siblingProbe next) (old.siblingProbe_sound next shared prior)

theorem Index.retargetSibling_exact (old : Index k m) (next : Index k n) (shared : old.base = next.base)
    {program : WitnessWindow.Program k} (q : Quotient program old.view.Accepts) (prior : Bool)
    (known : prior = true ↔ ∃ v, old.base.Accepts v) :
    (old.retargetSibling next shared q prior known).1 =
      q.retargetWith (next.rowBoundary prior) (next.rowBoundary_exact prior (shared ▸ known)) := by
  unfold retargetSibling
  apply q.retargetReading_exact

theorem Index.retargetSibling_isSome (old : Index k m) (next : Index k n) (shared : old.base = next.base)
    {program : WitnessWindow.Program k} (q : Quotient program old.view.Accepts) (prior : Bool)
    (known : prior = true ↔ ∃ v, old.base.Accepts v) :
    (old.retargetSibling next shared q prior known).1.isSome = true ↔ q.CompatibleOn next.view.Accepts := by
  unfold retargetSibling
  apply q.retargetReading_isSome

theorem Index.retargetSibling_dense (old : Index k m) (next : Index k n) (shared : old.base = next.base)
    {program : WitnessWindow.Program k} (q : Quotient program old.view.Accepts) (prior : Bool)
    (known : prior = true ↔ ∃ v, old.base.Accepts v) :
    (old.retargetSibling next shared q prior known).1.isSome =
      (q.retarget next.view.materialize next.view.materialize_closed).isSome := by
  apply Bool.eq_iff_iff.mpr
  rw [old.retargetSibling_isSome next shared q prior known,q.retarget_isSome]
  have same : next.view.materialize.Accepts = next.view.Accepts :=
    funext (fun v => propext (next.view.materialize_accepts v))
  unfold Quotient.Compatible
  rw [same]

theorem Index.retargetSibling_checks_le (old : Index k m) (next : Index k n) (shared : old.base = next.base)
    {program : WitnessWindow.Program k} (q : Quotient program old.view.Accepts) (prior : Bool)
    (known : prior = true ↔ ∃ v, old.base.Accepts v) :
    (old.retargetSibling next shared q prior known).2 ≤ program.entryCount := by
  unfold retargetSibling
  apply q.retargetReading_checks_le

/-- Reuse each prepared exit vector across all sampled targets of that source. -/
def Index.sampleProjection (p : Index k m) {program : WitnessWindow.Program k}
    {admitted : (Fin k → Bool) → Prop} {q : Quotient program admitted} (plan : q.Projection) (prior : Bool) :
    plan.Sample (p.rowBoundary prior) :=
  plan.sampleRows (p.rowBoundary prior) p.prepareRow PreparedRow.read p.prepareRow_exact

/-- Evaluate the compiled finite projection on both revisions and reuse its samples during revalidation. -/
def Index.retargetProjected (old : Index k m) (next : Index k n)
    {program : WitnessWindow.Program k} {q : Quotient program old.view.Accepts} (plan : q.Projection)
    (oldPrior nextPrior : Bool) (oldKnown : oldPrior = true ↔ ∃ v, old.base.Accepts v)
    (nextKnown : nextPrior = true ↔ ∃ v, next.base.Accepts v) : Option (Quotient program next.view.Accepts) × Nat :=
  let before := old.sampleProjection plan oldPrior
  let after := next.sampleProjection plan nextPrior
  before.retarget after (old.rowBoundary_exact oldPrior oldKnown) (next.rowBoundary_exact nextPrior nextKnown)

theorem Index.retargetProjected_exact (old : Index k m) (next : Index k n)
    {program : WitnessWindow.Program k} {q : Quotient program old.view.Accepts} (plan : q.Projection)
    (oldPrior nextPrior : Bool) (oldKnown : oldPrior = true ↔ ∃ v, old.base.Accepts v)
    (nextKnown : nextPrior = true ↔ ∃ v, next.base.Accepts v) :
    (old.retargetProjected next plan oldPrior nextPrior oldKnown nextKnown).1 =
      q.retargetWith (next.rowBoundary nextPrior) (next.rowBoundary_exact nextPrior nextKnown) :=
  (old.sampleProjection plan oldPrior).retarget_exact (next.sampleProjection plan nextPrior)
    (old.rowBoundary_exact oldPrior oldKnown) (next.rowBoundary_exact nextPrior nextKnown)

theorem Index.retargetProjected_sibling (old : Index k m) (next : Index k n) (shared : old.base = next.base)
    {program : WitnessWindow.Program k} {q : Quotient program old.view.Accepts} (plan : q.Projection)
    (prior : Bool) (known : prior = true ↔ ∃ v, old.base.Accepts v) :
    let projected := old.retargetProjected next plan prior prior known (shared ▸ known)
    let masked := old.retargetSibling next shared q prior known
    projected.1 = masked.1 ∧ projected.2 ≤ masked.2 := by
  refine ⟨(old.retargetProjected_exact next plan prior prior known (shared ▸ known)).trans
    (old.retargetSibling_exact next shared q prior known).symm,?_⟩
  exact (old.sampleProjection plan prior).retarget_checks_le (next.sampleProjection plan prior)
    (old.rowBoundary_exact prior known) (next.rowBoundary_exact prior (shared ▸ known))
    (old.siblingProbe next) (old.siblingProbe_sound next shared prior)

theorem Index.retargetProjected_isSome (old : Index k m) (next : Index k n)
    {program : WitnessWindow.Program k} {q : Quotient program old.view.Accepts} (plan : q.Projection)
    (oldPrior nextPrior : Bool) (oldKnown : oldPrior = true ↔ ∃ v, old.base.Accepts v)
    (nextKnown : nextPrior = true ↔ ∃ v, next.base.Accepts v) :
    (old.retargetProjected next plan oldPrior nextPrior oldKnown nextKnown).1.isSome = true ↔
      q.CompatibleOn next.view.Accepts := by
  exact (old.sampleProjection plan oldPrior).retarget_isSome (next.sampleProjection plan nextPrior)
    (old.rowBoundary_exact oldPrior oldKnown) (next.rowBoundary_exact nextPrior nextKnown)

end CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles
