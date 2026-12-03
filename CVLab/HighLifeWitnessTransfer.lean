import CVLab.HighLifeWitnessStability

namespace CVLab.HighLifeRowBlocks.Clause

/-- Boundary transfer for least witnesses. Each outgoing bit is a fixed bit
    or an OR of specified incoming bits. -/
structure WitnessTransfer (input output : Nat) where
  forced : Vector Bool output
  routes : Vector (Vector Bool input) output

def WitnessTransfer.run (transfer : WitnessTransfer input output) (v : Fin input → Bool) (j : Fin output) : Bool :=
  transfer.forced.get j || (List.finRange input).any (fun i => v i && (transfer.routes.get j).get i)

theorem WitnessTransfer.run_true (transfer : WitnessTransfer input output) (v : Fin input → Bool) (j : Fin output) :
    transfer.run v j = true ↔ transfer.forced.get j = true ∨ ∃ i, v i = true ∧ (transfer.routes.get j).get i = true := by
  simp [run,List.any_eq_true,mem_finRange]

def WitnessTransfer.identity (width : Nat) : WitnessTransfer width width :=
  ⟨Vector.replicate width false,Vector.ofFn fun j => Vector.ofFn fun i => i == j⟩

theorem WitnessTransfer.run_identity (v : Fin k → Bool) : (identity k).run v = v := by
  funext j
  apply Bool.eq_iff_iff.mpr
  rw [run_true]
  simp [identity,Vector.get]

def WitnessTransfer.compose (first : WitnessTransfer h p) (next : WitnessTransfer p k) : WitnessTransfer h k :=
  ⟨Vector.ofFn (next.run first.forced.get),
   Vector.ofFn fun j => Vector.ofFn fun i => (List.finRange p).any
    (fun mid => (first.routes.get mid).get i && (next.routes.get j).get mid)⟩

theorem WitnessTransfer.run_compose (first : WitnessTransfer h p) (next : WitnessTransfer p k) (v : Fin h → Bool) :
    (first.compose next).run v = next.run (first.run v) := by
  funext j
  apply Bool.eq_iff_iff.mpr
  have force : (first.compose next).forced.get j = next.run first.forced.get j := Vector.getElem_ofFn j.isLt
  have links (i : Fin h) : ((first.compose next).routes.get j).get i = (List.finRange p).any
      (fun mid => (first.routes.get mid).get i && (next.routes.get j).get mid) := by
    have row : (first.compose next).routes.get j = Vector.ofFn (fun i => (List.finRange p).any
        (fun mid => (first.routes.get mid).get i && (next.routes.get j).get mid)) := Vector.getElem_ofFn j.isLt
    rw [row]
    exact Vector.getElem_ofFn i.isLt
  rw [run_true,run_true,force]
  simp only [links,List.any_eq_true,mem_finRange,true_and,Bool.and_eq_true_iff]
  constructor
  · rintro (both | ⟨i,live,pivot,firstLeg,secondLeg⟩)
    · have norm := (run_true next first.forced.get j).mp both
      rcases norm with b | ⟨mid,seed,to⟩
      · exact Or.inl b
      · exact Or.inr ⟨mid,(run_true first v mid).mpr (Or.inl seed),to⟩
    · exact Or.inr ⟨pivot,(run_true first v pivot).mpr (Or.inr ⟨i,live,firstLeg⟩),secondLeg⟩
  · rintro (fixed | ⟨pivot,signature,secondLeg⟩)
    · exact Or.inl ((run_true next first.forced.get j).mpr (Or.inl fixed))
    · rcases (run_true first v pivot).mp signature with fixed | ⟨i,live,firstLeg⟩
      · exact Or.inl ((run_true next first.forced.get j).mpr (Or.inr ⟨pivot,fixed,secondLeg⟩))
      · exact Or.inr ⟨i,live,pivot,firstLeg,secondLeg⟩

theorem WitnessTransfer.run_assoc (first : WitnessTransfer h p) (second : WitnessTransfer p k)
    (third : WitnessTransfer k r) (v : Fin h → Bool) :
    ((first.compose second).compose third).run v = (first.compose (second.compose third)).run v := by
  simp only [run_compose]

def WitnessTransfer.fromBag (table : Summary n) (outside : Fin k → Fin n) (inside : Fin h → Fin n) : WitnessTransfer k h :=
  ⟨Vector.ofFn (table.positive.get ∘ inside),Vector.ofFn fun j => Vector.ofFn fun i => table.reaches (outside i) (inside j)⟩

theorem WitnessTransfer.run_fromBag (table : Summary n) (outside : Fin k → Fin n) (inside : Fin h → Fin n)
    (v : Fin k → Bool) : (fromBag table outside inside).run v = table.choose outside v ∘ inside := by
  funext j
  simp [fromBag,run,Summary.choose,Summary.reaches,Vector.get]

structure WitnessRoute (h k : Nat) where
  summary : Summary k
  descend : WitnessTransfer k h

def WitnessRoute.query (route : WitnessRoute h k) (target : WitnessView n h) (v : Fin k → Bool) : Address n → Option Bool :=
  let atTarget := Vector.ofFn (route.descend.run v)
  target.query atTarget.get

/-- Compile only the frames on the route. A bag's closure supplies both its
    root summary and its local least-witness transfer. -/
def WitnessPath.prepareRoute (start : Summary h) : WitnessPath n h k → WitnessRoute h k
  | .here => ⟨start,WitnessTransfer.identity h⟩
  | .left a inside sibling =>
    let child := prepareRoute start inside
    let table := summarize (a.constraints child.summary sibling.view.summary) id
    ⟨table.restrict a.keep,(WitnessTransfer.fromBag table a.keep a.leftSlot).compose child.descend⟩
  | .right a sibling inside =>
    let child := prepareRoute start inside
    let table := summarize (a.constraints sibling.view.summary child.summary) id
    ⟨table.restrict a.keep,(WitnessTransfer.fromBag table a.keep a.rightSlot).compose child.descend⟩

theorem WitnessPath.prepareRoute_summary (path : WitnessPath n h k) (start : Summary h) :
    (path.prepareRoute start).summary = path.summaryPath.plug start := by
  induction path with
  | here => rfl
  | left a inside stable ih => simp [prepareRoute,summaryPath,SummaryPath.plug,ih,Assembly.join,restrict_summarize]
  | right a stable inside ih => simp [prepareRoute,summaryPath,SummaryPath.plug,ih,Assembly.join,restrict_summarize]

def WitnessPath.address (tail : Address n) : WitnessPath n h k → Address n
  | .here => tail
  | .left _ inside _ => .left (address tail inside)
  | .right _ _ inside => .right (address tail inside)

theorem WitnessPath.address_compose (outer : WitnessPath n h k) (inner : WitnessPath n j h) (tail : Address n) :
    (WitnessPath.compose inner outer).address tail = outer.address (inner.address tail) := by
  induction outer with
  | here => rfl
  | left _ _ _ ih => simp [compose,address,ih]
  | right _ _ _ ih => simp [compose,address,ih]

theorem WitnessPath.prepareRoute_read (path : WitnessPath n h k) {new : NamedNetwork n h} (leaf : Prepared new)
    (v : Fin k → Bool) (tail : Address n) :
    (path.apply leaf).view.query v (path.address tail) =
      (path.prepareRoute leaf.view.summary).query leaf.view v tail := by
  unfold WitnessRoute.query
  have snapshot {a : Nat} (f : Fin a → Bool) : (Vector.ofFn f).get = f := funext fun i => Vector.getElem_ofFn i.isLt
  induction path with
  | here => simp [apply,address,prepareRoute,WitnessTransfer.run_identity,snapshot]
  | left a below sibling ih =>
    simp only [apply,Prepared.join,address,WitnessView.join,snapshot,prepareRoute,WitnessTransfer.run_compose,
      WitnessTransfer.run_fromBag,prepareRoute_summary,apply_summary]
    simpa only [snapshot] using ih _
  | right a sibling below ih =>
    simp only [apply,Prepared.join,address,WitnessView.join,snapshot,prepareRoute,WitnessTransfer.run_compose,
      WitnessTransfer.run_fromBag,prepareRoute_summary,apply_summary]
    simpa only [snapshot] using ih _

theorem WitnessPath.prepareRoute_same (path : WitnessPath n h k) {old new : Summary h} (same : old.Same new) :
    (path.prepareRoute old).summary.Same (path.prepareRoute new).summary := by
  rw [prepareRoute_summary,prepareRoute_summary]
  exact path.summaryPath.plug_congr old new same

theorem WitnessPath.prepareRoute_stable (path : WitnessPath n h k) {old new : Summary h} (same : old.Same new)
    (v : Fin k → Bool) (legal : (path.prepareRoute old).summary.Accepts v) :
    (path.prepareRoute old).descend.run v = (path.prepareRoute new).descend.run v := by
  induction path with
  | here => rfl
  | left a below sibling ih =>
    let oldChild := (below.prepareRoute old).summary
    let clauses := a.constraints oldChild sibling.view.summary
    have fits : (a.join oldChild sibling.view.summary).Accepts v := by
      simpa [prepareRoute,restrict_summarize,Assembly.join] using legal
    have choice := a.choose_congr (below.prepareRoute_same same) (Summary.Same.refl sibling.view.summary) v fits
    let incoming := (summarize clauses id).choose a.keep v ∘ a.leftSlot
    have good : oldChild.Accepts incoming := by
      have witness := choose_extends clauses a.keep v fits
      exact ((a.constraints_exact ..).mp witness.1).2.1
    simp only [prepareRoute,WitnessTransfer.run_compose,WitnessTransfer.run_fromBag,← choice]
    exact ih incoming good
  | right a sibling below ih =>
    let oldChild := (below.prepareRoute old).summary
    let clauses := a.constraints sibling.view.summary oldChild
    have fits : (a.join sibling.view.summary oldChild).Accepts v := by
      simpa [prepareRoute,restrict_summarize,Assembly.join] using legal
    have choice := a.choose_congr (Summary.Same.refl sibling.view.summary) (below.prepareRoute_same same) v fits
    let incoming := (summarize clauses id).choose a.keep v ∘ a.rightSlot
    have good : oldChild.Accepts incoming := by
      have witness := choose_extends clauses a.keep v fits
      exact ((a.constraints_exact ..).mp witness.1).2.2
    simp only [prepareRoute,WitnessTransfer.run_compose,WitnessTransfer.run_fromBag,← choice]
    exact ih incoming good

theorem WitnessPath.reuseRoute_read (path : WitnessPath n h k) {new : NamedNetwork n h}
    (replacement : Prepared new) {old : Summary h} (same : old.Same replacement.view.summary)
    (v : Fin k → Bool) (legal : (path.prepareRoute old).summary.Accepts v) (tail : Address n) :
    (path.prepareRoute old).query replacement.view v tail = (path.apply replacement).view.query v (path.address tail) := by
  rw [prepareRoute_read,WitnessRoute.query,WitnessRoute.query,path.prepareRoute_stable same v legal]

/-- At a known stopping point, reuse the outer transfer and query the edited inner view. -/
theorem WitnessPath.reuseRoute_atCut (outer : WitnessPath n h k) (inner : WitnessPath n j h)
    {new : NamedNetwork n j} (replacement : Prepared new) {oldCut : Summary h}
    (same : oldCut.Same (inner.apply replacement).view.summary) (v : Fin k → Bool)
    (legal : (outer.prepareRoute oldCut).summary.Accepts v) (tail : Address n) :
    (outer.prepareRoute oldCut).query (inner.apply replacement).view v (inner.address tail) =
      ((WitnessPath.compose inner outer).apply replacement).view.query v ((WitnessPath.compose inner outer).address tail) := by
  rw [outer.apply_compose,outer.address_compose,outer.reuseRoute_read _ same v legal]

end CVLab.HighLifeRowBlocks.Clause
