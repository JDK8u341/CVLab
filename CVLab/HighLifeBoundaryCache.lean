import CVLab.HighLifeSummaryEquivalence
import CVLab.HighLifeNamedPatch

namespace CVLab.HighLifeRowBlocks.Clause

abbrev Summary.Same (s t : Summary k) : Prop := ∀ v, s.Accepts v ↔ t.Accepts v

theorem Summary.Same.refl (s : Summary k) : s.Same s := fun _ => Iff.rfl

theorem Summary.Same.trans {s t u : Summary k} (eq : s.Same t) (next : t.Same u) : s.Same u := fun v => (eq v).trans (next v)

inductive SummaryFrame : Nat → Nat → Type where
  | left (a : Assembly l r k) (sibling : Summary r) : SummaryFrame l k
  | right (a : Assembly l r k) (sibling : Summary l) : SummaryFrame r k

def SummaryFrame.run (frame : SummaryFrame h k) (child : Summary h) : Summary k :=
  match frame with
  | .left a sibling => a.join child sibling
  | .right a sibling => a.join sibling child

theorem SummaryFrame.closed (frame : SummaryFrame h k) (child : Summary h) : (frame.run child).Closed := by
  cases frame <;> exact summarize_closed _ _

theorem SummaryFrame.congr (frame : SummaryFrame h k) {s t : Summary h} (same : s.Same t) :
    (frame.run s).Same (frame.run t) := by
  intro v
  cases frame with
  | left a sib => simp only [run,a.join_exact,same]
  | right a sib => simp only [run,a.join_exact,same]

/-- Frames in execution order, from the selected hole toward the root. -/
inductive SummarySpine : Nat → Nat → Type where
  | root : SummarySpine k k
  | step (frame : SummaryFrame h p) (above : SummarySpine p k) : SummarySpine h k

def SummarySpine.run : SummarySpine h k → Summary h → Summary k
  | .root, start => start
  | .step frame above, start => above.run (frame.run start)

def SummaryPath.prependTo (above : SummarySpine k r) : SummaryPath h k → SummarySpine h r
  | .here => above
  | .left a below sibling => prependTo (.step (.left a sibling) above) below
  | .right a sibling below => prependTo (.step (.right a sibling) above) below

theorem SummaryPath.prependTo_run (path : SummaryPath h k) (above : SummarySpine k r) (s : Summary h) :
    (path.prependTo above).run s = above.run (path.plug s) := by
  induction path with
  | here => rfl
  | left a below sibling ih => exact ih (.step (.left a sibling) above)
  | right a sibling below ih => exact ih (.step (.right a sibling) above)

/-- Before each frame, preserve the old summary and a reference to its original suffix. -/
inductive BoundaryTrail : Nat → Nat → Type where
  | root (old : Summary k) : BoundaryTrail k k
  | step (old : Summary h) (frame : SummaryFrame h p) (above : BoundaryTrail p k) : BoundaryTrail h k

def BoundaryTrail.start : BoundaryTrail h k → Summary h
  | .root old | .step old _ _ => old

def BoundaryTrail.spine : BoundaryTrail h k → SummarySpine h k
  | .root _ => .root
  | .step _ frame above => .step frame above.spine

def SummarySpine.depth : SummarySpine h k → Nat
  | .root => 0
  | .step _ above => above.depth+1

abbrev BoundaryTrail.depth (trail : BoundaryTrail h k) : Nat := trail.spine.depth

theorem SummaryPath.prependTo_depth (path : SummaryPath h k) (above : SummarySpine k r) :
    (path.prependTo above).depth = above.depth+path.reads := by
  induction path with
  | here => rfl
  | left a below sibling ih =>
    rw [prependTo,ih,SummarySpine.depth,SummaryPath.reads]
    omega
  | right a sibling below ih =>
    rw [prependTo,ih,SummarySpine.depth,SummaryPath.reads]
    omega

def BoundaryTrail.Valid (root : Summary k) : BoundaryTrail h k → Prop
  | .root old => old.Closed ∧ root.Same old
  | .step old frame above => old.Closed ∧ above.Valid root ∧ above.start.Same (frame.run old)

theorem SummarySpine.congr (spine : SummarySpine h k) {before after : Summary h} (same : before.Same after) :
    (spine.run before).Same (spine.run after) := by
  induction spine with
  | root => exact same
  | step frame above ih => exact ih (frame.congr same)

theorem BoundaryTrail.root_exact (trail : BoundaryTrail h k) {stored : Summary k} (valid : trail.Valid stored) :
    stored.Same (trail.spine.run trail.start) := by
  induction trail with
  | root old => exact valid.2
  | step old frame above ih => exact (ih valid.2.1).trans (above.spine.congr valid.2.2)

structure BoundaryCache (h k : Nat) where
  trail : BoundaryTrail h k
  root : Summary k
  valid : trail.Valid root

private def SummarySpine.prepareWithStart : SummarySpine h k → (old : Summary h) → old.Closed →
    {cache : BoundaryCache h k // cache.trail.start = old}
  | .root, old, closed => ⟨⟨.root old,old,⟨closed,Summary.Same.refl old⟩⟩,rfl⟩
  | .step frame above, old, closed =>
    let next := above.prepareWithStart (frame.run old) (frame.closed old)
    ⟨⟨.step old frame next.val.trail,next.val.root,⟨closed,next.val.valid,by rw [next.property]; exact Summary.Same.refl _⟩⟩,rfl⟩

def SummarySpine.prepare (spine : SummarySpine h k) (old : Summary h) (closed : old.Closed) : BoundaryCache h k :=
  (spine.prepareWithStart old closed).val

theorem SummarySpine.prepare_start (spine : SummarySpine h k) (s : Summary h) (closed : s.Closed) :
    (spine.prepare s closed).trail.start = s := (spine.prepareWithStart s closed).property

theorem SummarySpine.prepare_spine (spine : SummarySpine h k) (s : Summary h) (closed : s.Closed) :
    (spine.prepare s closed).trail.spine = spine := by
  induction spine with
  | root => rfl
  | step frame above ih => simp only [prepare,prepareWithStart,BoundaryTrail.spine] at ih ⊢; exact congrArg _ (ih _ _)

def SummaryPath.prepare (path : SummaryPath h k) (old : Summary h) (closed : old.Closed) : BoundaryCache h k :=
  (path.prependTo .root).prepare old closed

theorem SummaryPath.prepare_depth (path : SummaryPath h k) (old : Summary h) (closed : old.Closed) :
    (path.prepare old closed).trail.depth = path.reads := by
  simp only [prepare,BoundaryTrail.depth,SummarySpine.prepare_spine,prependTo_depth,SummarySpine.depth,Nat.zero_add]

/-- Updating a trail returns the entire usable cache and the actual number of joins. -/
structure BoundaryUpdate (h k : Nat) where
  trail : BoundaryTrail h k
  root : Summary k
  joins : Nat

def BoundaryTrail.update (root : Summary k) : BoundaryTrail h k → Summary h → BoundaryUpdate h k
  | trail@(.root previous), next =>
    if previous.equivalent next then ⟨trail,root,0⟩ else ⟨.root next,next,0⟩
  | trail@(.step previous frame above), next =>
    if previous.equivalent next then ⟨trail,root,0⟩ else
      let updated := above.update root (frame.run next)
      ⟨.step next frame updated.trail,updated.root,updated.joins+1⟩

theorem BoundaryTrail.update_exact (trail : BoundaryTrail h k) (next : Summary h) (closed : next.Closed)
    {stored : Summary k} (valid : trail.Valid stored) :
    let updated := trail.update stored next
    updated.trail.Valid updated.root ∧ updated.trail.start.Same next ∧ updated.trail.spine = trail.spine ∧
      updated.root.Same (trail.spine.run next) ∧ updated.joins ≤ trail.depth := by
  induction trail with
  | root previous =>
    change _ ∧ _ ∧ _ ∧ _ ∧ _
    rw [update]
    split
    · rename_i agrees
      have same := (Summary.equivalent_exact valid.1 closed).mp agrees
      exact ⟨valid,same,rfl,valid.2.trans same,Nat.le_refl _⟩
    · exact ⟨⟨closed,Summary.Same.refl next⟩,Summary.Same.refl next,rfl,Summary.Same.refl next,Nat.le_refl _⟩
  | step previous frame above ih =>
    change _ ∧ _ ∧ _ ∧ _ ∧ _
    rw [update]
    split
    · rename_i agrees
      have same := (Summary.equivalent_exact valid.1 closed).mp agrees
      exact ⟨valid,same,rfl,(above.root_exact valid.2.1).trans
        (above.spine.congr (valid.2.2.trans (frame.congr same))),Nat.zero_le _⟩
    · obtain ⟨kept,same,shape,rootExact,count⟩ := ih (frame.run next) (frame.closed next) valid.2.1
      exact ⟨⟨closed,kept,same⟩,Summary.Same.refl next,congrArg (SummarySpine.step frame) shape,rootExact,Nat.succ_le_succ count⟩

/-- Follows the changed interfaces only until the first semantic match or the root. -/
inductive BoundaryTrail.Visits : BoundaryTrail h k → Summary h → Nat → Prop where
  | root : Visits (.root old) next 0
  | same (agrees : old.Same next) : Visits (.step old frame above) next 0
  | changed (differs : ¬ old.Same next) (rest : Visits above (frame.run next) count) :
      Visits (.step old frame above) next (count+1)

theorem BoundaryTrail.visits_unique {trail : BoundaryTrail h k} {next : Summary h}
    (first : trail.Visits next a) (second : trail.Visits next b) : a = b := by
  induction first generalizing b with
  | root => cases second; rfl
  | same agrees =>
    cases second with
    | same => rfl
    | changed neg _ => exact False.elim (neg agrees)
  | changed neg _ ih =>
    cases second with
    | same agrees => exact False.elim (neg agrees)
    | changed _ rest => exact congrArg Nat.succ (ih rest)

theorem BoundaryTrail.update_visits (trail : BoundaryTrail h k) (next : Summary h) (closed : next.Closed)
    {stored : Summary k} (valid : trail.Valid stored) : trail.Visits next (trail.update stored next).joins := by
  induction trail with
  | root old =>
    rw [update]
    split <;> exact .root
  | step old frame above ih =>
    rw [update]
    split
    · exact .same ((Summary.equivalent_exact valid.1 closed).mp ‹_›)
    · exact .changed (fun same => ‹¬ _› ((Summary.equivalent_exact valid.1 closed).mpr same))
        (ih (frame.run next) (frame.closed next) valid.2.1)

def BoundaryCache.replace (cache : BoundaryCache h k) (next : Summary h) (closed : next.Closed) : BoundaryCache h k × Nat :=
  let updated := cache.trail.update cache.root next
  (⟨updated.trail,updated.root,(cache.trail.update_exact next closed cache.valid).1⟩,updated.joins)

theorem BoundaryCache.replace_exact (cache : BoundaryCache h k) (next : Summary h) (closed : next.Closed) :
    let updated := cache.replace next closed
    updated.1.trail.start.Same next ∧ updated.1.trail.spine = cache.trail.spine ∧
      updated.1.root.Same (cache.trail.spine.run next) ∧ updated.2 ≤ cache.trail.depth :=
  (cache.trail.update_exact next closed cache.valid).2

theorem BoundaryCache.replace_visits (cache : BoundaryCache h k) (next : Summary h) (closed : next.Closed) :
    cache.trail.Visits next (cache.replace next closed).2 := cache.trail.update_visits next closed cache.valid

theorem SummaryPath.replace_exact (path : SummaryPath h k) (old next : Summary h)
    (oldClosed : old.Closed) (newClosed : next.Closed) :
    (path.prepare old oldClosed |>.replace next newClosed).1.root.Same (path.plug next) := by
  have fact := ((path.prepare old oldClosed).replace_exact next newClosed).2.2.1
  simpa [prepare,SummarySpine.prepare_spine,prependTo_run,SummarySpine.run] using fact

theorem Prepared.summary_closed {program : NamedNetwork n h} (ready : Prepared program) : ready.view.summary.Closed := by
  rw [ready.exactView,NamedNetwork.witness_summary]
  exact program.compile_closed

theorem WitnessPath.cache_check (path : WitnessPath n h k) {before after : NamedNetwork n h}
    (previous : Prepared before) (replacement : Prepared after) (values : Fin k → Bool) :
    let cache := path.summaryPath.prepare previous.view.summary previous.summary_closed
    (cache.replace replacement.view.summary replacement.summary_closed).1.root.check values =
      (path.apply replacement).view.summary.check values := by
  dsimp only
  apply Bool.eq_iff_iff.mpr
  rw [Summary.check_exact,Summary.check_exact,path.summaryPath.replace_exact,← path.apply_summary]

theorem NamedPatch.cache_exact {path : WitnessPath n h k} {hole : Fin h → Fin n}
    {before after : NamedNetwork n h} (patch : NamedPatch n hole old edited path expose original changed)
    (previous : Prepared before) (replacement : Prepared after) (rep : after.Represents n hole edited)
    (values : Fin k → Bool) :
    let cache := path.summaryPath.prepare previous.view.summary previous.summary_closed
    (cache.replace replacement.view.summary replacement.summary_closed).1.root.check values = true ↔
      ∃ full : Fin n → Bool, changed.all (eval full) = true ∧ ∀ i, full (expose i) = values i := by
  dsimp only
  rw [path.cache_check]
  exact patch.apply_exact replacement rep values

end CVLab.HighLifeRowBlocks.Clause
