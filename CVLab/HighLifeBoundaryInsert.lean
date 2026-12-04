import CVLab.HighLifeWitnessWindow

namespace CVLab.HighLifeRowBlocks.Clause.BoundaryInsertion

open WitnessWindow (BoundaryChanges)

variable {k : Nat}

/-- Rows that acquire a path to the new edge's target. Other rows need no update. -/
def arrowRow (s : Summary k) (src dst i : Fin k) : Bool :=
  s.reaches i src && !s.reaches i dst

private def arrowPos (s : Summary k) (src dst i : Fin k) : Bool :=
  s.positive.get src && s.reaches dst i

private def arrowNeg (s : Summary k) (src dst i : Fin k) : Bool :=
  s.reaches i src && s.negative.get dst

/-- Add one implication to a closed summary. Unchanged matrix rows remain shared. -/
def arrow (s : Summary k) (src dst : Fin k) : Summary k :=
  ⟨s.conflict,
    if s.positive.get src then Vector.ofFn (fun i => s.positive.get i || s.reaches dst i) else s.positive,
    if s.negative.get dst then Vector.ofFn (fun i => s.negative.get i || s.reaches i src) else s.negative,
    Vector.ofFn fun i => if arrowRow s src dst i then
      Vector.ofFn (fun j => s.reaches i j || s.reaches dst j) else s.paths.get i⟩

theorem arrow_pos (s : Summary k) (src dst i : Fin k) : (arrow s src dst).positive.get i = true ↔
    s.positive.get i = true ∨ (s.positive.get src = true ∧ s.reaches dst i = true) := by
  cases h : s.positive.get src <;> simp_all [arrow,Vector.get,Bool.or_eq_true_iff]

theorem arrow_neg (s : Summary k) (src dst i : Fin k) : (arrow s src dst).negative.get i = true ↔
    s.negative.get i = true ∨ (s.reaches i src = true ∧ s.negative.get dst = true) := by
  cases h : s.negative.get dst <;> simp_all [arrow,Vector.get,Bool.or_eq_true_iff]

private theorem arrow_entry (s : Summary k) (src dst i j : Fin k) :
    (arrow s src dst).reaches i j =
      if arrowRow s src dst i then s.reaches i j || s.reaches dst j else s.reaches i j := by
  change ((arrow s src dst).paths.get i).get j = _
  by_cases changed : arrowRow s src dst i = true <;> simp [arrow,changed,Vector.get,Summary.reaches] <;> rfl

theorem arrow_reaches (s : Summary k) (closed : s.Closed) (src dst i j : Fin k) :
    (arrow s src dst).reaches i j = true ↔
      s.reaches i j = true ∨ (s.reaches i src = true ∧ s.reaches dst j = true) := by
  rw [arrow_entry]
  by_cases changed : arrowRow s src dst i = true
  · have pred := (Bool.and_eq_true_iff.mp changed).1
    simp [changed,pred,Bool.or_eq_true_iff]
  · simp only [if_neg changed]
    refine ⟨Or.inl,?_⟩
    rintro (prior | ⟨pred,succ⟩)
    · exact prior
    · have reachesTarget : s.reaches i dst = true := by
        cases h : s.reaches i dst
        · exact (changed (by simp [arrowRow,pred,h])).elim
        · rfl
      exact closed.trans reachesTarget succ

theorem arrow_entry_changed (s : Summary k) (closed : s.Closed) (src dst i j : Fin k) :
    s.reaches i j ≠ (arrow s src dst).reaches i j ↔
      s.reaches i j = false ∧ s.reaches i src = true ∧ s.reaches dst j = true := by
  have after := arrow_reaches s closed src dst i j
  cases prior : s.reaches i j <;> cases new : (arrow s src dst).reaches i j <;> simp_all

theorem arrow_closed (s : Summary k) (closed : s.Closed) (src dst : Fin k) : (arrow s src dst).Closed := by
  constructor
  · intro i
    exact (arrow_reaches s closed src dst i i).mpr (.inl (closed.refl i))
  · intro i j l first next
    apply (arrow_reaches s closed src dst i l).mpr
    rcases (arrow_reaches s closed src dst i j).mp first with ij | ⟨ip,tj⟩ <;>
      rcases (arrow_reaches s closed src dst j l).mp next with jl | ⟨jp,tl⟩
    · exact .inl (closed.trans ij jl)
    · exact .inr ⟨closed.trans ij jp,tl⟩
    · exact .inr ⟨ip,closed.trans tj jl⟩
    · exact .inr ⟨ip,tl⟩
  · intro i j fixed link
    apply (arrow_pos s src dst j).mpr
    rcases (arrow_pos s src dst i).mp fixed with prior | ⟨atFrom,ti⟩ <;>
      rcases (arrow_reaches s closed src dst i j).mp link with ij | ⟨ip,tj⟩
    · exact .inl (closed.propagateOn prior ij)
    · exact .inr ⟨closed.propagateOn prior ip,tj⟩
    · exact .inr ⟨atFrom,closed.trans ti ij⟩
    · exact .inr ⟨atFrom,tj⟩
  · intro i j fixed link
    apply (arrow_neg s src dst i).mpr
    rcases (arrow_neg s src dst j).mp fixed with prior | ⟨jp,atTo⟩ <;>
      rcases (arrow_reaches s closed src dst i j).mp link with ij | ⟨ip,tj⟩
    · exact .inl (closed.propagateOff prior ij)
    · exact .inr ⟨ip,closed.propagateOff prior tj⟩
    · exact .inr ⟨closed.trans ij jp,atTo⟩
    · exact .inr ⟨ip,atTo⟩

theorem arrow_accepts (s : Summary k) (closed : s.Closed) (src dst : Fin k) (value : Fin k → Bool) :
    (arrow s src dst).Accepts value ↔ s.Accepts value ∧ (value src = true → value dst = true) := by
  constructor
  · intro fit
    refine ⟨⟨fit.1,?_,?_,?_⟩,?_⟩
    · exact fun i pin => fit.2.1 i ((arrow_pos s src dst i).mpr (.inl pin))
    · exact fun i pin => fit.2.2.1 i ((arrow_neg s src dst i).mpr (.inl pin))
    · exact fun i j path => fit.follow ((arrow_reaches s closed src dst i j).mpr (.inl path))
    · exact fit.follow ((arrow_reaches s closed src dst src dst).mpr (.inr ⟨closed.refl src,closed.refl dst⟩))
  · rintro ⟨fit,edge⟩
    refine ⟨fit.1,?_,?_,?_⟩
    · intro i pin
      rcases (arrow_pos s src dst i).mp pin with prior | ⟨atFrom,target⟩
      · exact fit.2.1 i prior
      · exact fit.follow target (edge (fit.2.1 src atFrom))
    · intro i pin
      rcases (arrow_neg s src dst i).mp pin with prior | ⟨source,atTo⟩
      · exact fit.2.2.1 i prior
      · apply Bool.eq_false_iff.mpr
        intro on
        exact Bool.noConfusion ((fit.2.2.1 dst atTo).symm.trans (edge (fit.follow source on)))
    · intro i j path on
      rcases (arrow_reaches s closed src dst i j).mp path with prior | ⟨source,target⟩
      · exact fit.follow prior on
      · exact fit.follow target (edge (fit.follow source on))

/-- Pin propagation leaves the reachability matrix shared. -/
def pin (s : Summary k) (port : Fin k) (value : Bool) : Summary k :=
  if value then {s with positive := Vector.ofFn fun i => s.positive.get i || s.reaches port i}
  else {s with negative := Vector.ofFn fun i => s.negative.get i || s.reaches i port}

@[simp] theorem pin_reaches (s : Summary k) (port : Fin k) (value : Bool) (i j : Fin k) :
    (pin s port value).reaches i j = s.reaches i j := by cases value <;> rfl

private theorem pin_pos (s : Summary k) (port : Fin k) (value : Bool) (i : Fin k) :
    (pin s port value).positive.get i = true ↔
      s.positive.get i = true ∨ (value = true ∧ s.reaches port i = true) := by
  cases value <;> simp [pin,Vector.get,Bool.or_eq_true_iff]

private theorem pin_neg (s : Summary k) (port : Fin k) (value : Bool) (i : Fin k) :
    (pin s port value).negative.get i = true ↔
      s.negative.get i = true ∨ (value = false ∧ s.reaches i port = true) := by
  cases value <;> simp [pin,Vector.get,Bool.or_eq_true_iff]

theorem pin_closed (s : Summary k) (closed : s.Closed) (port : Fin k) (value : Bool) : (pin s port value).Closed := by
  refine ⟨fun i => by rw [pin_reaches]; exact closed.refl i,?_,?_,?_⟩
  · intro i j l
    simp only [pin_reaches]
    exact closed.trans
  · intro i j fixed link
    rw [pin_reaches] at link
    apply (pin_pos s port value j).mpr
    exact ((pin_pos s port value i).mp fixed).elim (fun prior => .inl (closed.propagateOn prior link))
      (fun ⟨yes,path⟩ => .inr ⟨yes,closed.trans path link⟩)
  · intro i j fixed link
    rw [pin_reaches] at link
    apply (pin_neg s port value i).mpr
    exact ((pin_neg s port value j).mp fixed).elim (fun prior => .inl (closed.propagateOff prior link))
      (fun ⟨no,path⟩ => .inr ⟨no,closed.trans link path⟩)

theorem pin_accepts (s : Summary k) (closed : s.Closed) (port : Fin k) (bit : Bool) (value : Fin k → Bool) :
    (pin s port bit).Accepts value ↔ s.Accepts value ∧ value port = bit := by
  have sameConflict : (pin s port bit).conflict = s.conflict := by cases bit <;> rfl
  constructor
  · intro fit
    refine ⟨⟨sameConflict ▸ fit.1,?_,?_,?_⟩,?_⟩
    · exact fun i on => fit.2.1 i ((pin_pos s port bit i).mpr (.inl on))
    · exact fun i off => fit.2.2.1 i ((pin_neg s port bit i).mpr (.inl off))
    · intro i j path
      exact fit.follow (by rwa [pin_reaches])
    · cases bit
      · exact fit.2.2.1 port ((pin_neg s port false port).mpr (.inr ⟨rfl,closed.refl port⟩))
      · exact fit.2.1 port ((pin_pos s port true port).mpr (.inr ⟨rfl,closed.refl port⟩))
  · rintro ⟨fit,recorded⟩
    refine ⟨sameConflict.trans fit.1,?_,?_,?_⟩
    · intro i on
      rcases (pin_pos s port bit i).mp on with prior | ⟨yes,path⟩
      · exact fit.2.1 i prior
      · exact fit.follow path (recorded.trans yes)
    · intro i off
      rcases (pin_neg s port bit i).mp off with prior | ⟨no,path⟩
      · exact fit.2.2.1 i prior
      · apply Bool.eq_false_iff.mpr
        intro on
        exact Bool.noConfusion ((recorded.trans no).symm.trans (fit.follow path on))
    · intro i j path
      change (pin s port bit).reaches i j = true at path
      rw [pin_reaches] at path
      exact fit.follow path

private theorem addedBit_unchanged {before after fresh : Bool}
    (truth : after = true ↔ before = true ∨ fresh = true) :
    (fresh && !before) = false ↔ before = after := by
  cases before <;> cases after <;> cases fresh <;> simp_all

private theorem eq_of_false_iff {a b : Bool} (same : a = false ↔ b = false) : a = b := by
  cases a <;> cases b <;> simp_all

theorem arrowRow_unchanged (s : Summary k) (closed : s.Closed) (src dst i : Fin k) :
    arrowRow s src dst i = false ↔ ∀ j, s.reaches i j = (arrow s src dst).reaches i j := by
  constructor
  · intro stable j
    rw [arrow_entry,stable]
    rfl
  · intro stable
    apply Bool.eq_false_iff.mpr
    intro changed
    have old : s.reaches i dst = false := by
      simpa [arrowRow] using (Bool.and_eq_true_iff.mp changed).2
    have new : (arrow s src dst).reaches i dst = true :=
      (arrow_reaches s closed src dst i dst).mpr (.inr ⟨(Bool.and_eq_true_iff.mp changed).1,closed.refl dst⟩)
    exact Bool.noConfusion (old.symm.trans ((stable dst).trans new))

private def arrowChanged (s : Summary k) (src dst i : Fin k) : Bool :=
  (arrowPos s src dst i && !s.positive.get i) || (arrowNeg s src dst i && !s.negative.get i) || arrowRow s src dst i

private theorem arrowChanged_unmarked (s : Summary k) (closed : s.Closed) (src dst i : Fin k) :
    arrowChanged s src dst i = false ↔
      (s.positive.get i = (arrow s src dst).positive.get i ∧ s.negative.get i = (arrow s src dst).negative.get i) ∧
        ∀ j, s.reaches i j = (arrow s src dst).reaches i j := by
  have pos := addedBit_unchanged (fresh := arrowPos s src dst i)
    (show (arrow s src dst).positive.get i = true ↔ s.positive.get i = true ∨ arrowPos s src dst i = true by
      simpa only [arrowPos,Bool.and_eq_true_iff] using arrow_pos s src dst i)
  have neg := addedBit_unchanged (fresh := arrowNeg s src dst i)
    (show (arrow s src dst).negative.get i = true ↔ s.negative.get i = true ∨ arrowNeg s src dst i = true by
      simpa only [arrowNeg,Bool.and_eq_true_iff] using arrow_neg s src dst i)
  rw [arrowChanged,Bool.or_eq_false_iff,Bool.or_eq_false_iff,pos,neg,arrowRow_unchanged s closed]

def arrowChanges (s : Summary k) (closed : s.Closed) (src dst : Fin k) : BoundaryChanges s (arrow s src dst) :=
  BoundaryChanges.ofVerified (Vector.ofFn (arrowChanged s src dst)) fun i stable =>
    (arrowChanged_unmarked s closed src dst i).mp (by simpa [Vector.get] using stable)

theorem arrowChanges_exact (s : Summary k) (closed : s.Closed) (src dst i : Fin k) :
    (arrowChanges s closed src dst).changed.get i = (BoundaryChanges.detect s (arrow s src dst)).changed.get i := by
  apply eq_of_false_iff
  rw [BoundaryChanges.detect_unmarked]
  simpa [arrowChanges,BoundaryChanges.ofVerified,Vector.get] using arrowChanged_unmarked s closed src dst i

private def pinChanged (s : Summary k) (port : Fin k) (bit : Bool) (i : Fin k) : Bool :=
  if bit then s.reaches port i && !s.positive.get i else s.reaches i port && !s.negative.get i

private theorem pinChanged_unmarked (s : Summary k) (port : Fin k) (bit : Bool) (i : Fin k) :
    pinChanged s port bit i = false ↔
      (s.positive.get i = (pin s port bit).positive.get i ∧ s.negative.get i = (pin s port bit).negative.get i) ∧
        ∀ j, s.reaches i j = (pin s port bit).reaches i j := by
  cases bit
  · have neg := addedBit_unchanged (fresh := s.reaches i port)
      (by simpa using pin_neg s port false i)
    simpa [pinChanged,pin,Summary.reaches] using neg
  · have pos := addedBit_unchanged (fresh := s.reaches port i)
      (by simpa using pin_pos s port true i)
    simpa [pinChanged,pin,Summary.reaches] using pos

def pinChanges (s : Summary k) (port : Fin k) (bit : Bool) : BoundaryChanges s (pin s port bit) :=
  BoundaryChanges.ofVerified (Vector.ofFn (pinChanged s port bit)) fun i stable =>
    (pinChanged_unmarked s port bit i).mp (by simpa [Vector.get] using stable)

theorem pinChanges_exact (s : Summary k) (port : Fin k) (bit : Bool) (i : Fin k) :
    (pinChanges s port bit).changed.get i = (BoundaryChanges.detect s (pin s port bit)).changed.get i := by
  apply eq_of_false_iff
  rw [BoundaryChanges.detect_unmarked]
  simpa [pinChanges,BoundaryChanges.ofVerified,Vector.get] using pinChanged_unmarked s port bit i

/-- A closed update with an exact mask and with the additional condition kept at its original ports. -/
structure Edit (s : Summary k) (clause : Clause (Fin k)) where
  next : Summary k
  closed : next.Closed
  changes : BoundaryChanges s next
  exactMask : ∀ i, changes.changed.get i = (BoundaryChanges.detect s next).changed.get i
  accepts : ∀ v, next.Accepts v ↔ s.Accepts v ∧ clause.eval v = true

def insert (s : Summary k) (closed : s.Closed) : (clause : Clause (Fin k)) → Edit s clause
  | .arrow src dst =>
    ⟨arrow s src dst,arrow_closed s closed src dst,arrowChanges s closed src dst,arrowChanges_exact s closed src dst,
      fun v => (arrow_accepts s closed src dst v).trans (and_congr_right' (by
        cases hs : v src <;> cases ht : v dst <;> simp [Clause.eval,hs,ht]))⟩
  | .pin port bit =>
    ⟨pin s port bit,pin_closed s closed port bit,pinChanges s port bit,pinChanges_exact s port bit,
      fun v => by simpa [Clause.eval] using pin_accepts s closed port bit v⟩
  | .reject =>
    ⟨{s with conflict := true},⟨closed.refl,closed.trans,closed.propagateOn,closed.propagateOff⟩,
      BoundaryChanges.ofVerified (Vector.replicate k false) (fun _ _ => ⟨⟨rfl,rfl⟩,fun _ => rfl⟩),
      fun i => by
        apply eq_of_false_iff
        rw [BoundaryChanges.detect_unmarked]
        simp [BoundaryChanges.ofVerified,Vector.get,Summary.reaches],
      fun v => by simp [Summary.Accepts,Clause.eval]⟩

/-- The number of dense matrix rows the update rebuilds. Pinning has no matrix writes. -/
def rowsWritten (s : Summary k) : Clause (Fin k) → Nat
  | .arrow src dst => ((List.finRange k).filter (arrowRow s src dst)).length
  | _ => 0

theorem rowsWritten_le (s : Summary k) (clause : Clause (Fin k)) : rowsWritten s clause ≤ k := by
  cases clause with
  | arrow src dst => simpa [rowsWritten] using List.length_filter_le (arrowRow s src dst) (List.finRange k)
  | pin | reject => exact Nat.zero_le _

/-- The pins and individual reachability bits of a closed insertion grow monotonically. -/
structure Monotone (s t : Summary k) : Prop where
  positive : ∀ i, s.positive.get i = true → t.positive.get i = true
  negative : ∀ i, s.negative.get i = true → t.negative.get i = true
  path : ∀ i j, s.reaches i j = true → t.reaches i j = true

theorem Monotone.compose {s t u : Summary k} (first : Monotone s t) (second : Monotone t u) : Monotone s u :=
  ⟨fun i on => second.positive i (first.positive i on),fun i on => second.negative i (first.negative i on),
    fun i j on => second.path i j (first.path i j on)⟩

theorem insert_monotone (s : Summary k) (closed : s.Closed) (clause : Clause (Fin k)) :
    Monotone s (insert s closed clause).next := by
  cases clause with
  | arrow src dst =>
    exact ⟨fun i on => (arrow_pos s src dst i).mpr (.inl on),fun i on => (arrow_neg s src dst i).mpr (.inl on),
      fun i j on => (arrow_reaches s closed src dst i j).mpr (.inl on)⟩
  | pin port bit =>
    exact ⟨fun i on => (pin_pos s port bit i).mpr (.inl on),fun i on => (pin_neg s port bit i).mpr (.inl on),
      fun i j on => (pin_reaches s port bit i j).trans on⟩
  | reject => exact ⟨fun _ => id,fun _ => id,fun _ _ => id⟩

private theorem noCancellation {a b c : Bool} (first : a = true → b = true) (second : b = true → c = true) :
    a = c ↔ a = b ∧ b = c := by cases a <;> cases b <;> cases c <;> simp_all

private theorem compose_exact {s t u : Summary k} (st : BoundaryChanges s t) (tu : BoundaryChanges t u)
    (exactST : ∀ i, st.changed.get i = (BoundaryChanges.detect s t).changed.get i)
    (exactTU : ∀ i, tu.changed.get i = (BoundaryChanges.detect t u).changed.get i)
    (first : Monotone s t) (second : Monotone t u) (i : Fin k) :
    (st.compose tu).changed.get i = (BoundaryChanges.detect s u).changed.get i := by
  apply eq_of_false_iff
  have bits : (st.compose tu).changed.get i = (st.changed.get i || tu.changed.get i) := by
    simp [BoundaryChanges.compose,BoundaryChanges.ofVerified,Vector.get]
  rw [bits,Bool.or_eq_false_iff,exactST,exactTU,BoundaryChanges.detect_unmarked,BoundaryChanges.detect_unmarked,
    BoundaryChanges.detect_unmarked]
  constructor
  · rintro ⟨⟨⟨posL,negL⟩,pathsL⟩,⟨⟨posR,negR⟩,pathsR⟩⟩
    exact ⟨⟨posL.trans posR,negL.trans negR⟩,fun j => (pathsL j).trans (pathsR j)⟩
  · rintro ⟨⟨p,n⟩,rows⟩
    have px := (noCancellation (first.positive i) (second.positive i)).mp p
    have nx := (noCancellation (first.negative i) (second.negative i)).mp n
    have ex j := (noCancellation (first.path i j) (second.path i j)).mp (rows j)
    exact ⟨⟨⟨px.1,nx.1⟩,fun j => (ex j).1⟩,⟨⟨px.2,nx.2⟩,fun j => (ex j).2⟩⟩

/-- Insertion batches carry the exact union of their affected ports. -/
structure Batch (s : Summary k) (edits : List (Clause (Fin k))) where
  next : Summary k
  closed : next.Closed
  changes : BoundaryChanges s next
  exactMask : ∀ i, changes.changed.get i = (BoundaryChanges.detect s next).changed.get i
  monotone : Monotone s next
  accepts : ∀ v, next.Accepts v ↔ s.Accepts v ∧ edits.all (Clause.eval v) = true
  rowWrites : Nat
  bounded : rowWrites ≤ edits.length*k

def insertBatch (s : Summary k) (closed : s.Closed) : (edits : List (Clause (Fin k))) → Batch s edits
  | [] =>
    let changes := BoundaryChanges.ofVerified (s := s) (t := s) (Vector.replicate k false) (fun _ _ => ⟨⟨rfl,rfl⟩,fun _ => rfl⟩)
    ⟨s,closed,changes,fun i => by
      apply eq_of_false_iff
      rw [BoundaryChanges.detect_unmarked]
      simp [changes,BoundaryChanges.ofVerified,Vector.get],
      ⟨fun _ => id,fun _ => id,fun _ _ => id⟩,fun v => by simp,0,Nat.zero_le _⟩
  | clause::rest =>
    let front := insert s closed clause
    let tail := insertBatch front.next front.closed rest
    have increase := insert_monotone s closed clause
    ⟨tail.next,tail.closed,front.changes.compose tail.changes,
      compose_exact front.changes tail.changes front.exactMask tail.exactMask increase tail.monotone,
      increase.compose tail.monotone,
      fun v => by rw [tail.accepts,front.accepts]; simp [and_assoc],
      rowsWritten s clause+tail.rowWrites,by
        have left := rowsWritten_le s clause
        have right := tail.bounded
        simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
        omega⟩

theorem Batch.models {n : Nat} (clauses : List (Clause (Fin n))) (expose : Fin k → Fin n)
    (edits : List (Clause (Fin k))) (v : Fin k → Bool) :
    ((insertBatch (summarize clauses expose) (summarize_closed _ _) edits).next).Accepts v ↔
      ∃ full : Fin n → Bool, (clauses++edits.map (Clause.rename expose)).all (Clause.eval full) = true ∧
        ∀ i, full (expose i) = v i := by
  rw [(insertBatch _ _ edits).accepts,summarize_models]
  have renamed (full : Fin n → Bool) (edge : ∀ i, full (expose i) = v i) :
      (edits.map (Clause.rename expose)).all (Clause.eval full) = edits.all (Clause.eval v) := by
    rw [List.all_map]
    change edits.all (fun c => (c.rename expose).eval full) = _
    simp only [Clause.eval_rename,show full ∘ expose = v from funext edge]
  constructor
  · rintro ⟨⟨full,good,edge⟩,updated⟩
    exact ⟨full,by rw [List.all_append,renamed full edge,good,updated]; rfl,edge⟩
  · rintro ⟨full,checked,edge⟩
    rw [List.all_append,renamed full edge,Bool.and_eq_true_iff] at checked
    exact ⟨⟨full,checked.1,edge⟩,checked.2⟩

private theorem restrict_reaches (s : Summary k) (expose : Fin h → Fin k) (i j : Fin h) :
    (s.restrict expose).reaches i j = s.reaches (expose i) (expose j) := by
  change ((Vector.ofFn fun a => Vector.ofFn fun b => s.reaches (expose a) (expose b)).get i).get j = _
  simp [Vector.get]

/-- Transport a change mask to an exposed interface, retaining aliases and distinct ordinal positions. -/
def projectChanges {s t : Summary k} (changes : BoundaryChanges s t) (expose : Fin h → Fin k) :
    BoundaryChanges (s.restrict expose) (t.restrict expose) :=
  BoundaryChanges.ofVerified (Vector.ofFn fun i => changes.changed.get (expose i)) fun i clean => by
    have prior : changes.changed.get (expose i) = false := by simpa [Vector.get] using clean
    obtain ⟨⟨pos,neg⟩,edges⟩ := changes.unmarked (expose i) prior
    exact ⟨⟨by simpa [Summary.restrict,Vector.get,Function.comp_def] using pos,
      by simpa [Summary.restrict,Vector.get,Function.comp_def] using neg⟩,
      fun j => by simpa only [restrict_reaches] using edges (expose j)⟩

end CVLab.HighLifeRowBlocks.Clause.BoundaryInsertion
