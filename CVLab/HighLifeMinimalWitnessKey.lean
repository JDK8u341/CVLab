import CVLab.HighLifeWitnessKeys

namespace CVLab.HighLifeRowBlocks.Clause

variable {k h : Nat}

/-- A maximal class can be selected among the listed successors of a port. -/
private theorem Summary.reaches_maximal (s : Summary k) (closed : s.Closed) (ports : List (Fin k)) (src : Fin k) :
    ∃ chosen, (chosen = src ∨ chosen ∈ ports) ∧ s.reaches src chosen = true ∧
      ∀ j ∈ ports, s.reaches chosen j = true → s.reaches j chosen = true := by
  induction ports with
  | nil => exact ⟨src, .inl rfl, closed.refl src, by simp⟩
  | cons port tail ih =>
    obtain ⟨chosen, place, path, maximal⟩ := ih
    by_cases advance : s.reaches chosen port = true ∧ s.reaches port chosen ≠ true
    · refine ⟨port, .inr (List.mem_cons_self ..), closed.trans path advance.1, ?_⟩
      intro j seen link
      rcases List.mem_cons.mp seen with rfl | later
      · exact closed.refl _
      · have returns := maximal j later (closed.trans advance.1 link)
        exact (advance.2 (closed.trans link returns)).elim
    · refine ⟨chosen, place.imp_right (fun mem => List.mem_cons_of_mem _ mem), path, ?_⟩
      intro j seen link
      rcases List.mem_cons.mp seen with rfl | later
      · exact Decidable.byContradiction fun no => advance ⟨link,no⟩
      · exact maximal j later link

def Summary.rowFixed (s : Summary k) (base : Bool) (ports : List (Fin k)) : Bool :=
  base || ports.any s.positive.get

private def WitnessTransfer.fixedOn (table : WitnessTransfer k h) (out : Fin h) (s : Summary k) : Bool :=
  s.rowFixed (table.forced.get out) (table.sources out)

private theorem WitnessTransfer.fixedOn_read (table : WitnessTransfer k h) (out : Fin h) (s : Summary k)
    (fixed : table.fixedOn out s = true) {v : Fin k → Bool} (legal : s.Accepts v) : table.run v out = true := by
  simp only [fixedOn, Summary.rowFixed, Bool.or_eq_true_iff, List.any_eq_true] at fixed
  rcases fixed with pin | ⟨i, source, pin⟩
  · exact (table.run_true v out).mpr (.inl pin)
  · exact (table.run_true v out).mpr (.inr ⟨i, legal.2.1 i pin, (table.mem_sources out i).mp source⟩)

private theorem WitnessTransfer.zero_model (table : WitnessTransfer k h) (out : Fin h) (s : Summary k)
    (closed : s.Closed) (fixed : table.fixedOn out s = false) {v : Fin k → Bool} (legal : s.Accepts v) :
    s.Accepts (s.available (table.sources out)) ∧ table.run (s.available (table.sources out)) out = false := by
  have noForced : table.forced.get out = false := by simpa only [fixedOn, Bool.or_eq_false_iff] using (Bool.or_eq_false_iff.mp fixed).1
  have clear (i : Fin k) (member : i ∈ table.sources out) : s.positive.get i = false := by
    apply Bool.eq_false_iff.mpr
    intro on
    have blocked : table.fixedOn out s = true := Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨i,member,on⟩))
    exact Bool.noConfusion (fixed.symm.trans blocked)
  obtain ⟨fits, off⟩ := closed.available_accepts legal (table.sources out) clear
  refine ⟨fits, Bool.eq_false_iff.mpr ?_⟩
  intro fired
  rcases (table.run_true _ out).mp fired with pin | ⟨i, on, route⟩
  · exact Bool.noConfusion (noForced.symm.trans pin)
  · exact Bool.noConfusion ((off i ((table.mem_sources out i).mpr route)).symm.trans on)

/-- Only a viable source without a strict successor in its row contributes an essential class. -/
@[nospecialize] def Summary.essentialSources (s : Summary k) (base : Bool) (ports : List (Fin k)) : List (Fin k) :=
  if !s.consistent || s.rowFixed base ports then [] else
    ports.filter (fun i => !s.negative.get i && ports.all (fun j => !s.reaches i j || s.reaches j i))

theorem Summary.mem_essentialSources (s : Summary k) (base : Bool) (ports : List (Fin k)) (i : Fin k) :
    i ∈ s.essentialSources base ports ↔ s.consistent = true ∧ s.rowFixed base ports = false ∧
      i ∈ ports ∧ s.negative.get i = false ∧
      ∀ j ∈ ports, s.reaches i j = true → s.reaches j i = true := by
  have implies (a b : Bool) : (!a || b) = true ↔ (a = true → b = true) := by cases a <;> cases b <;> decide
  unfold essentialSources
  by_cases consistent : s.consistent = true <;> by_cases fixed : s.rowFixed base ports = true <;>
    simp [consistent, fixed, Bool.eq_false_iff.mpr, Bool.and_eq_true_iff, List.all_eq_true, implies]

@[nospecialize] def WitnessTransfer.essential (table : WitnessTransfer k h) (out : Fin h) (s : Summary k) : List (Fin k) :=
  s.essentialSources (table.forced.get out) (table.sources out)

theorem WitnessTransfer.mem_essential (table : WitnessTransfer k h) (out : Fin h) (s : Summary k) (i : Fin k) :
    i ∈ table.essential out s ↔ s.consistent = true ∧ table.fixedOn out s = false ∧
      i ∈ table.sources out ∧ s.negative.get i = false ∧
      ∀ j ∈ table.sources out, s.reaches i j = true → s.reaches j i = true :=
  s.mem_essentialSources _ _ i

private theorem WitnessTransfer.source_essential (table : WitnessTransfer k h) (out : Fin h)
    (s : Summary k) (closed : s.Closed) (consistent : s.consistent = true) (fixed : table.fixedOn out s = false)
    (i : Fin k) (source : i ∈ table.sources out) (viable : s.negative.get i = false) :
    ∃ j ∈ table.essential out s, s.reaches i j = true := by
  obtain ⟨j, part, path, maximal⟩ := s.reaches_maximal closed (table.sources out) i
  have member := part.elim (fun eq => eq.symm ▸ source) id
  have canLive := Bool.eq_false_iff.mpr fun no => Bool.noConfusion (viable.symm.trans (closed.propagateOff no path))
  exact ⟨j, (table.mem_essential out s j).mpr ⟨consistent,fixed,member,canLive,maximal⟩, path⟩

/-- A key must contain a member of every maximal viable source class of the row. -/
theorem WitnessTransfer.row_key_classes (table : WitnessTransfer k h) (out : Fin h) (s : Summary k) (closed : s.Closed)
    (key : List (Fin k)) :
    (∀ a b, s.Accepts a → s.Accepts b → (∀ i ∈ key, a i = b i) → table.run a out = table.run b out) ↔
      ∀ i ∈ table.essential out s, ∃ j ∈ key, s.Twin i j := by
  by_cases consistent : s.consistent = true
  · by_cases fixed : table.fixedOn out s = true
    · refine ⟨fun _ i member => ?_, fun _ a b goodA goodB _ => ?_⟩
      · have no := ((table.mem_essential out s i).mp member).2.1
        exact Bool.noConfusion (no.symm.trans fixed)
      · rw [table.fixedOn_read out s fixed goodA, table.fixedOn_read out s fixed goodB]
    · have notFixed := Bool.eq_false_iff.mpr fixed
      obtain ⟨seed, legal⟩ := closed.consistent_exact.mp consistent
      obtain ⟨offFits, off⟩ := table.zero_model out s closed notFixed legal
      rw [table.key_exact out s closed offFits off key]
      constructor
      · intro covers i member
        obtain ⟨_, _, used, viable, terminal⟩ := (table.mem_essential out s i).mp member
        obtain ⟨j, named, link, off⟩ := covers i used viable
        obtain ⟨l, source, backward⟩ : ∃ l ∈ table.sources out, s.reaches j l = true := by
          have notNegative : s.negative.get j = false := Bool.eq_false_iff.mpr fun no =>
            Bool.noConfusion (viable.symm.trans (closed.propagateOff no link))
          have any : (table.sources out).any (s.reaches j) = true := by simpa [Summary.available, notNegative] using off
          exact List.any_eq_true.mp any
        exact ⟨j, named, link, closed.trans backward (terminal l source (closed.trans link backward))⟩
      · intro covers i source viable
        obtain ⟨r, essential, leads⟩ := table.source_essential out s closed consistent notFixed i source viable
        obtain ⟨j, named, forward, backward⟩ := covers r essential
        have sourceR := ((table.mem_essential out s r).mp essential).2.2.1
        have hits := List.any_eq_true.mpr ⟨r, sourceR, backward⟩
        exact ⟨j, named, closed.trans leads forward, by simp [Summary.available, hits]⟩
  · refine ⟨fun _ i member => ?_, fun _ a _ good _ _ => ?_⟩
    · exact (consistent ((table.mem_essential out s i).mp member).1).elim
    · exact (consistent (closed.consistent_exact.mpr ⟨a, good⟩)).elim

/-- The requested rows share one canonical representative of each essential class. -/
@[nospecialize] def WitnessTransfer.minimalKey (table : WitnessTransfer k h) (s : Summary k) (outputs : List (Fin h)) : List (Fin k) :=
  let needed := (outputs.flatMap (fun out => table.essential out s)).map s.representative
  (List.finRange k).filter needed.contains

theorem WitnessTransfer.mem_minimalKey (table : WitnessTransfer k h) (s : Summary k) (outputs : List (Fin h)) (rep : Fin k) :
    rep ∈ table.minimalKey s outputs ↔ ∃ out ∈ outputs, ∃ port ∈ table.essential out s, s.representative port = rep := by
  simp only [minimalKey,List.mem_filter, mem_finRange,true_and,List.contains_iff_mem,List.mem_map]
  constructor
  · rintro ⟨port, appears, same⟩
    obtain ⟨out, listed, used⟩ := List.mem_flatMap.mp appears
    exact ⟨out,listed,port,used,same⟩
  · rintro ⟨out,listed,port,used,same⟩
    exact ⟨port,List.mem_flatMap.mpr ⟨out,listed,used⟩,same⟩

def WitnessTransfer.Determines (table : WitnessTransfer k h) (s : Summary k) (outputs : List (Fin h)) (key : List (Fin k)) : Prop :=
  ∀ a b, s.Accepts a → s.Accepts b → (∀ i ∈ key, a i = b i) → outputs.map (table.run a) = outputs.map (table.run b)

theorem WitnessTransfer.joint_key_classes (table : WitnessTransfer k h) (s : Summary k) (closed : s.Closed)
    (outputs : List (Fin h)) (key : List (Fin k)) :
    table.Determines s outputs key ↔ ∀ out ∈ outputs, ∀ i ∈ table.essential out s, ∃ j ∈ key, s.Twin i j := by
  constructor
  · intro determines out listed
    apply (table.row_key_classes out s closed key).mp
    intro a b legalA legalB agrees
    exact List.map_inj_left.mp (determines a b legalA legalB agrees) out listed
  · intro covers a b legalA legalB agrees
    apply List.map_congr_left
    intro out listed
    exact (table.row_key_classes out s closed key).mpr (covers out listed) a b legalA legalB agrees

theorem WitnessTransfer.minimalKey_exact (table : WitnessTransfer k h) (s : Summary k) (closed : s.Closed)
    (outputs : List (Fin h)) :
    table.Determines s outputs (table.minimalKey s outputs) ∧
      ∀ other, table.Determines s outputs other → (table.minimalKey s outputs).length ≤ other.length := by
  refine ⟨(table.joint_key_classes s closed outputs _).mpr ?_, ?_⟩
  · intro out listed port used
    exact ⟨s.representative port, (table.mem_minimalKey s outputs _).mpr ⟨out,listed,port,used,rfl⟩,
      s.representative_twin closed port⟩
  · intro other determines
    have covers := (table.joint_key_classes s closed outputs other).mp determines
    have distinct : (table.minimalKey s outputs).Nodup := (finRange_distinct _).filter _
    have fits rep (appears : rep ∈ table.minimalKey s outputs) : rep ∈ other.map s.representative := by
      obtain ⟨out,listed,port,used,rfl⟩ := (table.mem_minimalKey s outputs rep).mp appears
      obtain ⟨choice,mem,twins⟩ := covers out listed port used
      exact List.mem_map.mpr ⟨choice,mem,((s.representative_eq closed port choice).mpr twins).symm⟩
    simpa only [List.length_map] using nodup_length_of_subset _ _ distinct fits

theorem WitnessTransfer.essential_run (table : WitnessTransfer k h) (out : Fin h) (s : Summary k) (closed : s.Closed)
    (v : Fin k → Bool) (legal : s.Accepts v) :
    table.run v out = (table.fixedOn out s || (table.essential out s).any v) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true_iff, List.any_eq_true]
  constructor
  · intro bit
    by_cases fixed : table.fixedOn out s = true
    · exact .inl fixed
    · rcases (table.run_true v out).mp bit with on | ⟨i, hit, route⟩
      · exact (fixed (Bool.or_eq_true_iff.mpr (.inl on))).elim
      · have viable : s.negative.get i = false := Bool.eq_false_iff.mpr fun off =>
          Bool.noConfusion ((legal.2.2.1 i off).symm.trans hit)
        obtain ⟨j, member, reaches⟩ := table.source_essential out s closed (closed.consistent_exact.mpr ⟨v,legal⟩)
          (Bool.eq_false_iff.mpr fixed) i ((table.mem_sources out i).mpr route) viable
        exact .inr ⟨j, member, legal.follow reaches hit⟩
  · rintro (on | ⟨i, member, bit⟩)
    · exact table.fixedOn_read out s on legal
    · have source := ((table.mem_essential out s i).mp member).2.2.1
      exact (table.run_true v out).mpr (.inr ⟨i,bit,(table.mem_sources out i).mp source⟩)

/-- A sparse readout keeps the original input names only in the key. Each row uses short indices into it. -/
structure ProjectedWitness (k : Nat) where
  key : List (Fin k)
  rows : List (Bool × List (Fin key.length))

def ProjectedWitness.input (plan : ProjectedWitness k) (v : Fin k → Bool) : Vector Bool plan.key.length :=
  ⟨(plan.key.map v).toArray, by simp⟩

theorem ProjectedWitness.input_get (plan : ProjectedWitness k) (v : Fin k → Bool) (i : Fin plan.key.length) :
    (plan.input v).get i = v (plan.key.get i) := by
  simp [input, Vector.get, List.get_eq_getElem]

@[nospecialize] def ProjectedWitness.read (plan : ProjectedWitness k) (bits : Vector Bool plan.key.length) : List Bool :=
  plan.rows.map fun (fixed, slots) => fixed || slots.any bits.get

@[nospecialize] def WitnessTransfer.project (table : WitnessTransfer k h) (s : Summary k) (outputs : List (Fin h)) : ProjectedWitness k :=
  let key := table.minimalKey s outputs
  let names : Vector (Fin k) key.length := ⟨key.toArray, List.size_toArray⟩
  let rows := outputs.map fun out =>
    let required := (table.essential out s).map s.representative
    (table.fixedOn out s, (List.finRange key.length).filter (fun i => required.contains (names.get i)))
  ⟨key, rows⟩

theorem WitnessTransfer.project_exact (table : WitnessTransfer k h) (s : Summary k) (closed : s.Closed)
    (outputs : List (Fin h)) (v : Fin k → Bool) (legal : s.Accepts v) :
    let plan := table.project s outputs
    plan.read (plan.input v) = outputs.map (table.run v) := by
  let plan := table.project s outputs
  let key := table.minimalKey s outputs
  let names : Vector (Fin k) key.length := ⟨key.toArray, List.size_toArray⟩
  have names_get (i : Fin key.length) : names.get i = key.get i := by simp [names, Vector.get, List.get_eq_getElem]
  unfold ProjectedWitness.read
  dsimp only [project]
  rw [List.map_map]
  apply List.map_congr_left
  intro out listed
  simp only [Function.comp_def]
  rw [table.essential_run out s closed v legal]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_filter, mem_finRange, true_and, List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨i, ⟨src, needed, rep⟩, active⟩
    rw [ProjectedWitness.input_get] at active
    change v (key.get i) = true at active
    change s.representative src = names.get i at rep
    rw [names_get] at rep
    have same := (s.representative_twin closed src).agrees legal
    exact ⟨src, needed, same.trans (rep ▸ active)⟩
  · rintro ⟨src, needed, active⟩
    obtain ⟨i, rep⟩ := List.get_of_mem ((table.mem_minimalKey s outputs _).mpr ⟨out,listed,src,needed,rfl⟩)
    have same := (s.representative_twin closed src).agrees legal
    refine ⟨i, ⟨src, needed, ?_⟩, ?_⟩
    · change _ = names.get i
      rw [names_get, rep]
    · rw [ProjectedWitness.input_get]
      change v (key.get i) = true
      rw [rep, ← same]
      exact active

end CVLab.HighLifeRowBlocks.Clause
