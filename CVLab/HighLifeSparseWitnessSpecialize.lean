import CVLab.HighLifeConditionalFiberKey

namespace CVLab.HighLifeRowBlocks.Clause

variable {k : Nat}

abbrev WitnessSourceRow (k : Nat) := Bool × List (Fin k)

def WitnessSourceRow.read (row : WitnessSourceRow k) (v : Fin k → Bool) : Bool := row.1 || row.2.any v

/-- Interpret an existing sparse plan using original port names. -/
def ProjectedWitness.sourceRows (plan : ProjectedWitness k) : List (WitnessSourceRow k) :=
  let names : Vector (Fin k) plan.key.length := ⟨plan.key.toArray, List.size_toArray⟩
  plan.rows.map fun (fixed, slots) => (fixed, slots.map names.get)

theorem ProjectedWitness.sourceRows_read (plan : ProjectedWitness k) (v : Fin k → Bool) :
    plan.sourceRows.map (fun row => row.read v) = plan.read (plan.input v) := by
  unfold sourceRows ProjectedWitness.read
  rw [List.map_map]
  apply List.map_congr_left
  intro ⟨fixed,slots⟩ _
  simp only [Function.comp_def, WitnessSourceRow.read, List.any_map]
  congr 1
  apply congrArg (fun f : Fin plan.key.length → Bool => slots.any f)
  funext i
  rw [plan.input_get]
  simp [Vector.get, List.get_eq_getElem]

private def Summary.reduceSourceRow (s : Summary k) (row : WitnessSourceRow k) : WitnessSourceRow k :=
  (s.rowFixed row.1 row.2, (s.essentialSources row.1 row.2).map s.representative)

/-- Compile directly from sparse supports. No dense transfer is constructed. -/
@[nospecialize] def Summary.compileSources (s : Summary k) (rows : List (WitnessSourceRow k)) : ProjectedWitness k :=
  let reduced := rows.map s.reduceSourceRow
  let needed := reduced.flatMap Prod.snd
  let key := (List.finRange k).filter needed.contains
  let names : Vector (Fin k) key.length := ⟨key.toArray, List.size_toArray⟩
  ⟨key, reduced.map fun (fixed, ports) =>
    (fixed, (List.finRange key.length).filter fun i => ports.contains (names.get i))⟩

/-- Dense reference for proofs only. -/
private def reference (rows : List (WitnessSourceRow k)) : WitnessTransfer k rows.length :=
  ⟨Vector.ofFn fun i => (rows.get i).1,
    Vector.ofFn fun i => Vector.ofFn fun j => (rows.get i).2.contains j⟩

private theorem reference_forced (rows : List (WitnessSourceRow k)) (i : Fin rows.length) :
    (reference rows).forced.get i = (rows.get i).1 := Vector.getElem_ofFn i.isLt

private theorem reference_sources (rows : List (WitnessSourceRow k)) (i : Fin rows.length) (j : Fin k) :
    j ∈ (reference rows).sources i ↔ j ∈ (rows.get i).2 := by
  rw [WitnessTransfer.mem_sources]
  have row : (reference rows).routes.get i = Vector.ofFn (fun j => (rows.get i).2.contains j) := Vector.getElem_ofFn i.isLt
  rw [row]
  have slot : (Vector.ofFn (fun j => (rows.get i).2.contains j)).get j = (rows.get i).2.contains j := Vector.getElem_ofFn j.isLt
  rw [slot, List.contains_iff_mem]

private theorem reference_run (rows : List (WitnessSourceRow k)) (i : Fin rows.length) (v : Fin k → Bool) :
    (reference rows).run v i = (rows.get i).read v := by
  apply Bool.eq_iff_iff.mpr
  rw [WitnessTransfer.run_true, reference_forced]
  simp only [WitnessSourceRow.read, Bool.or_eq_true_iff, List.any_eq_true, ← WitnessTransfer.mem_sources, reference_sources]
  exact or_congr_right ⟨fun ⟨p, on, mem⟩ => ⟨p,mem,on⟩, fun ⟨p, mem, on⟩ => ⟨p,on,mem⟩⟩

private theorem reference_fixed (s : Summary k) (rows : List (WitnessSourceRow k)) (i : Fin rows.length) :
    s.rowFixed ((reference rows).forced.get i) ((reference rows).sources i) = s.rowFixed (rows.get i).1 (rows.get i).2 := by
  simp only [Summary.rowFixed, reference_forced]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, reference_sources]

private theorem reference_essential (s : Summary k) (rows : List (WitnessSourceRow k)) (i : Fin rows.length) (j : Fin k) :
    j ∈ (reference rows).essential i s ↔ j ∈ s.essentialSources (rows.get i).1 (rows.get i).2 := by
  unfold WitnessTransfer.essential
  rw [s.mem_essentialSources, s.mem_essentialSources, reference_fixed, reference_sources]
  simp only [reference_sources]

private theorem Summary.compileSources_key (s : Summary k) (rows : List (WitnessSourceRow k)) :
    (s.compileSources rows).key = (reference rows).minimalKey s (List.finRange rows.length) := by
  unfold compileSources WitnessTransfer.minimalKey
  dsimp only
  apply List.filter_congr
  intro i _
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem, List.mem_flatMap, List.mem_map, mem_finRange, true_and, reference_essential]
  constructor
  · rintro ⟨r, ⟨row, listed, rfl⟩, used⟩
    obtain ⟨j, essential, same⟩ := List.mem_map.mp used
    obtain ⟨out, named⟩ := List.get_of_mem listed
    exact ⟨j, ⟨out, named.symm ▸ essential⟩, same⟩
  · rintro ⟨j, ⟨out, essential⟩, same⟩
    exact ⟨s.reduceSourceRow (rows.get out), ⟨rows.get out, rows.get_mem out, rfl⟩, List.mem_map.mpr ⟨j,essential,same⟩⟩

private theorem reference_normal (s : Summary k) (closed : s.Closed) (rows : List (WitnessSourceRow k))
    (i : Fin rows.length) (v : Fin k → Bool) (legal : s.Accepts v) :
    (s.reduceSourceRow (rows.get i)).read v = (rows.get i).read v := by
  rw [← reference_run]
  unfold Summary.reduceSourceRow WitnessSourceRow.read
  rw [WitnessTransfer.essential_run (reference rows) i s closed v legal]
  change (s.rowFixed (rows.get i).1 (rows.get i).2 || _) =
    (s.rowFixed ((reference rows).forced.get i) ((reference rows).sources i) || _)
  rw [reference_fixed]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_map, reference_essential]
  constructor
  · rintro ⟨_,⟨j,mem,rfl⟩, on⟩
    exact ⟨j, mem, (s.representative_twin closed j).agrees legal |>.trans on⟩
  · rintro ⟨j, mem, on⟩
    exact ⟨s.representative j,⟨j,mem,rfl⟩, (s.representative_twin closed j).agrees legal |>.symm.trans on⟩

theorem Summary.compileSources_read (s : Summary k) (closed : s.Closed) (rows : List (WitnessSourceRow k))
    (v : Fin k → Bool) (legal : s.Accepts v) :
    let plan := s.compileSources rows
    plan.read (plan.input v) = rows.map (fun row => row.read v) := by
  let reduced := rows.map s.reduceSourceRow
  let key := (List.finRange k).filter ((reduced.flatMap Prod.snd).contains)
  let names : Vector (Fin k) key.length := ⟨key.toArray, List.size_toArray⟩
  have names_get (i : Fin key.length) : names.get i = key.get i := by simp [names, Vector.get, List.get_eq_getElem]
  unfold ProjectedWitness.read
  dsimp only [compileSources]
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro row listed
  obtain ⟨out, index⟩ := List.get_of_mem listed
  have normalized := reference_normal s closed rows out v legal
  rw [index] at normalized
  rw [← normalized]
  simp only [Function.comp_def, WitnessSourceRow.read]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_filter, mem_finRange, true_and, List.contains_iff_mem, ProjectedWitness.input_get]
  constructor
  · intro ⟨j, member, active⟩
    change names.get j ∈ (s.reduceSourceRow row).2 at member
    change v (key.get j) = true at active
    exact ⟨names.get j, member, (congrArg v (names_get j)).trans active⟩
  · rintro ⟨j, member, active⟩
    have belongs : j ∈ key := by
      simp only [key, List.mem_filter, mem_finRange, true_and, List.contains_iff_mem, List.mem_flatMap]
      exact ⟨s.reduceSourceRow row, List.mem_map_of_mem listed, member⟩
    obtain ⟨i, exactName⟩ := List.get_of_mem belongs
    refine ⟨i, ?_, ?_⟩
    · change names.get i ∈ (s.reduceSourceRow row).2
      rw [names_get, exactName]
      exact member
    · change v (key.get i) = true
      rw [exactName]
      exact active

theorem Summary.compileSources_minimal (s : Summary k) (closed : s.Closed) (rows : List (WitnessSourceRow k))
    (other : List (Fin k)) (enough : ∀ a b, s.Accepts a → s.Accepts b → (∀ i ∈ other, a i = b i) →
      rows.map (fun row => row.read a) = rows.map (fun row => row.read b)) :
    (s.compileSources rows).key.length ≤ other.length := by
  rw [s.compileSources_key rows]
  apply ((reference rows).minimalKey_exact s closed _).2 other
  intro a b goodA goodB agrees
  apply List.map_congr_left
  intro i _
  rw [reference_run, reference_run]
  exact List.map_inj_left.mp (enough a b goodA goodB agrees) _ (rows.get_mem i)

/-- Every retained slot can vary between the least and greatest models. -/
theorem Summary.compileSources_support (s : Summary k) (closed : s.Closed) (rows : List (WitnessSourceRow k))
    (pos : Nat) (row : Bool × List (Fin (s.compileSources rows).key.length))
    (located : (s.compileSources rows).rows[pos]? = some row) (slot : Fin (s.compileSources rows).key.length)
    (used : slot ∈ row.2) :
    row.1 = false ∧ s.positive.get ((s.compileSources rows).key.get slot) = false ∧
      s.negative.get ((s.compileSources rows).key.get slot) = false := by
  let reduced := rows.map s.reduceSourceRow
  let key := (List.finRange k).filter ((reduced.flatMap Prod.snd).contains)
  let names : Vector (Fin k) key.length := ⟨key.toArray, List.size_toArray⟩
  have named (i : Fin key.length) : names.get i = key.get i := by simp [names, Vector.get, List.get_eq_getElem]
  change (reduced.map fun (fixed, ports) =>
    (fixed, (List.finRange key.length).filter fun i => ports.contains (names.get i)))[pos]? = some row at located
  simp only [reduced, List.getElem?_map, Option.map_map, Function.comp_def] at located
  cases source : rows[pos]? with
  | none => simp [source] at located
  | some raw =>
    have rowEq : row = (s.rowFixed raw.1 raw.2, (List.finRange key.length).filter fun i =>
        ((s.essentialSources raw.1 raw.2).map s.representative).contains (names.get i)) := by
      simpa [source, reduceSourceRow, eq_comm] using located
    rw [rowEq] at used
    obtain ⟨port,essential,rep⟩ := List.mem_map.mp (List.contains_iff_mem.mp (List.mem_filter.mp used).2)
    obtain ⟨_,fixed,member,viable,_⟩ := (s.mem_essentialSources raw.1 raw.2 port).mp essential
    have unpinned := List.any_eq_false.mp (Bool.or_eq_false_iff.mp fixed).2 port member
    have twins := s.representative_twin closed port
    change row.1 = false ∧ s.positive.get (key.get slot) = false ∧ s.negative.get (key.get slot) = false
    rw [rowEq, ← named slot, ← rep]
    exact ⟨fixed,
      Bool.eq_false_iff.mpr fun pin => unpinned (closed.propagateOn pin twins.2),
      Bool.eq_false_iff.mpr fun pin => Bool.noConfusion (viable.symm.trans (closed.propagateOff pin twins.1))⟩

/-- Specialize a compiled sparse plan to a single projection fiber. -/
def ProjectedWitness.specialize (plan : ProjectedWitness k) (s : Summary k)
    (outer : List (Fin k)) (input : Fin k → Bool) : ProjectedWitness k :=
  (s.fiberSummary outer input).compileSources plan.sourceRows

theorem ProjectedWitness.specialize_exact (plan : ProjectedWitness k) (s : Summary k) (closed : s.Closed)
    (outer : List (Fin k)) (input query : Fin k → Bool) (legal : s.Accepts input) (good : s.Accepts query)
    (same : outer.map query = outer.map input) :
    let compiled := plan.specialize s outer input
    compiled.read (compiled.input query) = plan.read (plan.input query) := by
  dsimp only
  rw [specialize, Summary.compileSources_read, sourceRows_read]
  · exact s.fiberSummary_closed closed outer input legal
  · exact (s.fiberSummary_exact closed outer input legal query).mpr ⟨good,same⟩

def ProjectedWitness.DeterminesFiber (plan : ProjectedWitness k) (s : Summary k)
    (outer : List (Fin k)) (input : Fin k → Bool) (key : List (Fin k)) : Prop :=
  ∀ a b, s.Accepts a → s.Accepts b → outer.map a = outer.map input → outer.map b = outer.map input →
    (∀ i ∈ key, a i = b i) → plan.read (plan.input a) = plan.read (plan.input b)

theorem ProjectedWitness.specialize_minimal (plan : ProjectedWitness k) (s : Summary k) (closed : s.Closed)
    (outer : List (Fin k)) (input : Fin k → Bool) (legal : s.Accepts input) :
    let key := (plan.specialize s outer input).key
    plan.DeterminesFiber s outer input key ∧
      ∀ other, plan.DeterminesFiber s outer input other → key.length ≤ other.length := by
  refine ⟨?_, ?_⟩
  · intro a b goodA goodB sameA sameB agrees
    rw [← plan.specialize_exact s closed outer input a legal goodA sameA,
      ← plan.specialize_exact s closed outer input b legal goodB sameB]
    have equalInput := List.map_congr_left agrees
    simp [ProjectedWitness.input, equalInput]
  · intro other enough
    apply (s.fiberSummary outer input).compileSources_minimal (s.fiberSummary_closed closed outer input legal) _ other
    intro a b goodA goodB agrees
    obtain ⟨rootA,sameA⟩ := (s.fiberSummary_exact closed outer input legal a).mp goodA
    obtain ⟨rootB,sameB⟩ := (s.fiberSummary_exact closed outer input legal b).mp goodB
    simpa only [sourceRows_read] using enough a b rootA rootB sameA sameB agrees

end CVLab.HighLifeRowBlocks.Clause
