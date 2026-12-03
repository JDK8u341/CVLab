import CVLab.HighLifeMinimalWitnessKey

namespace CVLab.HighLifeRowBlocks.Clause

variable {k h : Nat}

/-- Prepare the extremal completions as point queries on the interface. -/
@[noinline] def Summary.keyBounds (s : Summary k) (key : List (Fin k)) (v : Fin k → Bool) : (Fin k → Bool) × (Fin k → Bool) :=
  let ports : Vector (Fin k) key.length := ⟨key.toArray, List.size_toArray⟩
  let pins := Vector.ofFn (v ∘ ports.get)
  let off := key.filter (fun i => !v i)
  (s.choose ports.get pins.get, s.available off)

def Summary.keyExtrema (s : Summary k) (key : List (Fin k)) (v : Fin k → Bool) : Vector Bool k × Vector Bool k :=
  let (low, high) := s.keyBounds key v
  (Vector.ofFn low, Vector.ofFn high)

private theorem snapshot_get (f : Fin k → Bool) : (Vector.ofFn f).get = f :=
  funext fun i => Vector.getElem_ofFn i.isLt

/-- Both bounds belong to the same legal fiber and bound every member coordinatewise. -/
theorem Summary.keyExtrema_exact {s : Summary k} (closed : s.Closed) (key : List (Fin k)) (v : Fin k → Bool)
    (legal : s.Accepts v) :
    let (low, high) := s.keyExtrema key v
    (s.Accepts low.get ∧ key.map low.get = key.map v) ∧
    (s.Accepts high.get ∧ key.map high.get = key.map v) ∧
    ∀ w, s.Accepts w → key.map w = key.map v →
      (∀ i, low.get i = true → w i = true) ∧ (∀ i, w i = true → high.get i = true) := by
  let ports : Vector (Fin k) key.length := ⟨key.toArray, List.size_toArray⟩
  let off := key.filter (fun i => !v i)
  have port_eq (j : Fin key.length) : ports.get j = key.get j := by simp [ports, Vector.get, List.get_eq_getElem]
  have listed (j : Fin key.length) : ports.get j ∈ key := by rw [port_eq]; exact key.get_mem j
  have zero (i : Fin k) (mem : i ∈ off) : v i = false := by
    simpa [off] using (List.mem_filter.mp mem).2
  have clear (i : Fin k) (mem : i ∈ off) : s.positive.get i = false :=
    Bool.eq_false_iff.mpr fun pin => Bool.noConfusion ((zero i mem).symm.trans (legal.2.1 i pin))
  obtain ⟨loFits, loAgrees, loBound⟩ := closed.choose_least ports.get (v ∘ ports.get) legal (fun _ => rfl)
  obtain ⟨hiFits, hiOff⟩ := closed.available_accepts legal off clear
  simp only [Summary.keyExtrema, Summary.keyBounds, snapshot_get]
  refine ⟨⟨loFits, List.map_congr_left ?_⟩, ⟨hiFits, List.map_congr_left ?_⟩, ?_⟩
  · intro i mem
    obtain ⟨j, found⟩ := List.get_of_mem mem
    have atPort : ports.get j = i := (port_eq j).trans found
    simpa [atPort] using loAgrees j
  · intro i mem
    cases pin : v i with
    | false => exact hiOff i (List.mem_filter.mpr ⟨mem, by simp [pin]⟩)
    | true => exact s.available_largest legal off zero i pin
  · intro w good same
    have matchPins (i : Fin k) (mem : i ∈ key) : w i = v i := List.map_inj_left.mp same i mem
    refine ⟨loBound w good (fun j => matchPins _ (listed j)), ?_⟩
    exact s.available_largest good off fun i mem => (matchPins i (List.mem_filter.mp mem).1).trans (zero i mem)

theorem WitnessTransfer.run_mono (table : WitnessTransfer k h) {a b : Fin k → Bool}
    (le : ∀ i, a i = true → b i = true) (out : Fin h) (on : table.run a out = true) : table.run b out = true := by
  apply (table.run_true b out).mpr
  rcases (table.run_true a out).mp on with fixed | ⟨i,active,route⟩
  · exact .inl fixed
  · exact .inr ⟨i,le i active,route⟩

/-- Test an old answer by reading only the two extremal legal completions of the requested key. -/
@[nospecialize] def WitnessTransfer.checkFiber (table : WitnessTransfer k h) (s : Summary k) (outputs : List (Fin h))
    (key : List (Fin k)) (v : Fin k → Bool) (answer : List Bool) : Bool :=
  let (low, high) := s.keyExtrema key v
  outputs.map (table.run low.get) == answer && outputs.map (table.run high.get) == answer

/-- On an inhabited fiber, the old answer is reusable exactly when it agrees with both endpoints. -/
theorem WitnessTransfer.checkFiber_exact (table : WitnessTransfer k h) (s : Summary k) (closed : s.Closed)
    (outputs : List (Fin h)) (key : List (Fin k)) (v : Fin k → Bool) (legal : s.Accepts v) (answer : List Bool) :
    table.checkFiber s outputs key v answer = true ↔
      ∀ w, s.Accepts w → key.map w = key.map v → outputs.map (table.run w) = answer := by
  let lo := (s.keyExtrema key v).1.get
  let hi := (s.keyExtrema key v).2.get
  obtain ⟨low, high, between⟩ := s.keyExtrema_exact closed key v legal
  change ((outputs.map (table.run lo) == answer) && (outputs.map (table.run hi) == answer)) = true ↔ _
  simp only [Bool.and_eq_true_iff, beq_iff_eq]
  constructor
  · rintro ⟨one, two⟩ w good keyEq
    obtain ⟨fromLow, toHigh⟩ := between w good keyEq
    rw [← one]
    apply List.map_congr_left
    intro j member
    have endpoints := List.map_inj_left.mp (one.trans two.symm) j member
    exact Bool.eq_iff_iff.mpr ⟨fun on => endpoints.trans (table.run_mono toHigh j on), table.run_mono fromLow j⟩
  · intro valid
    exact ⟨valid _ low.1 low.2, valid _ high.1 high.2⟩

theorem WitnessTransfer.checkFiber_congr (table : WitnessTransfer k h) (s : Summary k) (closed : s.Closed)
    (outputs : List (Fin h)) (key : List (Fin k)) (v w : Fin k → Bool) (legalV : s.Accepts v) (legalW : s.Accepts w)
    (same : key.map w = key.map v) (answer : List Bool) :
    table.checkFiber s outputs key v answer = table.checkFiber s outputs key w answer := by
  apply Bool.eq_iff_iff.mpr
  rw [table.checkFiber_exact s closed outputs key v legalV, table.checkFiber_exact s closed outputs key w legalW]
  constructor
  · exact fun h u good eq => h u good (eq.trans same)
  · exact fun h u good eq => h u good (eq.trans same.symm)

theorem ProjectedWitness.row_monotone (plan : ProjectedWitness k) {a b : Fin k → Bool}
    (moves : ∀ i, a i = true → b i = true) (row : Bool × List (Fin plan.key.length)) :
    (row.1 || row.2.any (plan.input a).get) = true → (row.1 || row.2.any (plan.input b).get) = true := by
  simp only [Bool.or_eq_true_iff, List.any_eq_true, ProjectedWitness.input_get]
  rintro (fixed | ⟨i,member,hit⟩)
  · exact .inl fixed
  · exact .inr ⟨i,member,moves _ hit⟩

theorem Summary.keyBounds_exact {s : Summary k} (closed : s.Closed) (key : List (Fin k)) (v : Fin k → Bool)
    (legal : s.Accepts v) :
    let lo := (s.keyBounds key v).1
    let hi := (s.keyBounds key v).2
    (s.Accepts lo ∧ key.map lo = key.map v) ∧ (s.Accepts hi ∧ key.map hi = key.map v) ∧
    ∀ w, s.Accepts w → key.map w = key.map v →
      (∀ i, lo i = true → w i = true) ∧ (∀ i, w i = true → hi i = true) := by
  let lo := (s.keyBounds key v).1
  let hi := (s.keyBounds key v).2
  have complete := s.keyExtrema_exact closed key v legal
  change (s.Accepts (Vector.ofFn lo).get ∧ key.map (Vector.ofFn lo).get = key.map v) ∧
    (s.Accepts (Vector.ofFn hi).get ∧ key.map (Vector.ofFn hi).get = key.map v) ∧
    (∀ w, s.Accepts w → key.map w = key.map v →
      (∀ i, (Vector.ofFn lo).get i = true → w i = true) ∧
      (∀ i, w i = true → (Vector.ofFn hi).get i = true)) at complete
  simpa only [snapshot_get] using complete

/-- Read only the coordinates in the new sparse plan at the two extremal completions. -/
@[nospecialize] def ProjectedWitness.checkFiber (plan : ProjectedWitness k) (s : Summary k)
    (key : List (Fin k)) (v : Fin k → Bool) (answer : List Bool) : Bool :=
  let (low, high) := s.keyBounds key v
  plan.read (plan.input low) == answer && plan.read (plan.input high) == answer

theorem ProjectedWitness.checkFiber_exact (plan : ProjectedWitness k) (s : Summary k) (closed : s.Closed)
    (key : List (Fin k)) (v : Fin k → Bool) (legal : s.Accepts v) (answer : List Bool) :
    plan.checkFiber s key v answer = true ↔
      ∀ w, s.Accepts w → key.map w = key.map v → plan.read (plan.input w) = answer := by
  let lo := (s.keyBounds key v).1
  let hi := (s.keyBounds key v).2
  obtain ⟨low, high, between⟩ := s.keyBounds_exact closed key v legal
  change ((plan.read (plan.input lo) == answer) && (plan.read (plan.input hi) == answer)) = true ↔ _
  simp only [Bool.and_eq_true_iff, beq_iff_eq]
  constructor
  · rintro ⟨one, two⟩ w good same
    obtain ⟨fromLow, toHigh⟩ := between w good same
    rw [← one]
    have endpoints := one.trans two.symm
    unfold ProjectedWitness.read at endpoints ⊢
    apply List.map_congr_left
    intro ⟨fixed,slots⟩ member
    have equal := List.map_inj_left.mp endpoints (fixed,slots) member
    exact Bool.eq_iff_iff.mpr ⟨fun on => equal.trans (plan.row_monotone toHigh (fixed,slots) on),
      plan.row_monotone fromLow (fixed,slots)⟩
  · intro valid
    exact ⟨valid lo low.1 low.2, valid hi high.1 high.2⟩

theorem ProjectedWitness.checkFiber_congr (plan : ProjectedWitness k) (s : Summary k) (closed : s.Closed)
    (key : List (Fin k)) (v w : Fin k → Bool) (legalV : s.Accepts v) (legalW : s.Accepts w)
    (same : key.map w = key.map v) (answer : List Bool) :
    plan.checkFiber s key v answer = plan.checkFiber s key w answer := by
  apply Bool.eq_iff_iff.mpr
  rw [plan.checkFiber_exact s closed key v legalV, plan.checkFiber_exact s closed key w legalW]
  constructor
  · exact fun h u good eq => h u good (eq.trans same)
  · exact fun h u good eq => h u good (eq.trans same.symm)

end CVLab.HighLifeRowBlocks.Clause
