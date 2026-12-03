import CVLab.HighLifeWitnessFibers

namespace CVLab.HighLifeRowBlocks.Clause

variable {k h : Nat}

/-- Compile an inhabited key fiber by sharing reachability and changing just the forced bits. -/
@[nospecialize] def Summary.fiberSummary (s : Summary k) (key : List (Fin k)) (v : Fin k → Bool) : Summary k :=
  let (lo, hi) := s.keyBounds key v
  {s with positive := Vector.ofFn lo, negative := Vector.ofFn fun i => !hi i}

theorem Summary.fiberSummary_congr (s : Summary k) (key : List (Fin k)) {a b : Fin k → Bool}
    (same : key.map a = key.map b) : s.fiberSummary key a = s.fiberSummary key b := by
  let ports : Vector (Fin k) key.length := ⟨key.toArray, List.size_toArray⟩
  have agree := List.map_inj_left.mp same
  have on : a ∘ ports.get = b ∘ ports.get := by
    funext i
    apply agree
    exact key.get_mem i
  have off : key.filter (fun i => !a i) = key.filter (fun i => !b i) :=
    List.filter_congr fun p member => congrArg Bool.not (agree p member)
  have bounds : s.keyBounds key a = s.keyBounds key b := by
    change (s.choose ports.get (Vector.ofFn (a ∘ ports.get)).get, s.available (key.filter fun i => !a i)) =
      (s.choose ports.get (Vector.ofFn (b ∘ ports.get)).get, s.available (key.filter fun i => !b i))
    rw [on, off]
  simp only [fiberSummary, bounds]

theorem Summary.fiber_pins (s : Summary k) (key : List (Fin k)) (v : Fin k → Bool) (i : Fin k) :
    (s.fiberSummary key v).positive.get i = (s.keyBounds key v).1 i ∧
      (s.fiberSummary key v).negative.get i = !(s.keyBounds key v).2 i := by
  exact ⟨Vector.getElem_ofFn i.isLt,Vector.getElem_ofFn i.isLt⟩

theorem Summary.fiberSummary_exact {s : Summary k} (closed : s.Closed) (key : List (Fin k)) (v : Fin k → Bool)
    (legal : s.Accepts v) (w : Fin k → Bool) :
    (s.fiberSummary key v).Accepts w ↔ s.Accepts w ∧ key.map w = key.map v := by
  obtain ⟨low,high,between⟩ := s.keyBounds_exact closed key v legal
  constructor
  · intro fits
    refine ⟨⟨fits.1, ?_, ?_, fits.2.2.2⟩, List.map_congr_left ?_⟩
    · intro i pin
      exact fits.2.1 i ((s.fiber_pins key v i).1.trans (low.1.2.1 i pin))
    · intro i pin
      exact fits.2.2.1 i (by rw [(s.fiber_pins key v i).2, high.1.2.2.1 i pin]; rfl)
    · intro i member
      cases eq : v i with
      | false =>
        have same := List.map_inj_left.mp high.2 i member
        exact fits.2.2.1 i (by rw [(s.fiber_pins key v i).2, same, eq]; rfl)
      | true =>
        have same := List.map_inj_left.mp low.2 i member
        exact fits.2.1 i ((s.fiber_pins key v i).1.trans (same.trans eq))
  · rintro ⟨fits,same⟩
    have bounds := between w fits same
    refine ⟨fits.1, ?_, ?_, fits.2.2.2⟩
    · intro i pin
      exact bounds.1 i ((s.fiber_pins key v i).1.symm.trans pin)
    · intro i pin
      apply Bool.eq_false_iff.mpr
      intro hit
      rw [(s.fiber_pins key v i).2, bounds.2 i hit] at pin
      contradiction

theorem Summary.fiberSummary_closed {s : Summary k} (closed : s.Closed) (key : List (Fin k)) (v : Fin k → Bool)
    (legal : s.Accepts v) : (s.fiberSummary key v).Closed := by
  obtain ⟨low,high,_⟩ := s.keyBounds_exact closed key v legal
  refine ⟨closed.refl, closed.trans, ?_, ?_⟩
  · intro a b on path
    exact (s.fiber_pins key v b).1.trans (low.1.follow path ((s.fiber_pins key v a).1.symm.trans on))
  · intro a b off path
    rw [(s.fiber_pins key v b).2] at off
    rw [(s.fiber_pins key v a).2]
    rw [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro on
    rw [high.1.follow path on] at off
    contradiction

/-- An optimal fixed coordinate key for the requested rows within one admitted fiber. -/
def WitnessTransfer.fiberKey (table : WitnessTransfer k h) (s : Summary k) (oldKey : List (Fin k))
    (v : Fin k → Bool) (outputs : List (Fin h)) : List (Fin k) :=
  table.minimalKey (s.fiberSummary oldKey v) outputs

theorem WitnessTransfer.fiberKey_minimal (table : WitnessTransfer k h) (s : Summary k) (closed : s.Closed)
    (oldKey : List (Fin k)) (v : Fin k → Bool) (legal : s.Accepts v) (outputs : List (Fin h)) :
    let determines := fun key : List (Fin k) => ∀ a b, s.Accepts a → s.Accepts b →
      oldKey.map a = oldKey.map v → oldKey.map b = oldKey.map v →
      (∀ i ∈ key, a i = b i) → outputs.map (table.run a) = outputs.map (table.run b)
    determines (table.fiberKey s oldKey v outputs) ∧
      ∀ other, determines other → (table.fiberKey s oldKey v outputs).length ≤ other.length := by
  have optimal := table.minimalKey_exact (s.fiberSummary oldKey v) (s.fiberSummary_closed closed oldKey v legal) outputs
  refine ⟨?_, ?_⟩
  · intro a b goodA goodB pinsA pinsB agrees
    exact optimal.1 a b ((s.fiberSummary_exact closed oldKey v legal a).mpr ⟨goodA,pinsA⟩)
      ((s.fiberSummary_exact closed oldKey v legal b).mpr ⟨goodB,pinsB⟩) agrees
  · intro other enough
    apply optimal.2 other
    intro a b goodA goodB agrees
    obtain ⟨fitsA,pinsA⟩ := (s.fiberSummary_exact closed oldKey v legal a).mp goodA
    obtain ⟨fitsB,pinsB⟩ := (s.fiberSummary_exact closed oldKey v legal b).mp goodB
    exact enough a b fitsA fitsB pinsA pinsB agrees

end CVLab.HighLifeRowBlocks.Clause
