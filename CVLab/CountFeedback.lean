import CVLab.ControlledStrips

namespace CVLab

namespace BoundaryMachine

variable {State Input Output Signal : Type}

def recodeInput (machine : BoundaryMachine State Input Output) (decode : Signal → Input) :
    BoundaryMachine State Signal Output where
  emit := machine.emit
  advance signal := machine.advance (decode signal)

theorem recode_equivalent (machine : BoundaryMachine State Input Output) (decode : Signal → Input)
    (covers : ∀ input, ∃ signal, ∀ state, machine.advance (decode signal) state = machine.advance input state)
    (a b : State) : (machine.recodeInput decode).Equivalent a b ↔ machine.Equivalent a b := by
  constructor
  · apply machine.equivalent_of_invariant (machine.recodeInput decode).Equivalent
    · intro a b same
      exact same.now
    · intro input a b same
      obtain ⟨signal, effect⟩ := covers input
      rw [← effect a, ← effect b]
      exact same.after signal
  · apply (machine.recodeInput decode).equivalent_of_invariant machine.Equivalent
    · intro a b same
      exact same.now
    · intro signal a b same
      exact same.after (decode signal)

end BoundaryMachine

def exteriorSignature (h : Nat) (input : ExteriorColumn h) : List Nat :=
  (List.range h).map fun (y : Nat) => exteriorSignalAt h input (y : Int)

def ownEdgeColumn (w h : Nat) (state : InteriorBits w h) : ExteriorColumn h :=
  ⟨packBits (fun y => stripCell w h state ((w : Int) - 1, y)) 0 h, packBits_bound _ _⟩

theorem ownEdgeColumn_read (w h : Nat) (state : InteriorBits w h) (y : Int) :
    readExterior h (ownEdgeColumn w h state) y = stripCell w h state ((w : Int) - 1, y) := by
  by_cases within : 0 ≤ y ∧ y < h
  · have bound : y.toNat < h := (Int.toNat_lt within.1).mpr within.2
    simp only [readExterior, if_pos within, ownEdgeColumn, testBit_packBits, Nat.zero_le, Nat.zero_add, true_and,
      if_pos bound, Int.toNat_of_nonneg within.1]
  · have outside : ¬ inRect (0,0) w h ((w : Int) - 1, y) := by
      intro positioned
      apply within
      exact ⟨positioned.2.2.1, by simpa using positioned.2.2.2⟩
    simp only [readExterior, if_neg within, stripCell, if_neg outside]

theorem strip_emit_as_signature (w h : Nat) (state : InteriorBits w h) :
    stripSignal w h state = exteriorSignature h (ownEdgeColumn w h state) := by
  unfold stripSignal exteriorSignature
  apply congrArg (fun f => (List.range h).map f)
  funext y
  simp only [exteriorSignalAt, stripSignalAt, ownEdgeColumn_read]

def exteriorRepresentative (h : Nat) (signal : List Nat) : ExteriorColumn h :=
  ((List.finRange (2 ^ h)).find? fun input => exteriorSignature h input == signal).getD ⟨0, Nat.two_pow_pos _⟩

theorem representative_preserves_signature (h : Nat) (input : ExteriorColumn h) :
    exteriorSignature h (exteriorRepresentative h (exteriorSignature h input)) = exteriorSignature h input := by
  unfold exteriorRepresentative
  generalize result : (List.finRange (2 ^ h)).find? (fun raw => exteriorSignature h raw == exteriorSignature h input) = found
  cases found with
  | none =>
    exact False.elim (List.find?_eq_none.mp result input (mem_finRange input) (beq_self_eq_true _))
  | some output =>
    have checked := List.find?_some (p := fun raw => exteriorSignature h raw == exteriorSignature h input) result
    exact beq_iff_eq.mp checked

theorem advance_of_signature (rule : Rule) (w h : Nat) (a b : ExteriorColumn h)
    (same : exteriorSignature h a = exteriorSignature h b) (state : InteriorBits w h) :
    stripAdvance rule w h a state = stripAdvance rule w h b state := by
  apply stripAdvance_uses_exterior_counts rule w h a b ?_ state
  intro y low high
  have bound : y.toNat < h := (Int.toNat_lt low).mpr high
  have row := congrArg (fun (signal : List Nat) => signal[y.toNat]?) same
  simp only [exteriorSignature, List.getElem?_map, List.getElem?_range bound] at row
  have count : exteriorSignalAt h a (y.toNat : Int) = exteriorSignalAt h b (y.toNat : Int) := Option.some.inj row
  simpa only [Int.toNat_of_nonneg low] using count

def stripByCounts (rule : Rule) (w h : Nat) : BoundaryMachine (InteriorBits w h) (List Nat) (List Nat) :=
  (controlledStrip rule w h).recodeInput (exteriorRepresentative h)

theorem stripByCounts_advance (rule : Rule) (w h : Nat) (state : InteriorBits w h) (input : ExteriorColumn h) :
    (stripByCounts rule w h).advance (exteriorSignature h input) state = stripAdvance rule w h input state :=
  advance_of_signature rule w h _ input (representative_preserves_signature h input) state

theorem count_feedback_matches_explicit_column (rule : Rule) (w w' h : Nat)
    (region : InteriorBits w h) (neighbor : InteriorBits w' h) :
    (stripByCounts rule w h).advance (stripSignal w' h neighbor) region =
      stripAdvance rule w h (ownEdgeColumn w' h neighbor) region := by
  rw [strip_emit_as_signature, stripByCounts_advance]

theorem stripBehavior_raw_or_counts (rule : Rule) (w h : Nat) (a b : InteriorBits w h) :
    (stripByCounts rule w h).Equivalent a b ↔ (controlledStrip rule w h).Equivalent a b :=
  (controlledStrip rule w h).recode_equivalent (exteriorRepresentative h)
    (fun input => ⟨exteriorSignature h input, fun state => stripByCounts_advance rule w h state input⟩) a b

end CVLab
