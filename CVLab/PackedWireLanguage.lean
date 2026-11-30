import CVLab.WireLanguage

namespace CVLab.BoundaryMachine

variable {n inputs : Nat} {Output Symbol : Type}

def packStateSet (states : List (Fin n)) : Nat :=
  states.foldr (fun s bits => 2 ^ s.val ||| bits) 0

theorem packStateSet_bit (states : List (Fin n)) (i : Nat) :
    (packStateSet states).testBit i = true ↔ ∃ s ∈ states, s.val = i := by
  induction states with
  | nil => simp [packStateSet]
  | cons s rest ih =>
    change ((2 ^ s.val) ||| packStateSet rest).testBit i = true ↔ ∃ t ∈ s :: rest, t.val = i
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, ih, List.mem_cons]
    constructor
    · rintro (rfl | ⟨t, present, val⟩)
      · exact ⟨s, Or.inl rfl, rfl⟩
      · exact ⟨t, Or.inr present, val⟩
    · rintro ⟨t, (rfl | present), val⟩
      · exact Or.inl val
      · exact Or.inr ⟨t, present, val⟩

theorem packStateSet_bound (states : List (Fin n)) : packStateSet states < 2 ^ n := by
  apply Nat.lt_pow_two_of_testBit
  intro i outside
  cases value : (packStateSet states).testBit i with
  | false => rfl
  | true =>
    obtain ⟨s, _, rfl⟩ := (packStateSet_bit states i).mp value
    exact False.elim ((Nat.not_lt_of_ge outside) s.isLt)

theorem packStateSet_zero_iff (states : List (Fin n)) : packStateSet states = 0 ↔ states = [] := by
  constructor
  · intro code
    cases states with
    | nil => rfl
    | cons head tail =>
      have bit := (packStateSet_bit (head :: tail) head.val).mpr ⟨head, by simp, rfl⟩
      simp [code] at bit
  · rintro rfl
    rfl

def unpackStateSet (n bits : Nat) : List (Fin n) :=
  (List.finRange n).filter fun state => bits.testBit state.val

theorem mem_unpackStateSet (states : List (Fin n)) (s : Fin n) :
    s ∈ unpackStateSet n (packStateSet states) ↔ s ∈ states := by
  simp only [unpackStateSet, List.mem_filter, mem_finRange, true_and, packStateSet_bit]
  exact ⟨fun ⟨t, present, equal⟩ => Fin.ext equal ▸ present, fun present => ⟨s, present, rfl⟩⟩

theorem packStateSet_eq_of_members {a b : List (Fin n)} (same : ∀ s, s ∈ a ↔ s ∈ b) :
    packStateSet a = packStateSet b := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [packStateSet_bit, same]

abbrev PackedObserverState (n : Nat) := Fin (2 ^ n + 1)

def observerInitial (n : Nat) : PackedObserverState n := ⟨2 ^ n, by omega⟩

def observerSubset (states : List (Fin n)) : PackedObserverState n :=
  ⟨packStateSet states, Nat.lt_succ_of_lt (packStateSet_bound states)⟩

private theorem subset_ne_initial (states : List (Fin n)) : (observerSubset states).val ≠ 2 ^ n :=
  Nat.ne_of_lt (packStateSet_bound states)

variable [DecidableEq Symbol]

@[nospecialize] def packedObserver (machine : BoundaryMachine (Fin n) (Fin inputs) Output)
    (signal : Fin n → Symbol) (starts : List (Fin n)) : BoundaryMachine (PackedObserverState n) Symbol Bool where
  advance symbol current := observerSubset (if current.val = 2 ^ n then
      starts.filter (fun s => decide (signal s = symbol))
    else machine.wireFollow signal (unpackStateSet n current.val) symbol)
  emit current := if current.val = 2 ^ n then !starts.isEmpty else current.val != 0

def encodeObserver (state : Option (List (Fin n))) : PackedObserverState n :=
  match state with
  | none => observerInitial n
  | some states => observerSubset states

def packedObserverEncoding (machine : BoundaryMachine (Fin n) (Fin inputs) Output)
    (signal : Fin n → Symbol) (starts : List (Fin n)) :
    (machine.wireRecognizer signal starts).Encoding (machine.packedObserver signal starts) where
  encode := encodeObserver
  emit_preserved current := by
    cases current with
    | none => simp [packedObserver, wireRecognizer, encodeObserver, observerInitial]
    | some states =>
      have guard := Nat.ne_of_lt (packStateSet_bound states)
      simp only [packedObserver, wireRecognizer, encodeObserver, observerSubset, guard, if_false, Option.getD_some]
      cases states with
      | nil => rfl
      | cons head tail =>
        have nonzero : packStateSet (head :: tail) ≠ 0 := fun zero =>
          List.noConfusion ((packStateSet_zero_iff (head :: tail)).mp zero)
        simp [nonzero]
  advance_preserved symbol current := by
    cases current with
    | none => simp [packedObserver, wireRecognizer, encodeObserver, observerInitial]
    | some states =>
      simp only [packedObserver, encodeObserver, subset_ne_initial, if_false, wireRecognizer]
      apply Fin.ext
      apply packStateSet_eq_of_members
      intro s
      simp only [observerSubset, machine.mem_wireFollow, mem_unpackStateSet]

theorem packedObserver_correct (machine : BoundaryMachine (Fin n) (Fin inputs) Output)
    (signal : Fin n → Symbol) (starts : List (Fin n)) (word : List Symbol) :
    let observer := machine.packedObserver signal starts
    observer.emit (observer.run (observerInitial n) word) = true ↔ machine.WireAllowed signal starts word := by
  let map := machine.packedObserverEncoding signal starts
  change (machine.packedObserver signal starts).emit ((machine.packedObserver signal starts).run (map.encode none) word) = true ↔ _
  rw [map.run_preserved, map.emit_preserved]
  exact machine.wireRecognizer_correct signal starts word

@[nospecialize] def bitObserver (machine : BoundaryMachine (Fin n) (Fin inputs) Output)
    (signal : Fin n → Symbol) (starts : List (Fin n)) : BoundaryMachine (PackedObserverState n) Symbol (Fin 2) where
  advance := (machine.packedObserver signal starts).advance
  emit state := if (machine.packedObserver signal starts).emit state then 1 else 0

theorem bitObserver_correct (machine : BoundaryMachine (Fin n) (Fin inputs) Output)
    (signal : Fin n → Symbol) (starts : List (Fin n)) (word : List Symbol) :
    let observer := machine.bitObserver signal starts
    observer.emit (observer.run (observerInitial n) word) = 1 ↔ machine.WireAllowed signal starts word := by
  have runs (s : PackedObserverState n) : (machine.bitObserver signal starts).run s word =
      (machine.packedObserver signal starts).run s word := by
    induction word generalizing s with
    | nil => rfl
    | cons a rest ih => exact ih _
  dsimp only
  rw [runs]
  have correct := machine.packedObserver_correct signal starts word
  change (machine.packedObserver signal starts).emit
    ((machine.packedObserver signal starts).run (observerInitial n) word) = true ↔ _ at correct
  rw [← correct]
  change (if (machine.packedObserver signal starts).emit
    ((machine.packedObserver signal starts).run (observerInitial n) word) then (1 : Fin 2) else 0) = 1 ↔ _
  split <;> simp_all

/-- A smallest deterministic recognizer for an input language, with a specified initial state. -/
structure MinimumRecognizer (language : List (Fin inputs) → Prop) (size : Nat) where
  machine : BoundaryMachine (Fin size) (Fin inputs) (Fin 2)
  start : Fin size
  accepts : ∀ word, machine.emit (machine.run start word) = 1 ↔ language word
  lower : ∀ {m}, ∀ (other : BoundaryMachine (Fin m) (Fin inputs) (Fin 2)) (initial : Fin m),
    (∀ word, other.emit (other.run initial word) = 1 ↔ language word) → size ≤ m

def MinimumRecognizer.transfer {left right : List (Fin inputs) → Prop} {size : Nat}
    (recognizer : MinimumRecognizer left size) (same : ∀ word, left word ↔ right word) : MinimumRecognizer right size where
  machine := recognizer.machine
  start := recognizer.start
  accepts word := (recognizer.accepts word).trans (same word)
  lower other start accepts := recognizer.lower other start (fun word => (accepts word).trans (same word).symm)

def minimumRecognizerOfReachable {size : Nat} {language : List (Fin inputs) → Prop}
    (source : BoundaryMachine (Fin n) (Fin inputs) (Fin 2)) (initial : Fin n)
    (states : List (Fin n)) (checked : source.reachableStates [initial] = states)
    (quotient : (source.restrictClosed states (source.reachable_list_closed _ _ checked)).FiniteBehavior size)
    (correct : ∀ word, source.emit (source.run initial word) = 1 ↔ language word) : MinimumRecognizer language size where
  machine := quotient.machine
  start := quotient.code (source.seedIndex [initial] states checked initial (by simp))
  accepts word := by
    rw [source.reachableBehavior_seed_trace [initial] states checked quotient initial (by simp) word]
    exact correct word
  lower other start same := by
    apply source.reachable_trace_lower_bound [initial] states checked quotient other (fun _ => start)
    intro seed present word
    rw [List.mem_singleton.mp present]
    apply (by decide : ∀ a b : Fin 2, (a = 1 ↔ b = 1) → a = b)
    exact (same word).trans (correct word).symm

theorem restrictClosed_wire_language (source : BoundaryMachine (Fin n) (Fin inputs) Output)
    (states : List (Fin n)) (closed : ∀ s ∈ states, ∀ u, source.advance u s ∈ states)
    (read : Output → Symbol) (word : List Symbol) :
    let restricted := source.restrictClosed states closed
    restricted.WireAllowed (read ∘ restricted.emit) (List.finRange states.length) word ↔
      source.WireAllowed (read ∘ source.emit) states word := by
  let embedding := source.restrictClosedEmbedding states closed
  have image : (List.finRange states.length).map embedding.encode = states := by
    apply List.ext_getElem
    · simp
    · intro i left right
      simp only [List.getElem_map, List.getElem_finRange]
      rfl
  have transfer := embedding.wireAllowed_image read (List.finRange states.length) word
  rw [image] at transfer
  exact transfer.symm

end CVLab.BoundaryMachine
