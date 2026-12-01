import CVLab.WeightedChoiceCode

namespace CVLab.LocalDfaCode

structure Machine (states alphabet : Nat) where
  next : Fin states → Fin alphabet → Fin states
  final : Fin states → Bool

variable {states alphabet : Nat}

abbrev Word (alphabet height : Nat) := Fin height → Fin alphabet

def Machine.accepts (machine : Machine states alphabet) :
    (height : Nat) → Fin states → Word alphabet height → Bool
  | 0, state, _ => machine.final state
  | height+1, state, word =>
    machine.accepts height (machine.next state (word 0)) (fun i => word i.succ)

def Machine.scan (machine : Machine states alphabet) (entry : Fin states) (segment : List (Fin alphabet)) :
    Fin states := segment.foldl machine.next entry

theorem Machine.scan_append (machine : Machine states alphabet) (entry : Fin states)
    (left right : List (Fin alphabet)) :
    machine.scan entry (left++right) = machine.scan (machine.scan entry left) right :=
  List.foldl_append

theorem Machine.accepts_ofFn (machine : Machine states alphabet) (height : Nat)
    (entry : Fin states) (word : Word alphabet height) :
    machine.accepts height entry word = machine.final (machine.scan entry (List.ofFn word)) := by
  induction height generalizing entry with
  | zero => rfl
  | succ height prior =>
    rw [List.ofFn_succ,Machine.accepts,prior]
    rfl

/-- Keep a count for every state. Each iteration shares the entire previous row. -/
def Machine.countRow (machine : Machine states alphabet) : Nat → Vector Nat states
  | 0 => Vector.ofFn (fun state => if machine.final state then 1 else 0)
  | height+1 =>
    let previous := machine.countRow height
    Vector.ofFn (fun state =>
      WeightedChoiceCode.total alphabet (fun tag => previous[(machine.next state tag).val]))

def Machine.count (machine : Machine states alphabet) (height : Nat) (state : Fin states) : Nat :=
  (machine.countRow height)[state.val]

theorem Machine.count_zero (machine : Machine states alphabet) (state : Fin states) :
    machine.count 0 state = if machine.final state then 1 else 0 := by
  simp [Machine.count,Machine.countRow]

theorem Machine.count_succ (machine : Machine states alphabet) (height : Nat) (state : Fin states) :
    machine.count (height+1) state =
      WeightedChoiceCode.total alphabet (fun tag => machine.count height (machine.next state tag)) := by
  simp [Machine.count,Machine.countRow]

abbrev Accepted (machine : Machine states alphabet) (height : Nat) (state : Fin states) :=
  {word : Word alphabet height // machine.accepts height state word = true}

private theorem head_tail (word : Word alphabet (height+1)) :
    Fin.cases (word 0) (fun j => word j.succ) = word := by
  funext j
  cases j using Fin.cases <;> simp

def Machine.encode (machine : Machine states alphabet) : (height : Nat) → (state : Fin states) →
    Accepted machine height state → Fin (machine.count height state)
  | 0, state, word =>
    ⟨0,by
      have finish : machine.final state = true := word.property
      rw [machine.count_zero,finish]
      decide⟩
  | height+1, state, word =>
    let weight := fun tag => machine.count height (machine.next state tag)
    let tail : Accepted machine height (machine.next state (word.val 0)) :=
      ⟨fun j => word.val j.succ,word.property⟩
    Fin.cast (machine.count_succ height state).symm
      (WeightedChoiceCode.encode weight (word.val 0) (machine.encode height _ tail))

def Machine.decode (machine : Machine states alphabet) : (height : Nat) → (state : Fin states) →
    Fin (machine.count height state) → Accepted machine height state
  | 0, state, code => ⟨Fin.elim0,by
    change machine.final state = true
    have pos := Nat.lt_of_lt_of_eq code.isLt (machine.count_zero state)
    cases status : machine.final state
    · simp [status] at pos
    · rfl⟩
  | height+1, state, code =>
    let weight := fun tag => machine.count height (machine.next state tag)
    let branch := WeightedChoiceCode.decode weight (Fin.cast (machine.count_succ height state) code)
    let tail := machine.decode height (machine.next state branch.1) branch.2
    ⟨Fin.cases branch.1 tail.val,by simpa only [Machine.accepts,Fin.cases_zero,Fin.cases_succ] using tail.property⟩

theorem Machine.decode_encode (machine : Machine states alphabet) (height : Nat)
    (state : Fin states) (word : Accepted machine height state) :
    machine.decode height state (machine.encode height state word) = word := by
  induction height generalizing state with
  | zero =>
    apply Subtype.ext
    funext i
    exact Fin.elim0 i
  | succ height prior =>
    let weight := fun tag => machine.count height (machine.next state tag)
    let tail : Accepted machine height (machine.next state (word.val 0)) :=
      ⟨fun j => word.val j.succ,word.property⟩
    have cast_back : (Fin.cast (machine.count_succ height state)
          (Fin.cast (machine.count_succ height state).symm
            (WeightedChoiceCode.encode weight (word.val 0) (machine.encode height _ tail)))) =
        WeightedChoiceCode.encode weight (word.val 0) (machine.encode height _ tail) := by
      apply Fin.ext
      rfl
    have choice := WeightedChoiceCode.decode_encode weight (word.val 0) (machine.encode height _ tail)
    have rec := prior (machine.next state (word.val 0)) tail
    let build (part : (tag : Fin alphabet) × Fin (weight tag)) : Word alphabet (height+1) :=
      Fin.cases part.1 (machine.decode height (machine.next state part.1) part.2).val
    apply Subtype.ext
    change build (WeightedChoiceCode.decode weight
      (Fin.cast (machine.count_succ height state) (Fin.cast (machine.count_succ height state).symm
        (WeightedChoiceCode.encode weight (word.val 0) (machine.encode height _ tail))))) = word.val
    rw [cast_back,choice]
    change Fin.cases (word.val 0) (machine.decode height _ (machine.encode height _ tail)).val = word.val
    rw [rec]
    exact head_tail _

theorem Machine.encode_decode (machine : Machine states alphabet) (height : Nat)
    (state : Fin states) (code : Fin (machine.count height state)) :
    machine.encode height state (machine.decode height state code) = code := by
  induction height generalizing state with
  | zero =>
    apply Fin.ext
    have pos := Nat.lt_of_lt_of_eq code.isLt (machine.count_zero state)
    cases status : machine.final state
    · simp [status] at pos
    · simp only [status,if_true] at pos
      change 0 = code.val
      omega
  | succ height prior =>
    let weight := fun tag => machine.count height (machine.next state tag)
    let branch := WeightedChoiceCode.decode weight (Fin.cast (machine.count_succ height state) code)
    change Fin.cast (machine.count_succ height state).symm
        (WeightedChoiceCode.encode weight branch.1
          (machine.encode height _ (machine.decode height _ branch.2))) = code
    rw [prior]
    apply Fin.ext
    change (WeightedChoiceCode.encode weight branch.1 branch.2).val = code.val
    exact congrArg Fin.val (WeightedChoiceCode.encode_decode weight (Fin.cast (machine.count_succ height state) code))

end CVLab.LocalDfaCode
