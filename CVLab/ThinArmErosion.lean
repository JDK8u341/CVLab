import CVLab.ContextualBehavior
import CVLab.Dynamics
import CVLab.InteractionExamples

namespace CVLab

def livePrefixLength : List Bool → Nat
  | true :: rest => livePrefixLength rest + 1
  | _ => 0

/-- Beyond the root, a cell survives precisely when it and both arm neighbors are alive. -/
def erodeArmTail (root : Bool) : List Bool → List Bool
  | [] => []
  | current :: rest => (root && current && rest.headD false) :: erodeArmTail current rest

theorem livePrefixLength_erode (root : Bool) (tail : List Bool) :
    livePrefixLength (erodeArmTail root tail) = if root then livePrefixLength tail - 1 else 0 := by
  induction tail generalizing root with
  | nil => cases root <;> rfl
  | cons first rest ih =>
    cases root with
    | false => rfl
    | true =>
      cases first with
      | false => rfl
      | true =>
        cases rest with
        | nil => rfl
        | cons next suffix =>
          cases next with
          | false => rfl
          | true =>
            change livePrefixLength (erodeArmTail true (true :: suffix)) + 1 =
              (livePrefixLength (true :: suffix) + 1) - 1
            rw [ih true]
            simp [livePrefixLength]

theorem livePrefixLength_bounded (tail : List Bool) : livePrefixLength tail ≤ tail.length := by
  induction tail with
  | nil => exact Nat.le_refl _
  | cons current rest ih =>
    cases current with
    | false => exact Nat.zero_le _
    | true => exact Nat.succ_le_succ ih

theorem livePrefixLength_first (tail : List Bool) : decide (0 < livePrefixLength tail) = tail.headD false := by
  cases tail with
  | nil => rfl
  | cons head rest =>
    cases head with
    | false => rfl
    | true => exact decide_eq_true (Nat.succ_pos _)

private def retainArmTail (root : Bool) (length : Nat) : Nat := if root then length else min length 1

def thinArmState (state : Bool × List Bool) : Bool × Nat :=
  (state.1, retainArmTail state.1 (livePrefixLength state.2))

def thinArmMachine {Input : Type} (updateRoot : Input → Bool → Bool → Bool) :
    BoundaryMachine (Bool × List Bool) Input Bool where
  emit := Prod.fst
  advance input state := (updateRoot input state.1 (state.2.headD false), erodeArmTail state.1 state.2)

def thinArmSummary {Input : Type} (updateRoot : Input → Bool → Bool → Bool) :
    BoundaryMachine (Bool × Nat) Input Bool where
  emit := Prod.fst
  advance input state :=
    let next := updateRoot input state.1 (decide (0 < state.2))
    let remains := if state.1 then state.2 - 1 else 0
    (next, retainArmTail next remains)

/-- Arbitrarily long tails can be compressed before feedback gluing,
for any root update that only reads the adjacent arm cell. -/
def thinArmEncoding {Input : Type} (updateRoot : Input → Bool → Bool → Bool) :
    (thinArmMachine updateRoot).Encoding (thinArmSummary updateRoot) where
  encode := thinArmState
  emit_preserved _ := rfl
  advance_preserved input := by
    rintro ⟨root,tail⟩
    let length := livePrefixLength tail
    have first : decide (0 < retainArmTail root length) = tail.headD false := by
      rw [← livePrefixLength_first tail]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      cases root <;> simp [retainArmTail, length] <;> omega
    let next := updateRoot input root (tail.headD false)
    change (updateRoot input root (decide (0 < retainArmTail root length)),
      retainArmTail (updateRoot input root (decide (0 < retainArmTail root length)))
        (if root then retainArmTail root length - 1 else 0)) =
      (next, retainArmTail next (livePrefixLength (erodeArmTail root tail)))
    rw [first, livePrefixLength_erode]
    cases root <;> rfl

def thinRootUpdate (rule : Rule) (drive : Fin 3) (alive adjacent : Bool) : Bool :=
  rule alive (drive.val + if adjacent then 1 else 0)

private theorem thinRoot_forcedOne (rule : Rule) (supported : rule = life ∨ rule = highLife) (root adjacent : Bool) :
    thinRootUpdate rule 1 root adjacent = (root && adjacent) := by
  rcases supported with rfl | rfl <;> cases root <;> cases adjacent <;> decide

private theorem thinRoot_deadTakesTwo (rule : Rule) (supported : rule = life ∨ rule = highLife) (adjacent : Bool) :
    thinRootUpdate rule 2 false adjacent = adjacent := by
  rcases supported with rfl | rfl <;> cases adjacent <;> decide

private theorem thinArm_deadRun (rule : Rule) (supported : rule = life ∨ rule = highLife) (steps : Nat) :
    (thinArmSummary (thinRootUpdate rule)).run (false,0) (List.replicate steps 1) = (false,0) := by
  induction steps with
  | zero => rfl
  | succ n ih =>
    change (thinArmSummary (thinRootUpdate rule)).run
      (thinRootUpdate rule 1 false false,retainArmTail (thinRootUpdate rule 1 false false) 0)
      (List.replicate n 1) = _
    rw [thinRoot_forcedOne _ supported]
    exact ih

theorem thinArm_countdown (rule : Rule) (supported : rule = life ∨ rule = highLife) (length steps : Nat) :
    (thinArmSummary (thinRootUpdate rule)).emit
      ((thinArmSummary (thinRootUpdate rule)).run (true,length) (List.replicate steps 1)) =
      decide (steps ≤ length) := by
  induction steps generalizing length with
  | zero => simp [thinArmSummary, BoundaryMachine.run]
  | succ n ih =>
    change (thinArmSummary (thinRootUpdate rule)).emit
      ((thinArmSummary (thinRootUpdate rule)).run
        (thinRootUpdate rule 1 true (decide (0 < length)),
          retainArmTail (thinRootUpdate rule 1 true (decide (0 < length))) (length - 1))
        (List.replicate n 1)) = _
    rw [thinRoot_forcedOne _ supported]
    cases length with
    | zero =>
      change (thinArmSummary (thinRootUpdate rule)).emit
        ((thinArmSummary (thinRootUpdate rule)).run (false,0) (List.replicate n 1)) = _
      rw [thinArm_deadRun rule supported]
      simp [thinArmSummary]
    | succ length =>
      have positive : 0 < length + 1 := Nat.succ_pos _
      simp only [Bool.true_and, decide_eq_true positive, retainArmTail, if_true, Nat.add_sub_cancel]
      simpa only [Nat.succ_le_succ_iff] using ih length

private theorem thinArm_encodedEquivalent (rule : Rule) (a b : Bool × List Bool)
    (same : (thinArmMachine (thinRootUpdate rule)).Equivalent a b) :
    (thinArmSummary (thinRootUpdate rule)).Equivalent (thinArmState a) (thinArmState b) := by
  intro commands
  let enc := thinArmEncoding (thinRootUpdate rule)
  change (thinArmSummary (thinRootUpdate rule)).emit ((thinArmSummary (thinRootUpdate rule)).run (enc.encode a) commands) =
    (thinArmSummary (thinRootUpdate rule)).emit ((thinArmSummary (thinRootUpdate rule)).run (enc.encode b) commands)
  rw [enc.run_preserved, enc.run_preserved, enc.emit_preserved, enc.emit_preserved]
  exact same commands

/-- Counts 1 and 2 distinguish all the normalized states of a freely driven thin arm. -/
theorem thinArm_state_exact (rule : Rule) (supported : rule = life ∨ rule = highLife) (a b : Bool × List Bool) :
    (thinArmMachine (thinRootUpdate rule)).Equivalent a b ↔ thinArmState a = thinArmState b := by
  refine ⟨?_, (thinArmEncoding (thinRootUpdate rule)).equal_implies⟩
  intro same
  have related := thinArm_encodedEquivalent rule a b same
  obtain ⟨root,tail⟩ := a
  obtain ⟨other,tailOther⟩ := b
  have eqRoot : root = other := same []
  subst other
  cases root with
  | false =>
    have read := related [2]
    change thinRootUpdate rule 2 false (decide (0 < min (livePrefixLength tail) 1)) =
      thinRootUpdate rule 2 false (decide (0 < min (livePrefixLength tailOther) 1)) at read
    rw [thinRoot_deadTakesTwo _ supported, thinRoot_deadTakesTwo _ supported] at read
    apply Prod.ext
    · rfl
    · change min (livePrefixLength tail) 1 = min (livePrefixLength tailOther) 1
      have positivity := Bool.eq_iff_iff.mp read
      simp only [decide_eq_true_eq] at positivity
      omega
  | true =>
    let left := livePrefixLength tail
    let right := livePrefixLength tailOther
    have read (steps : Nat) : (steps ≤ left) ↔ (steps ≤ right) := by
      have observation := related (List.replicate steps 1)
      change (thinArmSummary (thinRootUpdate rule)).emit
          ((thinArmSummary (thinRootUpdate rule)).run (true,left) (List.replicate steps 1)) =
        (thinArmSummary (thinRootUpdate rule)).emit
          ((thinArmSummary (thinRootUpdate rule)).run (true,right) (List.replicate steps 1)) at observation
      rw [thinArm_countdown _ supported, thinArm_countdown _ supported] at observation
      simpa only [decide_eq_true_eq] using Bool.eq_iff_iff.mp observation
    have equal := Nat.le_antisymm ((read left).mp (Nat.le_refl _)) ((read right).mpr (Nat.le_refl _))
    exact Prod.ext rfl equal

abbrev ThinArmAt (tailCells : Nat) := {state : Bool × List Bool // state.2.length = tailCells}

def thinArmFixedCode {tailCells : Nat} (state : ThinArmAt tailCells) : Fin (tailCells + 3) :=
  ⟨if state.val.1 then 2 + livePrefixLength state.val.2 else min (livePrefixLength state.val.2) 1, by
    have bound := livePrefixLength_bounded state.val.2
    rw [state.property] at bound
    split <;> omega⟩

theorem thinArmFixedCode_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {tailCells : Nat} (a b : ThinArmAt tailCells) :
    (thinArmMachine (thinRootUpdate rule)).Equivalent a.val b.val ↔ thinArmFixedCode a = thinArmFixedCode b := by
  rw [thinArm_state_exact rule supported]
  rcases a with ⟨⟨ar,tailA⟩,ha⟩
  rcases b with ⟨⟨br,tailB⟩,hb⟩
  cases ar <;> cases br <;> simp [thinArmFixedCode, thinArmState, retainArmTail, Fin.ext_iff] <;> omega

private theorem livePrefix_padding (alive dead : Nat) :
    livePrefixLength (List.replicate alive true ++ List.replicate dead false) = alive := by
  induction alive with
  | zero =>
    cases dead <;> simp [List.replicate_succ, livePrefixLength]
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, livePrefixLength, ih]

theorem thinArmFixedCode_surjective {tailCells : Nat} (hasTail : 0 < tailCells) (code : Fin (tailCells + 3)) :
    ∃ state : ThinArmAt tailCells, thinArmFixedCode state = code := by
  by_cases zero : code.val = 0
  · refine ⟨⟨(false,List.replicate tailCells false),by simp⟩,Fin.ext ?_⟩
    have run : livePrefixLength (List.replicate tailCells false) = 0 := by
      simpa using livePrefix_padding 0 tailCells
    change min (livePrefixLength (List.replicate tailCells false)) 1 = code.val
    rw [run, zero]
    rfl
  · by_cases one : code.val = 1
    · refine ⟨⟨(false,true :: List.replicate (tailCells - 1) false),by simp; omega⟩,Fin.ext ?_⟩
      change min (livePrefixLength (true :: List.replicate (tailCells - 1) false)) 1 = code.val
      rw [one]
      simp [livePrefixLength]
    · let n := code.val - 2
      have nFits : n ≤ tailCells := by have := code.isLt; dsimp [n]; omega
      refine ⟨⟨(true,List.replicate n true ++ List.replicate (tailCells - n) false),by simp; omega⟩,Fin.ext ?_⟩
      change 2 + livePrefixLength (List.replicate n true ++ List.replicate (tailCells - n) false) = code.val
      rw [livePrefix_padding]
      dsimp [n]
      omega

/-- An arm with one root and a nonempty tail has exactly two more classes than cells
under arbitrary external neighbor counts between zero and two. -/
theorem thinArmFixedCode_minimum (rule : Rule) (supported : rule = life ∨ rule = highLife) {tailCells : Nat}
    (hasTail : 0 < tailCells) (encode : ThinArmAt tailCells → Fin classes)
    (preserves : ∀ a b, encode a = encode b → (thinArmMachine (thinRootUpdate rule)).Equivalent a.val b.val) :
    tailCells + 3 ≤ classes := by
  let rep (c : Fin (tailCells + 3)) := (thinArmFixedCode_surjective hasTail c).choose
  have decode (c : Fin (tailCells + 3)) : thinArmFixedCode (rep c) = c :=
    (thinArmFixedCode_surjective hasTail c).choose_spec
  let indexes := (List.finRange (tailCells + 3)).map (encode ∘ rep)
  have distinct : indexes.Nodup := by
    apply List.pairwise_map.mpr
    refine (finRange_distinct _).imp (fun different same => different ?_)
    have equal := (thinArmFixedCode_exact rule supported _ _).mp (preserves _ _ same)
    rw [decode, decode] at equal
    exact equal
  have bound := nodup_length_of_subset indexes (List.finRange classes) distinct (fun i _ => mem_finRange i)
  simpa only [indexes, List.length_map, List.length_finRange] using bound

end CVLab
