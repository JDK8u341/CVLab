import CVLab.FrontSixthAdaptive
import CVLab.FrontSixthChecklist

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Blind.Tree

open FrontFifth.History (phaseOf)
open Dense (Question checklist)

/-- Stop as soon as one of the predicates fails. Later queries are never
    made after a mismatch. -/
def scan (age : ι → Nat) (late : ∀ i, 60 ≤ age i)
    (test : ∀ i, Answer (age i) → Bool) : List ι → Tree Bool
  | [] => .done true
  | i :: xs => .ask (age i) (late i) fun result =>
      if test i result then scan age late test xs else .done false

theorem scan_spec (age : ι → Nat) (late : ∀ i, 60 ≤ age i)
    (test : ∀ i, Answer (age i) → Bool) (xs : List ι) (w : Word) :
    let result := (scan age late test xs).run w
    (result.1 = true ↔ ∀ i ∈ xs, test i (answer w (age i) (late i)) = true) ∧
      result.2.length ≤ xs.length := by
  dsimp only
  induction xs with
  | nil => simp [scan,run]
  | cons i xs ih =>
    rw [scan,run]
    split
    · rename_i good
      simp only [List.length_cons,Nat.succ_le_succ_iff,List.forall_mem_cons,good,true_and]
      exact ih
    · rename_i bad
      simp [run,bad]

def pulseAge (b : Nat) := 61+4*b

theorem pulseLate (b : Nat) : 60 ≤ pulseAge b := by unfold pulseAge; omega

/-- Each branch reads only the sixth Life bit at offset zero.
    The same empty exterior is used for every choice of input and age. -/
def darkAt (b : Nat) (response : Answer (pulseAge b)) : Bool :=
  let q := BlockProgram.prepare (t := pulseAge b) (Compiled.prepare false (phaseOf (pulseAge b)))
  let blank := fun _ : Int => false
  !(response false q blank blank 0).2

def sweep (width : Nat) (_ok : 8 ≤ width) : Tree Bool :=
  scan pulseAge pulseLate darkAt (List.range ((width-111)/8))

theorem sweep_length (ok : 8 ≤ width) (w : Word) :
    ((sweep width ok).run w).2.length ≤ (width-111)/8 := by
  simpa only [sweep,List.length_range] using
    (scan_spec pulseAge pulseLate darkAt (List.range ((width-111)/8)) w).2

theorem sweep_detects (ok : 8 ≤ width) : (sweep width ok).Detects width ok := by
  intro b room eq
  let xs := List.range ((width-111)/8)
  let d := dead width ok
  have yes : ((sweep width ok).run d).1 = true := by
    apply (scan_spec pulseAge pulseLate darkAt xs d).1.mpr
    intro i _
    simp only [darkAt,answer,d,pulseAge,dead_bit,Bool.not_false]
  rw [eq] at yes
  have same := (scan_spec pulseAge pulseLate darkAt xs (pulse b width room)).1.mp yes
    b (List.mem_range.mpr (by omega))
  simp only [darkAt,answer,pulseAge,pulse_bit,Bool.not_true] at same
  contradiction

/-- Exact worst-case number of age queries for the promise problem,
    even against adaptive trees that receive the complete age action. -/
theorem optimal (width : Nat) (ok : 8 ≤ width) (n : Nat) :
    (∃ tree : Tree Bool, tree.Detects width ok ∧
      ∀ w : Word, w.width = width → (tree.run w).2.length ≤ n) ↔ (width-111)/8 ≤ n := by
  constructor
  · rintro ⟨tree,adequate,bound⟩
    exact Nat.le_trans (tree.lower adequate) (bound _ rfl)
  · intro room
    exact ⟨sweep width ok,sweep_detects ok,fun w _ => Nat.le_trans (sweep_length ok w) room⟩

private def equalCell (ref : Word) (p : Question) (response : Answer p.age) : Bool :=
  decide (p.check ref = p.line.select
    (response p.rule p.program (p.prior.representative p.age) (fun _ => true) p.offset))

/-- Recognition against any given representative uses a single bit per
    call. The promised-family sweep is smaller but has a weaker contract. -/
def compareTo (ref : Word) : Tree Bool :=
  scan Question.age Question.late (equalCell ref) (checklist ref.width)

theorem compareTo_spec (ref w : Word) (len : ref.width = w.width) :
    ((compareTo ref).run w).1 = true ↔ ref.Eqv w := by
  rw [compareTo,(scan_spec _ _ _ _ _).1,← Dense.checklist_iff ref w len]
  simp only [equalCell,answer,decide_eq_true_eq,Question.check_eq,Question.value_decode]

theorem compareTo_length (ref w : Word) (pos : 0 < ref.width) :
    ((compareTo ref).run w).2.length ≤ ref.width+5+12*((ref.width-111)/8+1) :=
  Nat.le_trans (scan_spec Question.age Question.late (equalCell ref) (checklist ref.width) w).2
    (Nat.le_of_eq (Dense.checklist_length pos))

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Blind.Tree
