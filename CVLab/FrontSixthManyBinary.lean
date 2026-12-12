import CVLab.FrontSixthManyCore
import CVLab.FrontSixthSide

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.Binary

open FrontStream (span)
open Universal (compile RightZero locate restore)

variable {n z : Nat} {x : Fin (n+n) → Input}

/-- The original n inputs come first, followed by their complements. -/
abbrev first (i : Fin n) := Fin.castAdd n i
abbrev second (i : Fin n) := Fin.natAdd n i

def guard (i : Fin n) : Request (n+n) :=
  ⟨[.action,.action],false,60,
    .node .concat (.cons .here (.cons (.there .here) .nil)) (.ret .here),
    .cons (.var (first i)) (.cons (.var (second i)) .nil),17⟩

def requests (n : Nat) := (List.finRange n).map guard

theorem length (n : Nat) : (requests n).length = n := by
  rw [requests,List.length_map,List.length_finRange]

theorem guard_size (i : Fin n) :
    (guard i).graph.nodes = 1 ∧ (guard i).graph.edges = 2 := ⟨rfl,rfl⟩

theorem guard_iff (i : Fin n) (x : Fin (n+n) → Input) :
    (guard i).holds x ↔ span (x (first i)) + span (x (second i)) = 17 := by
  change span (x (first i) ++ x (second i)) = 17 ↔ _
  rw [span_append]

theorem guard_eval (i : Fin n) (w : Fin (n+n) → Nat) :
    (guard i).plan.eval w = w (first i) + w (second i) := by
  change ((Plan.unit (first i)).add (Plan.unit (second i))).eval w = _
  rw [Plan.eval_add,Plan.eval_unit,Plan.eval_unit]

theorem joint_iff (x : Fin (n+n) → Input) (z : Nat) :
    Joint (requests n) (fun _ => z) x ↔
      (∀ j, compile (x j) = z) ∧ ∀ i, span (x (first i)) + span (x (second i)) = 17 := by
  rw [Joint,and_congr_right_iff]
  intro _
  constructor
  · exact fun all i => (guard_iff i x).mp (all _ (List.mem_map.mpr ⟨i,mem_finRange _,rfl⟩))
  · intro sum r mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact (guard_iff i x).mpr (sum i)

def bits (x : Fin (n+n) → Input) (i : Fin n) : Bool := decide (span (x (first i)) = 9)

private theorem lower (len : locate z = 8) (ok : Joint (requests n) (fun _ => z) x)
    (j : Fin (n+n)) : 8 ≤ span (x j) := by
  have bound := Universal.locate_le (Dense.Layout.compile (x j))
  rw [Universal.forget_compile,ok.1 j,len,Universal.distance,Dense.Layout.compile_span] at bound
  exact bound

/-- The lower bound on each physical input leaves exactly one extra
    cell in each pair, even when all relative codes agree. -/
theorem extract (len : locate z = 8) (ok : Joint (requests n) (fun _ => z) x) (i : Fin n) :
    span (x (first i)) = 8 + (bits x i).toNat := by
  have sum := ((joint_iff x z).mp ok).2 i
  have a := lower len ok (first i)
  have b := lower len ok (second i)
  by_cases long : span (x (first i)) = 9
  · simp [bits,long]
  · simp [bits,long]
    omega

theorem complement (len : locate z = 8) (ok : Joint (requests n) (fun _ => z) x) (i : Fin n) :
    span (x (second i)) = 8 + (!bits x i).toNat := by
  have sum := ((joint_iff x z).mp ok).2 i
  rw [extract len ok i] at sum
  cases h : bits x i <;> rw [h] at sum <;> simp at sum ⊢ <;> omega

private def selected (b : Fin n → Bool) : Fin (n+n) → Bool :=
  Fin.addCases (motive := fun _ => Bool) b (fun i => !b i)

/-- Restore one word. Its padded version shares the whole original list.
    The choice of a version remains independent for each variable. -/
def assignment (z : Nat) (b : Fin n → Bool) : Fin (n+n) → Input :=
  let short := (restore z).replay
  let long : Input := ⟨false,1⟩ :: short
  fun j => if selected b j then long else short

theorem assignment_size (z : Nat) (b : Fin n → Bool) (j : Fin (n+n)) :
    (assignment z b j).length ≤ 10 := by
  have := (restore z).size
  simp only [assignment]
  split
  · exact Nat.succ_le_succ this
  · exact Nat.le_trans this (by decide)

private theorem replay_eq (z : Nat) : compile (restore z).replay = z := by
  refine Eq.trans ?_ (Universal.ordinal_restore z)
  rw [compile,Universal.exact]
  intro rule t q late code
  change (encode (restore z).replay).apply q late code = (restore z).apply q late code
  rw [apply_encode,Word.apply_replay]

private theorem prepend (zero : RightZero z) (a b : Input) (eq : compile b = z) :
    compile (a++b) = z :=
  (Universal.compile_append a b).trans ((congrArg (Universal.append (compile a)) eq).trans (zero _))

theorem assignment_compile (zero : RightZero z) (b : Fin n → Bool) (j : Fin (n+n)) :
    compile (assignment z b j) = z := by
  simp only [assignment]
  split
  · exact prepend zero [⟨false,1⟩] _ (replay_eq z)
  · exact replay_eq z

theorem assignment_width (len : locate z = 8) (b : Fin n → Bool) (i : Fin n) :
    span (assignment z b (first i)) = 8 + (b i).toNat ∧
    span (assignment z b (second i)) = 8 + (!b i).toNat := by
  have width : span (restore z).replay = 8 := (restore z).span.trans len
  have padded : span (⟨false,1⟩ :: (restore z).replay) = 9 := by
    change 1 + span (restore z).replay = 9
    rw [width]
  simp only [assignment,first,second,selected,Fin.addCases_left,Fin.addCases_right]
  cases b i <;> simp [width,padded]

theorem assignment_joint (zero : RightZero z) (len : locate z = 8) (b : Fin n → Bool) :
    Joint (requests n) (fun _ => z) (assignment z b) := by
  refine (joint_iff _ _).mpr ⟨assignment_compile zero b,fun i => ?_⟩
  rw [(assignment_width len b i).1,(assignment_width len b i).2]
  cases b i <;> rfl

theorem bits_assignment (len : locate z = 8) (b : Fin n → Bool) :
    bits (assignment z b) = b := by
  funext i
  rw [bits,(assignment_width len b i).1]
  cases b i <;> rfl

theorem realize (zero : RightZero z) (len : locate z = 8) (b : Fin n → Bool) :
    ∃ x, Joint (requests n) (fun _ => z) x ∧ ∀ i, span (x (first i)) = 8 + (b i).toNat :=
  ⟨assignment z b,assignment_joint zero len b,fun i => (assignment_width len b i).1⟩

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.Binary
