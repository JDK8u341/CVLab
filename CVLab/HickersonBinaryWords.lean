import CVLab.HickersonWordFaithful

namespace CVLab.Hickerson.BinaryWords

/-- From F0 both paths traverse D1- and I1-, and return to F0 via
    either F1,G1 or H1,H2. -/
private def circuit : Bool → List Label
  | false => [21,51,32,38,30]
  | true => [21,51,44,46,30]

private def finish : List Bool → List Label
  | [] => [36,11]
  | b :: bs => circuit b ++ finish bs

private theorem finish_legal (bits : List Bool) : TailLegal 30 (finish bits) := by
  induction bits with
  | nil => exact ⟨by decide,by decide,by change finishes 11 = true; decide⟩
  | cons b bs ih =>
    cases b <;> exact ⟨by decide,by decide,by decide,by decide,by decide,ih⟩

private theorem finish_length (bits : List Bool) : (finish bits).length = 5*bits.length+2 := by
  induction bits with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [finish,circuit,ih] <;> omega

private theorem finish_inj (a b : List Bool) (same : finish a = finish b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y ys => cases y <;> simp (config := { decide := true }) [finish,circuit] at same
  | cons x xs ih =>
    cases b with
    | nil => cases x <;> simp (config := { decide := true }) [finish,circuit] at same
    | cons y ys =>
      cases x <;> cases y <;> simp (config := { decide := true }) [finish,circuit] at same
      all_goals exact congrArg (_ :: ·) (ih ys same)

private def digits (n : Nat) (w : Fin (2^n)) : List Bool :=
  (List.finRange n).map fun i => w.val.testBit i.val

def tail (n : Nat) (w : Fin (2^n)) : List Label := 24 :: 30 :: finish (digits n w)

/-- Completed word, beginning with A0,E0,F0 and ending with G0,B2-. -/
def word (n : Nat) (w : Fin (2^n)) : List Label := 0 :: tail n w

theorem word_legal (n : Nat) (w : Fin (2^n)) : Legal 0 (tail n w) :=
  ⟨by decide,by decide,by decide,finish_legal _⟩

theorem word_length (n : Nat) (w : Fin (2^n)) : (word n w).length = 5*n+5 := by
  simp [word,tail,finish_length,digits]

theorem word_inj (n : Nat) (a b : Fin (2^n)) (same : word n a = word n b) : a = b := by
  simp only [word,tail,List.cons.injEq,true_and] at same
  have bits := List.map_inj_left.mp (finish_inj _ _ same)
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < n
  · exact bits ⟨i,h⟩ (mem_finRange ⟨i,h⟩)
  · have fits := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt h)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.isLt fits),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.isLt fits)]

def plane (origin : Point) (n : Nat) (w : Fin (2^n)) := alphabet.render origin (word n w)

theorem plane_inj (origin : Point) (n : Nat) (a b : Fin (2^n)) (same : plane origin n a = plane origin n b) :
    a = b :=
  word_inj n a b (render_injective 0 0 _ _ (word_legal n a) (word_legal n b) origin same)

end CVLab.Hickerson.BinaryWords
