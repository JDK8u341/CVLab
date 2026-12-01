import CVLab.MovingBandSeamProfiles

namespace CVLab.CausalColumnSeam.ExteriorCut.MovingBand

/-- At least two contributing columns must still be active. -/
def birthTestLength (distance : Nat) : Nat := 2*distance-1

private theorem no_birth_of_small (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (n : Nat) (small : n ≤ 2) : rule false n = false := by
  have few : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases supported with rfl|rfl <;> rcases few with rfl|rfl|rfl <;> decide

theorem late_contributions_no_birth (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b : MovingBand width) (cut : Int)
    (qa : a.PermanentlyQuiet rule cut) (qb : b.PermanentlyQuiet rule cut)
    (t x : Nat) (after : birthTestLength (width-x) ≤ t) :
    rule false ((a.run rule t).contribution (cut-1) x +
      (b.run rule t).contribution (cut+1) x) = false := by
  have side (band : MovingBand width) (quiet : band.PermanentlyQuiet rule cut) (y : Int)
      (low : cut-1 ≤ y) (high : y ≤ cut+1) (col : Nat) (east : x < col) :
      (band.run rule t).read col y = false := by
    by_cases outside : width < col
    · exact dif_neg (by omega)
    · have budget : 2*(width-col)+1 ≤ t := by
        unfold birthTestLength at after
        omega
      exact quiet_rows_of_prefix rule supported band t cut (fun j _ => quiet j) t (Nat.le_refl _)
        col 1 budget y low high
  unfold contribution
  simp only [side a qa (cut-1) (by omega) (by omega) (x+1) (by omega),
    side a qa (cut-1) (by omega) (by omega) (x+2) (by omega),
    side b qb (cut+1) (by omega) (by omega) (x+1) (by omega),
    side b qb (cut+1) (by omega) (by omega) (x+2) (by omega)]
  apply no_birth_of_small rule supported
  generalize (a.run rule t).read x (cut-1) = lower
  generalize (b.run rule t).read x (cut+1) = upper
  cases lower <;> cases upper <;> decide

theorem checkPair_iff_shorter (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b : MovingBand width) (cut : Int) :
    checkPair rule cut a b = true ↔
      a.checkSeparator rule cut = true ∧ b.checkSeparator rule cut = true ∧
        ∀ (x : Fin (width+1)) t, t < birthTestLength (width-x.val) →
          rule false ((a.run rule t).contribution (cut-1) x.val +
            (b.run rule t).contribution (cut+1) x.val) = false := by
  rw [checkPair_iff_contributions rule supported]
  constructor
  · rintro ⟨qa,qb,checked⟩
    exact ⟨qa,qb,fun x t early => checked t (by unfold separatorHorizon birthTestLength at *; omega) x⟩
  · rintro ⟨qa,qb,checked⟩
    refine ⟨qa,qb,fun t _ x => ?_⟩
    by_cases early : t < birthTestLength (width-x.val)
    · exact checked x t early
    · exact late_contributions_no_birth rule supported a b cut
        ((checkSeparator_exact rule supported a cut).mp qa)
        ((checkSeparator_exact rule supported b cut).mp qb) t x.val (by omega)

private theorem sum_append_nat (a b : List Nat) : (a++b).sum = a.sum+b.sum := by
  induction a with
  | nil => simp
  | cons a rest prior => simp [prior,Nat.add_assoc]

def birthTestEntries (width : Nat) : Nat :=
  ((List.range (width+1)).map birthTestLength).sum

theorem birthTestEntries_exact (width : Nat) : birthTestEntries width = width*width := by
  unfold birthTestEntries birthTestLength
  induction width with
  | zero => rfl
  | succ width prior =>
    rw [List.range_succ,List.map_append,sum_append_nat,prior]
    simp [Nat.succ_mul,Nat.mul_succ,Nat.two_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    omega

end CVLab.CausalColumnSeam.ExteriorCut.MovingBand
