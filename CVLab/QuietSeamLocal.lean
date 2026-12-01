import CVLab.FrontierExterior
import CVLab.ColumnSeamLanes

namespace CVLab.CausalColumnSeam.QuietProbe

abbrev Row := Fin 8

def reads (row : Row) (x : Int) : Bool :=
  if 1 ≤ x ∧ x ≤ 3 then row.val.testBit (x-1).toNat else false

private def onColumn (a b c : Row) (x : Int) : Nat :=
  tripleCount (reads a x) (reads b x) (reads c x)

/-- The response in the first exterior column, for one supplied seam count. -/
def active (high : Bool) (a b c : Row) (x : Int) (offered : Nat) : Bool :=
  probeRule high (reads b x) (offered + onColumn a b c (x-1) +
    (bit (reads a x) + bit (reads c x)) + onColumn a b c (x+1))

def quiet (high : Bool) (a b c : Row) : Bool :=
  !active high a b c 2 0 && !active high a b c 3 0 && !active high a b c 4 0

def accepts (high : Bool) (a b c : Row) (count : Nat) : Bool :=
  quiet high a b c && active high a b c 1 count

theorem active_reverse (high : Bool) (a b c : Row) (x : Int) (n : Nat) :
    active high c b a x n = active high a b c x n := by
  unfold active onColumn tripleCount
  congr 1
  omega

theorem accepts_reverse (high : Bool) (a b c : Row) (count : Nat) :
    accepts high c b a count = accepts high a b c count := by
  simp only [accepts,quiet,active_reverse high a b c]

def exterior (rows : Int → Row) : Config := fun p => reads (rows p.2) (p.1+1)

private theorem seed_read (line : Int → Bool) (rows : Int → Row) (x y : Int) :
    ContiguousSeam.paste line (fun _ => false) (exterior rows) (x,y) =
      if x = 0 then line y else reads (rows y) x := by
  by_cases atZero : x = 0
  · simp [ContiguousSeam.paste,atZero]
  · by_cases before : x < 0
    · simp [ContiguousSeam.paste,before,atZero,reads,show ¬ (1 ≤ x ∧ x ≤ 3) by omega]
    · have after : 0 < x := by omega
      simp [ContiguousSeam.paste,atZero,before,after,exterior]

theorem first_active (high : Bool) (line : Int → Bool) (rows : Int → Row) (y : Int) :
    step (probeRule high) (ContiguousSeam.paste line (fun _ => false) (exterior rows)) (1,y) =
      active high (rows (y-1)) (rows y) (rows (y+1)) 1 (verticalCount line y) := by
  rw [step_three_columns]
  have zeroBit (r : Row) : reads r 0 = false := by simp [reads]
  simp [seed_read,active,onColumn,verticalCount,sideCount,tripleCount,zeroBit,bit]

theorem first_quiet (high : Bool) (line : Int → Bool) (rows : Int → Row) (x y : Int)
    (ahead : 2 ≤ x) (clear : quiet high (rows (y-1)) (rows y) (rows (y+1)) = true) :
    step (probeRule high) (ContiguousSeam.paste line (fun _ => false) (exterior rows)) (x,y) = false := by
  rw [step_three_columns]
  have ends : x-1 ≠ 0 ∧ x ≠ 0 ∧ x+1 ≠ 0 := ⟨by omega,by omega,by omega⟩
  simp only [seed_read,if_neg ends.1,if_neg ends.2.1,if_neg ends.2.2,verticalCount,sideCount]
  have normal : active high (rows (y-1)) (rows y) (rows (y+1)) x 0 =
      probeRule high (reads (rows y) x)
        (onColumn (rows (y-1)) (rows y) (rows (y+1)) (x-1) +
          (bit (reads (rows (y-1)) x)+bit (reads (rows (y+1)) x)) +
          onColumn (rows (y-1)) (rows y) (rows (y+1)) (x+1)) := by
    simp only [active,Nat.zero_add]
  change probeRule high (reads (rows y) x)
    (onColumn (rows (y-1)) (rows y) (rows (y+1)) (x-1) +
      (bit (reads (rows (y-1)) x)+bit (reads (rows (y+1)) x)) +
      onColumn (rows (y-1)) (rows y) (rows (y+1)) (x+1)) = false
  rw [← normal]
  have eq := Bool.and_eq_true_iff.mp clear
  have two := (Bool.and_eq_true_iff.mp eq.1).1
  have three := (Bool.and_eq_true_iff.mp eq.1).2
  have four := eq.2
  by_cases past : 4 < x
  · have ex0 : ¬(1 ≤ x ∧ x ≤ 3) := by omega
    have ex1 : ¬(1 ≤ x-1 ∧ x-1 ≤ 3) := by omega
    have ex2 : ¬(1 ≤ x+1 ∧ x+1 ≤ 3) := by omega
    simp only [active,onColumn,reads,if_neg ex0,if_neg ex1,if_neg ex2,bit,tripleCount,if_false]
    cases high <;> rfl
  · have xSmall : x = 2 ∨ x = 3 ∨ x = 4 := by omega
    rcases xSmall with rfl | rfl | rfl
    · exact by simpa only [Bool.not_eq_true'] using two
    · exact by simpa only [Bool.not_eq_true'] using three
    · exact by simpa only [Bool.not_eq_true'] using four

end CVLab.CausalColumnSeam.QuietProbe
