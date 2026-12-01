import CVLab.ContractingPatch
import CVLab.QuietSeamPlanarBank
import CVLab.QuietColumnCut
import CVLab.Stack

namespace CVLab.CausalColumnSeam.ExteriorCut

abbrev Row (width : Nat) := Fin (2^width)

def initialBit (seam : Bool) (row : Row width) : Nat → Bool
  | 0 => seam
  | x+1 => row.val.testBit x

def seed (line : Int → Bool) (rows : Int → Row width) : Config :=
  fun p => if 0 ≤ p.1 then initialBit (line p.2) (rows p.2) p.1.toNat else false

theorem seed_far (line : Int → Bool) (rows : Int → Row width) {p : Point} (far : (width : Int) < p.1) :
    seed line rows p = false := by
  have positive : 0 ≤ p.1 := by omega
  have wide : width < p.1.toNat := by omega
  unfold seed
  rw [if_pos positive]
  cases atX : p.1.toNat with
  | zero => omega
  | succ x =>
    change (rows p.2).val.testBit x = false
    apply Nat.testBit_lt_two_pow
    exact Nat.lt_of_lt_of_le (rows p.2).isLt (Nat.pow_le_pow_right (by decide) (by omega))

theorem evolved_far (rule : Rule) (quiet : rule false 0 = false) (time : Nat)
    (line : Int → Bool) (rows : Int → Row width) {p : Point} (far : (time : Int)+(width : Int) < p.1) :
    evolve rule time (seed line rows) p = false := by
  have empty (n : Nat) : evolve rule n emptyConfig = emptyConfig := by
    induction n with
    | zero => rfl
    | succ n earlier => rw [evolve,earlier,step_empty rule quiet]
  rw [← show evolve rule time emptyConfig p = false by rw [empty time]; rfl]
  apply evolve_local
  intro q near
  exact seed_far line rows (by omega)

def window (time : Nat) (source : Int → A) (y : Int) (i : Fin (1+2*time)) : A :=
  source (y-(time : Int)+(i.val : Int))

/-- The cut column and the next `width` cells are the full possible
    nonblank part at or ahead of the cut in this row. -/
def evaluate (rule : Rule) (time : Nat) (line : Fin (1+2*time) → Bool)
    (rows : Fin (1+2*time) → Row width) : Vector Bool (width+1) :=
  (Patch.evolveInterior rule (width+1) 1 time
    (.ofFn fun y => .ofFn fun x => initialBit (line y) (rows y) x.val)).get 0

theorem evaluate_exact (rule : Rule) (time : Nat)
    (line : Int → Bool) (rows : Int → Row width) (y : Int) (offset : Fin (width+1)) :
    (evaluate rule time (window time line y) (window time rows y)).get offset =
      evolve rule time (seed line rows) ((time : Int)+(offset.val : Int),y) := by
  have input :
      (Vector.ofFn fun (i : Fin (1+2*time)) => Vector.ofFn fun (x : Fin (width+1+2*time)) =>
        initialBit (window time line y i) (window time rows y i) x.val) =
      Patch.sample (seed line rows) (width+1+2*time) (1+2*time) (0,y-(time : Int)) := by
    apply Vector.ext
    intro i inside
    apply Vector.ext
    intro x before
    simp [Patch.sample,window,seed,Int.toNat_ofNat]
  unfold evaluate
  rw [input,Patch.evolveInterior_sample]
  simp [Patch.sample,Vector.get,Int.sub_add_cancel]

def front (rule : Rule) (time : Nat) (line : Fin (1+2*time) → Bool) (rows : Fin (1+2*time) → Row width) : Bool :=
  (evaluate rule time line rows).get 0

def cleared {width : Nat} (values : Vector Bool (width+1)) : Bool :=
  (List.finRange width).all fun i => !(values.get ⟨i.val+1,by omega⟩)

theorem cleared_exact (rule : Rule) (quiet : rule false 0 = false) (time : Nat)
    (line : Int → Bool) (rows : Int → Row width) (y : Int) :
    cleared (evaluate rule time (window time line y) (window time rows y)) = true ↔
      ∀ x : Int, (time : Int) < x → evolve rule time (seed line rows) (x,y) = false := by
  simp only [cleared,List.all_eq_true,mem_finRange,true_implies,Bool.not_eq_true',evaluate_exact]
  constructor
  · intro checks x after
    by_cases beyond : (time : Int)+(width : Int) < x
    · exact evolved_far rule quiet time line rows beyond
    · let i : Fin width := ⟨(x-(time : Int)-1).toNat,by omega⟩
      have position : (time : Int)+((i.val+1 : Nat) : Int) = x := by dsimp [i]; omega
      simpa only [position] using checks i
  · intro empty i
    exact empty _ (by omega)

theorem evolved_same_ahead (rule : Rule) (time : Nat) (line other : Int → Bool)
    (rows : Int → Row width) (x y : Int) (ahead : (time : Int) < x) :
    evolve rule time (seed line rows) (x,y) = evolve rule time (seed other rows) (x,y) := by
  apply evolve_local
  rintro ⟨a,b⟩ near
  have positive : 0 ≤ a := by omega
  have nonzero : 0 < a.toNat := by omega
  simp only [seed,Prod.fst,Prod.snd,if_pos positive]
  cases e : a.toNat with
  | zero => simp [e] at nonzero
  | succ n => rfl

theorem cleared_independent (rule : Rule) (quiet : rule false 0 = false) (time : Nat)
    (line other : Int → Bool) (rows : Int → Row width) (y : Int) :
    cleared (evaluate rule time (window time line y) (window time rows y)) =
      cleared (evaluate rule time (window time other y) (window time rows y)) := by
  apply Bool.eq_iff_iff.mpr
  rw [cleared_exact rule quiet,cleared_exact rule quiet]
  exact ⟨fun h x near => (evolved_same_ahead rule time line other rows x y near).symm.trans (h x near),
    fun h x near => (evolved_same_ahead rule time line other rows x y near).trans (h x near)⟩

end CVLab.CausalColumnSeam.ExteriorCut
