import CVLab.IndependentChainBudgetAllocation

namespace CVLab.SingleSeamConditionalBudget

open HighLifeRowBlocks.Clause ThresholdSeamClosure IndependentChainConditionalBudget
open IndependentGliderQueries (Thresholds)

def widths (left right : Nat) : Fin 2 → Nat := Fin.cases left (fun _ => right)

variable {left right : Nat}

def seam (a : Fin left) (b : Fin right) : Seam (widths left right) := ⟨0,a,1,b⟩

def outer (a : Fin left) (b : Fin right) : List (Port (widths left right)) := [⟨0,a⟩,⟨1,b⟩]

def Admitted (a : Fin left) (b : Fin right) (t : Thresholds (widths left right)) : Prop :=
  (seam a b).fits (fun i => (t i).val)

private theorem admitted_iff (a : Fin left) (b : Fin right) (t : Thresholds (widths left right)) :
    Admitted a b t ↔ Chain.bits (t 0) a = true → Chain.bits (t 1) b = true := by
  simp [Admitted,seam,Seam.fits,Chain.bits]

private theorem fiber_admits (a : Fin left) (b : Fin right) {t w : Thresholds (widths left right)}
    (valid : Admitted a b t) (same : (outer a b).map (read w) = (outer a b).map (read t)) :
    Admitted a b w := by
  have leftBit := List.map_inj_left.mp same (⟨0,a⟩ : Port (widths left right)) (by simp [outer])
  have rightBit := List.map_inj_left.mp same (⟨1,b⟩ : Port (widths left right)) (by simp [outer])
  change Chain.bits (w 0) a = Chain.bits (t 0) a at leftBit
  change Chain.bits (w 1) b = Chain.bits (t 1) b at rightBit
  rw [admitted_iff, leftBit, rightBit]
  exact (admitted_iff ..).mp valid

def Determines (a : Fin left) (b : Fin right) (t : Thresholds (widths left right))
    (key : List (Port (widths left right))) : Prop :=
  ∀ u v : Thresholds (widths left right), Admitted a b u → Admitted a b v →
    (outer a b).map (read u) = (outer a b).map (read t) →
    (outer a b).map (read v) = (outer a b).map (read t) →
    key.map (read u) = key.map (read v) → u = v

theorem determines_exact (a : Fin left) (b : Fin right) {t : Thresholds (widths left right)}
    (valid : Admitted a b t) (key : List (Port (widths left right))) :
    Determines a b t key ↔ IndependentChainConditionalBudget.Determines (outer a b) t key :=
  ⟨fun works u v sameU sameV equal => works u v (fiber_admits a b valid sameU) (fiber_admits a b valid sameV) sameU sameV equal,
    fun works u v _ _ sameU sameV equal => works u v sameU sameV equal⟩

/-- The prohibited answer pair is left true and right false. The other three fibers are products of intervals. -/
def worst (a : Fin left) (b : Fin right) : Nat :=
  max ((left-(a.val+1))+(right-(b.val+1)))
    (max ((left-(a.val+1))+b.val) (a.val+b.val))

private theorem width_exact (a : Fin left) (b : Fin right) (t : Thresholds (widths left right)) :
    widthSum (outer a b) t = (if Chain.bits (t 0) a then a.val else left-(a.val+1)) +
      (if Chain.bits (t 1) b then b.val else right-(b.val+1)) := by
  have leftSlots : laneSlots (outer a b) 0 = [a] := rfl
  have rightSlots : laneSlots (outer a b) 1 = [b] := rfl
  unfold widthSum
  rw [total_succ,total_succ,total_empty]
  change ((span (outer a b) t 0).2-(span (outer a b) t 0).1) +
    (((span (outer a b) t 1).2-(span (outer a b) t 1).1) + 0) = _
  rw [Nat.add_zero,span,span,leftSlots,rightSlots,Chain.markerBounds_singleton,Chain.markerBounds_singleton]
  have leftWidth : widths left right 0 = left := rfl
  have rightWidth : widths left right 1 = right := rfl
  cases Chain.bits (t 0) a <;> cases Chain.bits (t 1) b <;> simp [leftWidth,rightWidth]

def HasSecondBudget (a : Fin left) (b : Fin right) (budget : Nat) : Prop :=
  ∀ t : Thresholds (widths left right), Admitted a b t →
    ∃ key : List (Port (widths left right)), key.length ≤ budget ∧ Determines a b t key

theorem secondBudget_exact (a : Fin left) (b : Fin right) (budget : Nat) :
    HasSecondBudget a b budget ↔ worst a b ≤ budget := by
  have exactAt (t : Thresholds (widths left right)) (valid : Admitted a b t) :
      (∃ key : List (Port (widths left right)), key.length ≤ budget ∧ Determines a b t key) ↔
        widthSum (outer a b) t ≤ budget := by
    constructor
    · rintro ⟨key,bound,works⟩
      exact Nat.le_trans ((innerKey_optimal (outer a b) t).2 _ ((determines_exact a b valid key).mp works)) bound
    · intro bound
      refine ⟨innerKey (outer a b) t, ?_, (determines_exact a b valid _).mpr (innerKey_optimal (outer a b) t).1⟩
      rwa [innerKey_length]
  constructor
  · intro enough
    let u : Fin (left+1) := ⟨left,Nat.lt_succ_self _⟩
    let v : Fin (right+1) := ⟨right,Nat.lt_succ_self _⟩
    let pair (x : Fin (left+1)) (y : Fin (right+1)) : Thresholds (widths left right) := Fin.cases x (fun _ => y)
    have pairLeft (x y) : pair x y 0 = x := rfl
    have pairRight (x y) : pair x y 1 = y := rfl
    have cap1 := Nat.not_le_of_lt a.isLt
    have cap2 := Nat.not_le_of_lt b.isLt
    have pass00 : Admitted a b (pair u v) := by simp [admitted_iff,pairLeft,Chain.bits,u,cap1]
    have pass01 : Admitted a b (pair u 0) := by simp [admitted_iff,pairLeft,Chain.bits,u,cap1]
    have pass11 : Admitted a b (pair 0 0) := by simp [admitted_iff,pairLeft,pairRight,Chain.bits]
    have r00 := (exactAt _ pass00).mp (enough _ pass00)
    have r01 := (exactAt _ pass01).mp (enough _ pass01)
    have r11 := (exactAt _ pass11).mp (enough _ pass11)
    simp [width_exact,pairLeft,pairRight,Chain.bits,u,v,cap1,cap2] at r00 r01 r11
    exact Nat.max_le.mpr ⟨r00,Nat.max_le.mpr ⟨r01,r11⟩⟩
  · intro enough t valid
    have legal := (admitted_iff ..).mp valid
    apply (exactAt t valid).mpr
    rw [width_exact]
    cases aBit : Chain.bits (t 0) a <;> cases bBit : Chain.bits (t 1) b
    · simp only [aBit,bBit,Bool.false_eq_true,if_false]
      exact (Nat.max_le.mp enough).1
    · simp only [aBit,bBit,Bool.false_eq_true,if_false,if_true]
      exact (Nat.max_le.mp (Nat.max_le.mp enough).2).1
    · simp [aBit,bBit] at legal
    · simp only [aBit,bBit,if_true]
      exact (Nat.max_le.mp (Nat.max_le.mp enough).2).2

theorem asymmetric_worst (n : Nat) (enough : 3 ≤ n) :
    worst (⟨n-2,by omega⟩ : Fin n) (⟨1,by omega⟩ : Fin n) = n-1 := by
  unfold worst
  dsimp only
  omega

end CVLab.SingleSeamConditionalBudget
