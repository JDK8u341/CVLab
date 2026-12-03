import CVLab.ThresholdPairProfile

namespace CVLab.ThresholdSeamClosure.ProbeAxis

open TwoAxis (Bands)

def rectangle (sx sy : Nat) : Bands :=
  ⟨0,sx,0,sy,0,(sx : Int)+sy,-(sy : Int),sx⟩

theorem rectangle_exact (sx sy : Nat) (x y : Int) :
    (rectangle sx sy).Holds x y ↔ (0 ≤ x ∧ x ≤ (sx : Int)) ∧ 0 ≤ y ∧ y ≤ (sy : Int) := by
  simp only [rectangle,Bands.Holds]
  constructor
  · exact fun h => ⟨h.1,h.2.1⟩
  · rintro ⟨⟨_,_⟩,_,_⟩
    exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩

/-- Intersect with one of the nine possible affine half planes. -/
def cut (limit : Int) (s : Bands) (c : Affine) : Bands :=
  let k := limit-c.constant
  if c.xRate = -1 then
    if c.yRate = -1 then {s with sumLo := max s.sumLo (-k)}
    else if c.yRate = 0 then {s with xLo := max s.xLo (-k)}
    else {s with diffLo := max s.diffLo (-k)}
  else if c.xRate = 0 then
    if c.yRate = -1 then {s with yLo := max s.yLo (-k)}
    else if c.yRate = 0 then
      if 0 ≤ k then s else {s with xHi := min s.xHi (s.xLo-1)}
    else {s with yHi := min s.yHi k}
  else
    if c.yRate = -1 then {s with diffHi := min s.diffHi k}
    else if c.yRate = 0 then {s with xHi := min s.xHi k}
    else {s with sumHi := min s.sumHi k}

theorem cut_exact (limit : Int) (s : Bands) (c : Affine) (x y : Int)
    (xRate : c.xRate = -1 ∨ c.xRate = 0 ∨ c.xRate = 1)
    (yRate : c.yRate = -1 ∨ c.yRate = 0 ∨ c.yRate = 1) :
    (cut limit s c).Holds x y ↔ s.Holds x y ∧ c.value x y ≤ limit := by
  obtain ⟨k,a,b⟩ := c
  change a = -1 ∨ a = 0 ∨ a = 1 at xRate
  change b = -1 ∨ b = 0 ∨ b = 1 at yRate
  rcases xRate with rfl | rfl | rfl <;> rcases yRate with rfl | rfl | rfl <;>
    simp [cut,Bands.Holds,Affine.value,Int.max_le,Int.le_min] <;>
    (try split) <;> (try simp only [Int.le_min]) <;> omega

def RateBound (costs : List Affine) : Prop :=
  ∀ c ∈ costs, (c.xRate = -1 ∨ c.xRate = 0 ∨ c.xRate = 1) ∧ (c.yRate = -1 ∨ c.yRate = 0 ∨ c.yRate = 1)

def constrain (sx sy : Nat) (costs : List Affine) (budget : Nat) : Bands :=
  costs.foldl (cut budget) (rectangle sx sy)

theorem constrain_exact (sx sy : Nat) (costs : List Affine) (rates : RateBound costs)
    (budget : Nat) (x y : Int) :
    (constrain sx sy costs budget).Holds x y ↔
      ((0 ≤ x ∧ x ≤ (sx : Int)) ∧ 0 ≤ y ∧ y ≤ (sy : Int)) ∧ peak costs x y ≤ budget := by
  have fold (items : List Affine) (rates : RateBound items) (s : Bands) :
      (items.foldl (cut budget) s).Holds x y ↔ s.Holds x y ∧
        ∀ c ∈ items, c.value x y ≤ (budget : Int) := by
    induction items generalizing s with
    | nil => simp
    | cons h t ih =>
      have rate := rates h List.mem_cons_self
      rw [List.foldl_cons,ih (fun c listed => rates c (List.mem_cons_of_mem _ listed)),cut_exact _ _ _ _ _ rate.1 rate.2]
      simp only [List.mem_cons,forall_eq_or_imp,and_assoc]
  rw [constrain,fold costs rates,rectangle_exact,peak_le]

def solution (sx sy : Nat) (costs : List Affine) (budget : Nat) : Option (Int × Int) :=
  (constrain sx sy costs budget).choose

theorem solution_exact (sx sy : Nat) (costs : List Affine) (rates : RateBound costs) (budget : Nat) :
    match solution sx sy costs budget with
    | none => ¬ ∃ (x : Fin (sx+1)) (y : Fin (sy+1)), peak costs x.val y.val ≤ budget
    | some (x,y) => ((0 ≤ x ∧ x ≤ (sx : Int)) ∧ 0 ≤ y ∧ y ≤ (sy : Int)) ∧ peak costs x y ≤ budget := by
  let bands := constrain sx sy costs budget
  have correct := bands.choose_exact
  change match bands.choose with
    | none => _
    | some (x,y) => _
  cases chosen : bands.choose with
  | none =>
    rw [chosen] at correct
    rintro ⟨x,y,within⟩
    apply correct
    refine ⟨x.val,y.val,(constrain_exact sx sy costs rates budget _ _).mpr ⟨?_,within⟩⟩
    have a := x.isLt
    have b := y.isLt
    exact ⟨⟨by omega,by omega⟩,by omega,by omega⟩
  | some p =>
    rw [chosen] at correct
    exact (constrain_exact sx sy costs rates budget _ _).mp correct

theorem solution_some (sx sy : Nat) (costs : List Affine) (rates : RateBound costs) (budget : Nat) :
    (solution sx sy costs budget).isSome = true ↔
      ∃ (x : Fin (sx+1)) (y : Fin (sy+1)), peak costs x.val y.val ≤ budget := by
  have spec := solution_exact sx sy costs rates budget
  cases found : solution sx sy costs budget with
  | none =>
    rw [found] at spec
    simp [spec]
  | some xy =>
    obtain ⟨x,y⟩ := xy
    rw [found] at spec
    obtain ⟨⟨⟨x0,xs⟩,y0,ys⟩,bound⟩ := spec
    refine ⟨fun _ => ⟨⟨x.toNat,by omega⟩,⟨y.toNat,by omega⟩,?_⟩,fun _ => rfl⟩
    rw [show ((x.toNat : Nat) : Int) = x from Int.toNat_of_nonneg x0,
      show ((y.toNat : Nat) : Int) = y from Int.toNat_of_nonneg y0]
    exact bound

def budgetSearch (sx sy : Nat) (costs : List Affine) : MonotoneSearch.Result :=
  MonotoneSearch.search (fun b => (solution sx sy costs b).isSome) 0 (peak costs 0 0)

theorem budgetSearch_exact (sx sy : Nat) (costs : List Affine) (rates : RateBound costs) :
    let best := (budgetSearch sx sy costs).index
    (solution sx sy costs best).isSome = true ∧
      ∀ (x : Fin (sx+1)) (y : Fin (sy+1)), best ≤ peak costs x.val y.val := by
  let pred := fun b => (solution sx sy costs b).isSome
  let upper := peak costs 0 0
  have mono (i j : Nat) (le : i ≤ j) (yes : pred i = true) : pred j = true := by
    obtain ⟨x,y,fits⟩ := (solution_some sx sy costs rates i).mp yes
    exact (solution_some sx sy costs rates j).mpr ⟨x,y,Nat.le_trans fits le⟩
  let best := (budgetSearch sx sy costs).index
  have test := MonotoneSearch.search_spec pred mono 0 upper (Nat.zero_le _)
  change _ ∧ best ≤ upper ∧ _ at test
  have upperFits : pred upper = true :=
    (solution_some sx sy costs rates upper).mpr ⟨0,0,Nat.le_refl _⟩
  constructor
  · by_cases smaller : best < upper
    · exact test.2.2.2 best (Nat.le_refl _) smaller
    · have equal : best = upper := Nat.le_antisymm test.2.1 (Nat.le_of_not_gt smaller)
      change pred best = true
      exact equal.symm ▸ upperFits
  · intro x y
    by_cases less : peak costs x.val y.val < best
    · have accepted := (solution_some sx sy costs rates _).mpr ⟨x,y,Nat.le_refl _⟩
      have rejected := test.2.2.1 _ (Nat.zero_le _) less
      change (solution sx sy costs _).isSome = false at rejected
      rw [accepted] at rejected
      contradiction
    · exact Nat.le_of_not_gt less

theorem budgetSearch_calls (sx sy : Nat) (costs : List Affine) (bits : Nat) (small : peak costs 0 0 < 2^bits) :
    (budgetSearch sx sy costs).comparisons ≤ bits := by
  apply MonotoneSearch.comparison_bound
  simpa using small

/-- The minimizer includes its coordinates in their finite intervals. -/
def optimize (sx sy : Nat) (costs : List Affine) (rates : RateBound costs) :
    (Fin (sx+1) × Fin (sy+1)) × Nat :=
  let support := budgetSearch_exact sx sy costs rates
  let best := (budgetSearch sx sy costs).index
  let chosen := (solution sx sy costs best).get support.1
  have found : solution sx sy costs best = some chosen := Option.eq_some_iff_get_eq.mpr ⟨_,rfl⟩
  have spec := solution_exact sx sy costs rates best
  have valid : ((0 ≤ chosen.1 ∧ chosen.1 ≤ (sx : Int)) ∧ 0 ≤ chosen.2 ∧ chosen.2 ≤ (sy : Int)) ∧
      peak costs chosen.1 chosen.2 ≤ best := by
    rw [found] at spec
    exact spec
  ((⟨chosen.1.toNat,by have := valid.1.1; omega⟩,⟨chosen.2.toNat,by have := valid.1.2; omega⟩),best)

theorem optimize_exact (sx sy : Nat) (costs : List Affine) (rates : RateBound costs) :
    let output := optimize sx sy costs rates
    peak costs output.1.1.val output.1.2.val = output.2 ∧
      ∀ (x : Fin (sx+1)) (y : Fin (sy+1)), output.2 ≤ peak costs x.val y.val := by
  let best := (budgetSearch sx sy costs).index
  have support := budgetSearch_exact sx sy costs rates
  let chosen := (solution sx sy costs best).get support.1
  have found : solution sx sy costs best = some chosen := Option.eq_some_iff_get_eq.mpr ⟨_,rfl⟩
  have spec := solution_exact sx sy costs rates best
  rw [found] at spec
  have xCast : ((chosen.1.toNat : Nat) : Int) = chosen.1 := Int.toNat_of_nonneg spec.1.1.1
  have yCast : ((chosen.2.toNat : Nat) : Int) = chosen.2 := Int.toNat_of_nonneg spec.1.2.1
  refine ⟨Nat.le_antisymm ?_ (support.2 _ _),support.2⟩
  change peak costs (chosen.1.toNat : Int) (chosen.2.toNat : Int) ≤ best
  rw [xCast,yCast]
  exact spec.2

end CVLab.ThresholdSeamClosure.ProbeAxis
