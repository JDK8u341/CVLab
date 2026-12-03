import CVLab.ThresholdProbeAxis
import CVLab.ThresholdTwoProbeProfile
import CVLab.ThresholdTwoAxis
import CVLab.MonotoneSearch

namespace CVLab.ThresholdSeamClosure.ProbeAxis

open EndpointSignatures
open Fiber (Geometry)
open IndependentChainConditionalBudget (Layout)
open IndependentGliderQueries (Thresholds)
open TwoAxis (Bands)

variable {m : Nat} {widths : Fin m → Nat} {seams : List (Seam widths)}

/-- Whether and in which direction a first answer changes cost as its marker moves. -/
def slope (a : ProbeAxis seams) (observations : List (Fiber.Observation widths)) (answer : Bool) : Int :=
  if a.touches observations then (if answer then 1 else -1) else 0

theorem slope_cases (a : ProbeAxis seams) (observations : List (Fiber.Observation widths)) (answer : Bool) :
    a.slope observations answer = -1 ∨ a.slope observations answer = 0 ∨ a.slope observations answer = 1 := by
  unfold slope
  cases a.touches observations <;> cases answer <;> simp

structure Affine where
  constant : Int
  xRate : Int
  yRate : Int

def Affine.value (c : Affine) (x y : Int) : Int := c.constant + c.xRate*x + c.yRate*y

def branch (g : Geometry seams) (a b : ProbeAxis seams) (u v : Bool) : Option Affine :=
  (charge g [(a.port a.first,u),(b.port b.first,v)]).map fun k =>
    ⟨k,a.slope [(b.port b.first,v)] u,b.slope [(a.port a.first,u)] v⟩

theorem branch_exact (g : Geometry seams) (a b : ProbeAxis seams) (apart : a.Separated b)
    (x : Fin (a.span+1)) (y : Fin (b.span+1)) (u v : Bool) :
    charge g [(a.port x,u),(b.port y,v)] = (branch g a b u v).map (fun c => c.value x.val y.val) := by
  have swap (z : Fin (b.span+1)) :
      charge g [(a.port a.first,u),(b.port z,v)] = charge g [(b.port z,v),(a.port a.first,u)] :=
    charge_cons_swap g _ _ []
  rw [charge_shift g a b apart x y u v,swap y,
    charge_shift g b a (separated_symm a b apart) y a.first v u,← swap b.first,
    touches_invariant a b apart v y]
  unfold branch Affine.value slope
  cases charge g [(a.port a.first,u),(b.port b.first,v)] <;> simp [Int.add_comm,Int.add_left_comm,Int.add_assoc]

def answers : List (Bool × Bool) := [(false,false),(false,true),(true,false),(true,true)]

private theorem all_answers (u v : Bool) : (u,v) ∈ answers := by
  cases u <;> cases v <;> decide

def profile (g : Geometry seams) (a b : ProbeAxis seams) : List Affine :=
  answers.filterMap (fun (u,v) => branch g a b u v)

def peak (costs : List Affine) (x y : Int) : Nat :=
  (costs.map (fun c => (c.value x y).toNat)).foldl max 0

theorem peak_le (costs : List Affine) (x y : Int) (b : Nat) :
    peak costs x y ≤ b ↔ ∀ c ∈ costs, c.value x y ≤ (b : Int) := by
  have fold (xs : List Nat) (n : Nat) :
      xs.foldl max n ≤ b ↔ n ≤ b ∧ ∀ a ∈ xs, a ≤ b := by
    induction xs generalizing n with
    | nil => simp
    | cons h t ih =>
      rw [List.foldl_cons,ih,Nat.max_le]
      simp only [List.mem_cons,forall_eq_or_imp,and_assoc]
  unfold peak
  rw [fold]
  constructor
  · intro h c listed
    exact (Int.toNat_le).mp (h.2 _ (List.mem_map_of_mem listed))
  · intro h
    refine ⟨Nat.zero_le _,?_⟩
    intro n found
    obtain ⟨c, listed, rfl⟩ := List.mem_map.mp found
    exact (Int.toNat_le).mpr (h c listed)

theorem charges_bound (g : Geometry seams) (layout : Layout widths) (i j : Fin layout.size) (b : Nat) :
    width seams [layout.port i,layout.port j] ≤ b ↔
      ∀ u v k, charge g [(layout.port i,u),(layout.port j,v)] = some k → k ≤ (b : Int) := by
  let p := layout.port i
  let q := layout.port j
  have reads (t : Thresholds widths) (k : Fin layout.size) :
      layout.values t k = SingleProbe.bit t (layout.port k) := rfl
  have bounded := g.width_le_iff_counts layout [i,j] b
  simp only [List.map_cons,List.map_nil,reads] at bounded
  rw [bounded]
  constructor
  · intro bound u v k found
    obtain ⟨plan,compiled,eq⟩ := Option.map_eq_some'.mp found
    have prep := (g.compile_exact [(p,u),(q,v)] compiled).1
    obtain ⟨legal,seen⟩ := (Fiber.prepare_exact _ _ prep).1
    obtain ⟨first,second⟩ := (TwoProbe.matches_pair ..).mp seen
    have within := bound plan.ends.least legal plan (by
      rw [show SingleProbe.bit plan.ends.least (layout.port i) = u from first,
        show SingleProbe.bit plan.ends.least (layout.port j) = v from second]
      exact compiled)
    rw [← eq]
    exact Int.ofNat_le.mpr within
  · intro bound t _ plan compiled
    apply Int.ofNat_le.mp
    exact bound _ _ _ (by unfold charge; rw [compiled]; rfl)

/-- Every budget test for a separated pair is equivalent to its four or fewer affine inequalities. -/
theorem profile_eq_width (g : Geometry seams) (layout : Layout widths) (a b : ProbeAxis seams)
    (apart : a.Separated b) (x : Fin (a.span+1)) (y : Fin (b.span+1)) :
    peak (profile g a b) x.val y.val = width seams [a.port x,b.port y] := by
  obtain ⟨i,atI⟩ := layout.covers (a.port x)
  obtain ⟨j,atJ⟩ := layout.covers (b.port y)
  have exactAt (budget : Nat) : peak (profile g a b) x.val y.val ≤ budget ↔ width seams [a.port x,b.port y] ≤ budget := by
    have spec := charges_bound g layout i j budget
    rw [atI,atJ] at spec
    rw [peak_le,spec]
    constructor
    · intro small u v k found
      rw [branch_exact g a b apart x y u v] at found
      obtain ⟨c,h,val⟩ := Option.map_eq_some'.mp found
      rw [← val]
      exact small c (List.mem_filterMap.mpr ⟨(u,v),all_answers ..,h⟩)
    · intro small c found
      obtain ⟨⟨u,v⟩,_,h⟩ := List.mem_filterMap.mp found
      change branch g a b u v = some c at h
      exact small u v _ (by rw [branch_exact g a b apart x y u v,h]; rfl)
  exact Nat.le_antisymm ((exactAt _).mpr (Nat.le_refl _)) ((exactAt _).mp (Nat.le_refl _))

theorem profile_rates (g : Geometry seams) (a b : ProbeAxis seams) (c : Affine) (listed : c ∈ profile g a b) :
    (c.xRate = -1 ∨ c.xRate = 0 ∨ c.xRate = 1) ∧ (c.yRate = -1 ∨ c.yRate = 0 ∨ c.yRate = 1) := by
  obtain ⟨⟨u,v⟩,_,found⟩ := List.mem_filterMap.mp listed
  change branch g a b u v = some c at found
  obtain ⟨k,_,rfl⟩ := Option.map_eq_some'.mp found
  exact ⟨slope_cases ..,slope_cases ..⟩

end CVLab.ThresholdSeamClosure.ProbeAxis
