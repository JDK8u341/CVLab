import CVLab.ThresholdGroupBudget

namespace CVLab.ThresholdSeamClosure.GroupBudget

open EndpointSignatures
open ConditionalBracket (Bracket)
open Fiber (Geometry)
open Projection (Range)
open IndependentChainConditionalBudget (Port Layout)

variable {m : Nat} {widths : Fin m → Nat} {seams : List (Seam widths)}

def gapSize (n distance : Nat) : Nat := distance/n + if distance % n = 0 then 0 else 1

def balancedCoord (n first last i : Nat) : Nat :=
  let d := last-first
  first+i*(d/n)+min i (d%n)

theorem balancedCoord_first (n f l : Nat) : balancedCoord n f l 0 = f := by
  simp [balancedCoord]

theorem balancedCoord_last (n f l : Nat) (positive : 0 < n) (ordered : f ≤ l) :
    balancedCoord n f l n = l := by
  have split := Nat.mod_add_div (l-f) n
  have remainder := Nat.mod_lt (l-f) positive
  unfold balancedCoord
  dsimp only
  rw [Nat.min_eq_right (Nat.le_of_lt remainder)]
  omega

theorem balancedCoord_le (n f l i j : Nat) (ordered : i ≤ j) :
    balancedCoord n f l i ≤ balancedCoord n f l j := by
  apply Nat.add_le_add
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ordered) _
  · exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left ..) ordered,Nat.min_le_right ..⟩

theorem balancedCoord_step (n f l i : Nat) :
    balancedCoord n f l (i+1) =
      balancedCoord n f l i + (l-f)/n + (if i < (l-f)%n then 1 else 0) := by
  unfold balancedCoord
  dsimp only
  rw [Nat.add_mul,Nat.one_mul]
  by_cases extra : i < (l-f)%n
  · rw [if_pos extra,Nat.min_eq_left (Nat.le_of_lt extra),Nat.min_eq_left extra]
    omega
  · have done : (l-f)%n ≤ i := Nat.le_of_not_gt extra
    rw [if_neg extra,Nat.min_eq_right done,Nat.min_eq_right (Nat.le_trans done (Nat.le_succ _))]
    omega

theorem gapSize_lower {n d h : Nat} (bound : d ≤ n*h) :
    gapSize n d ≤ h := by
  unfold gapSize
  have q := Nat.div_le_of_le_mul bound
  by_cases remainder : d%n = 0
  · simpa [remainder] using q
  · rw [if_neg remainder]
    by_cases thin : h ≤ d/n
    · have limit := Nat.mul_le_mul_left n thin
      have split := Nat.mod_add_div d n
      omega
    · omega

theorem gapSize_covers (n d : Nat) (positive : 0 < n) : d ≤ n*gapSize n d := by
  have split := Nat.div_add_mod d n
  have remainder := Nat.mod_lt d positive
  unfold gapSize
  by_cases zero : d%n = 0
  · rw [if_pos zero,Nat.add_zero]
    omega
  · rw [if_neg zero,Nat.mul_add,Nat.mul_one]
    omega

/-- For positive interval length the widest unresolved gap is a floor quotient. -/
theorem gapSize_eq_div {n d : Nat} (positive : 0 < n) (nonempty : 0 < d) :
    gapSize n d = (d-1)/n+1 := by
  have short := (Nat.div_lt_iff_lt_mul positive).mp (Nat.lt_succ_self ((d-1)/n))
  rw [Nat.mul_comm] at short
  change d-1 < n*((d-1)/n+1) at short
  have lower := gapSize_covers n d positive
  apply Nat.le_antisymm
  · exact gapSize_lower (by omega)
  · apply Nat.succ_le_of_lt
    apply (Nat.div_lt_iff_lt_mul positive).mpr
    rw [Nat.mul_comm]
    omega

/-- Header-sized placement. Each marker is decoded by its ordinal. -/
def balanced {r : Range} (n f l : Nat) (positive : 0 < n) (capacity : n ≤ l-f)
    (left : EndpointSignatures.Range.Internal r f) (right : EndpointSignatures.Range.Internal r l) :
    Placement r n := by
  have ordered : f ≤ l := by omega
  refine ⟨balancedCoord n f l,fun i within => ?_,fun i _ => ?_⟩
  · have lower := balancedCoord_le n f l 0 i (Nat.zero_le _)
    have upper := balancedCoord_le n f l i n within
    rw [balancedCoord_first] at lower
    rw [balancedCoord_last n f l positive ordered] at upper
    exact ⟨Nat.le_trans left.1 lower,Nat.lt_of_le_of_lt (Nat.succ_le_succ upper) right.2⟩
  · have q : 1 ≤ (l-f)/n := (Nat.le_div_iff_mul_le positive).mpr (by simpa using capacity)
    rw [balancedCoord_step]
    omega

theorem balanced_gap {r : Range} (n f l : Nat) (positive : 0 < n) (capacity : n ≤ l-f)
    (left : EndpointSignatures.Range.Internal r f) (right : EndpointSignatures.Range.Internal r l)
    (i : Fin n) :
    ((balanced n f l positive capacity left right).gapAt i).gap+1 ≤ gapSize n (l-f) := by
  change balancedCoord n f l (i.val+1)-(balancedCoord n f l i+1)+1 ≤ gapSize n (l-f)
  have q : 1 ≤ (l-f)/n := (Nat.le_div_iff_mul_le positive).mpr (by simpa using capacity)
  rw [balancedCoord_step]
  unfold gapSize
  by_cases remainder : (l-f)%n = 0
  · simp only [remainder,Nat.not_lt_zero,if_false,if_true]
    omega
  · rw [if_neg remainder]
    split <;> omega

theorem first_gap_max {r : Range} (n f l : Nat) (positive : 0 < n) (capacity : n ≤ l-f)
    (left : EndpointSignatures.Range.Internal r f) (right : EndpointSignatures.Range.Internal r l) :
    ((balanced n f l positive capacity left right).gapAt ⟨0,positive⟩).gap+1 = gapSize n (l-f) := by
  change balancedCoord n f l 1-(balancedCoord n f l 0+1)+1 = gapSize n (l-f)
  have q : 1 ≤ (l-f)/n := (Nat.le_div_iff_mul_le positive).mpr (by simpa using capacity)
  rw [show (1 : Nat) = 0+1 from rfl,balancedCoord_step]
  unfold gapSize
  by_cases remainder : (l-f)%n = 0
  · simp only [remainder,Nat.lt_irrefl,if_false,if_true]
    omega
  · rw [if_neg remainder,if_pos (Nat.pos_of_ne_zero remainder)]
    omega

theorem Placement.span_le {r : Range} {n : Nat} (a : Placement r n) (cap : Nat)
    (enough : ∀ i : Fin n, (a.gapAt i).gap+1 ≤ cap) :
    a.coord n-a.coord 0 ≤ n*cap := by
  have upper (i : Nat) (inside : i ≤ n) : a.coord i ≤ a.coord 0+i*cap := by
    induction i with
    | zero => simp
    | succ i ih =>
      have here := ih (Nat.le_of_succ_le inside)
      have small := enough ⟨i,inside⟩
      change a.coord (i+1)-(a.coord i+1)+1 ≤ cap at small
      have strict := a.adjacent i inside
      rw [Nat.succ_mul]
      omega
  have := upper n (Nat.le_refl _)
  omega

theorem Placement.quota_fits {r : Range} {n : Nat} (a : Placement r n) :
    n ≤ a.coord n-a.coord 0 := by
  have lower (i : Nat) (inside : i ≤ n) : a.coord 0+i ≤ a.coord i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have here := ih (Nat.le_of_succ_le inside)
      have strict := a.adjacent i inside
      omega
  have := lower n (Nat.le_refl _)
  omega

theorem Placement.has_widest {r : Range} {n : Nat} (a : Placement r n) (positive : 0 < n) :
    ∃ i : Fin n, ∀ j : Fin n, (a.gapAt j).gap ≤ (a.gapAt i).gap := by
  let values := (List.finRange n).map (fun i => (a.gapAt i).gap)
  cases found : values.max? with
  | none =>
    have no := List.max?_eq_none_iff.mp found
    have len := congrArg List.length no
    simp [values] at len
    omega
  | some max =>
    obtain ⟨inList,largest⟩ := List.max?_eq_some_iff'.mp found
    obtain ⟨i,_,value⟩ := List.mem_map.mp inList
    exact ⟨i,fun j => value ▸ largest _ (List.mem_map_of_mem (mem_finRange j))⟩

/-- Balancing a given group's gaps preserves its ends and quota. -/
def Placement.balance {r : Range} {n : Nat} (a : Placement r n) (positive : 0 < n) : Placement r n :=
  balanced n (a.coord 0) (a.coord n) positive a.quota_fits
    (a.inside 0 (Nat.zero_le _)) (a.inside n (Nat.le_refl _))

theorem Placement.balance_ends {r : Range} {n : Nat} (a : Placement r n) (positive : 0 < n)
    (lane : Fin m) (valid : r ∈ supported seams [] lane) :
    (a.balance positive).ends lane valid = a.ends lane valid := by
  have ordered : a.coord 0 ≤ a.coord n := by have := a.quota_fits; omega
  apply Prod.ext
  · apply Sigma.ext
    · rfl
    · apply heq_of_eq
      apply Fin.ext
      exact balancedCoord_first ..
  · apply Sigma.ext
    · rfl
    · apply heq_of_eq
      apply Fin.ext
      exact balancedCoord_last _ _ _ positive ordered

/-- Uniformly optimal spacing for fixed ends and quota, even with arbitrary other first reads. -/
theorem width_balance (g : Geometry seams) (layout : Layout widths) (lane : Fin m) {r : Range} {n : Nat}
    (valid : r ∈ supported seams [] lane) (a : Placement r n) (positive : 0 < n)
    (outer : List (Port widths)) (outside : OutsidePorts lane r outer) :
    width seams ((a.balance positive).markers lane valid ++ outer) ≤ width seams (a.markers lane valid ++ outer) := by
  obtain ⟨i,maximal⟩ := a.has_widest positive
  have cap := a.span_le ((a.gapAt i).gap+1) (fun j => Nat.succ_le_succ (maximal j))
  apply width_replace g layout lane valid a (a.balance positive) outer outside
    (a.balance_ends positive lane valid).symm i
  intro j
  have balancedBound : ((a.balance positive).gapAt j).gap+1 ≤ gapSize n (a.coord n-a.coord 0) :=
    balanced_gap n (a.coord 0) (a.coord n) positive a.quota_fits (a.inside 0 (Nat.zero_le _))
      (a.inside n (Nat.le_refl _)) j
  have bound := Nat.le_trans balancedBound (gapSize_lower cap)
  exact Nat.le_of_succ_le_succ bound

end CVLab.ThresholdSeamClosure.GroupBudget
