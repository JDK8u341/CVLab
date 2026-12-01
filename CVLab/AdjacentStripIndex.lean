import CVLab.IndexedStrips
import CVLab.LocalLinearLifting

namespace CVLab.IndexedStrips.Tight

def slot (period : Nat) (left x : Int) : Int := (x-left)/(period : Int)

def place (period : Nat) (index : Int) (frame : Config) : Config :=
  shift ((period : Int)*index,0) frame

def view (period : Nat) (left : Int) (frames : Int → Config) : Config := fun p =>
  let index := slot period left p.1
  place period index (frames index) p

theorem slot_of_inside (period width : Nat) (positive : 0 < period) (room : width ≤ period)
    (left index : Int) (p : Point)
    (support : InStrip width left (sub p ((period : Int)*index,0))) :
    slot period left p.1 = index := by
  change left ≤ p.1-(period : Int)*index ∧ p.1-(period : Int)*index < left+width at support
  have resp : p.1-left = (p.1-left-(period : Int)*index)+(period : Int)*index := by omega
  exact ((Int.ediv_emod_unique (a := p.1-left) (q := index)
    (r := p.1-left-(period : Int)*index) (show 0 < (period : Int) by omega)).mpr ⟨resp.symm,by omega,by omega⟩).1

private theorem period_of_support (period width : Nat) (positive : 0 < period) (room : width ≤ period)
    (left index : Int) (frame : Config) (p : Point)
    (bounded : ∀ q, frame q = true → InStrip width left q)
    (lit : place period index frame p = true) : slot period left p.1 = index :=
  slot_of_inside period width positive room left index p (bounded _ lit)

private theorem index_bounds (period : Nat) (positive : 0 < period) (left x : Int) :
    (period : Int)*slot period left x ≤ x-left ∧
      x-left < (period : Int)*(slot period left x+1) := by
  have parts := Int.emod_add_ediv (x-left) (period : Int)
  have lower := Int.emod_nonneg (x-left) (show (period : Int) ≠ 0 by omega)
  have upper := Int.emod_lt_of_pos (x-left) (show 0 < (period : Int) by omega)
  unfold slot
  rw [Int.mul_add,Int.mul_one]
  omega

theorem near_slot (period : Nat) (two : 2 ≤ period) (left center x : Int)
    (lo : center-1 ≤ x) (hi : x ≤ center+1) :
    slot period left x = slot period left (center-1) ∨
      slot period left x = slot period left (center-1)+1 := by
  let i := slot period left (center-1)
  let j := slot period left x
  have dx : 0 < period := by omega
  have loFrame := index_bounds period dx left (center-1)
  have live := index_bounds period dx left x
  change (period : Int)*i ≤ center-1-left ∧ center-1-left < (period : Int)*(i+1) at loFrame
  change (period : Int)*j ≤ x-left ∧ x-left < (period : Int)*(j+1) at live
  rw [Int.mul_add,Int.mul_one] at loFrame live
  have ge : i ≤ j := by
    by_cases small : j < i
    · have mult : (period : Int)*(j+1) ≤ (period : Int)*i :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      rw [Int.mul_add,Int.mul_one] at mult
      omega
    · omega
  have le : j ≤ i+1 := by
    by_cases large : i+1 < j
    · have mult : (period : Int)*(i+2) ≤ (period : Int)*j :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      rw [Int.mul_add] at mult
      omega
    · omega
  change j = i ∨ j = i+1
  omega

private theorem live_candidate (period width : Nat) (two : 2 ≤ period) (room : width ≤ period)
    (left index : Int) (frame : Config) (p q : Point) (near : within 1 p q)
    (bounded : ∀ loc, frame loc = true → InStrip width left loc)
    (lit : place period index frame q = true) :
    index = slot period left (p.1-1) ∨ index = slot period left (p.1-1)+1 := by
  rw [← period_of_support period width (by omega) room left index frame q bounded lit]
  exact near_slot period two left p.1 q.1 (by omega) (by omega)

/-- Compatibility is checked only for adjacent pairs. Any stencil meets
    at most two candidates even when there is only one blank column. -/
theorem step_view (rule : Rule) (quiet : rule false 0 = false) (period width : Nat)
    (two : 2 ≤ period) (room : width ≤ period) (left next : Int) (frames : Int → Config)
    (bounded : ∀ i p, frames i p = true → InStrip width left p)
    (after : ∀ i p, step rule (frames i) p = true → InStrip width next p)
    (compatible : ∀ i, step rule (configOr (place period i (frames i)) (place period (i+1) (frames (i+1)))) =
      configOr (step rule (place period i (frames i))) (step rule (place period (i+1) (frames (i+1))))) :
    step rule (view period left frames) = view period next (fun j => step rule (frames j)) := by
  funext p
  let i := slot period left (p.1-1)
  let j := slot period next p.1
  have inStencil (k : Int) (q : Point) (near : within 1 p q) (lit : place period k (frames k) q = true) :
      k = i ∨ k = i+1 := live_candidate period width two room left k _ p q near (bounded k) lit
  have same : agreeWithin 1 p (view period left frames)
      (configOr (place period i (frames i)) (place period (i+1) (frames (i+1)))) := by
    intro q near
    apply Bool.eq_iff_iff.mpr
    change place period (slot period left q.1) (frames (slot period left q.1)) q = true ↔
      (place period i (frames i) q || place period (i+1) (frames (i+1)) q) = true
    rw [Bool.or_eq_true]
    constructor
    · intro lit
      rcases inStencil _ q near lit with selected|selected
      · exact Or.inl (by rwa [selected] at lit)
      · exact Or.inr (by rwa [selected] at lit)
    · intro lit
      rcases lit with a|b
      · rwa [period_of_support period width (by omega) room left i _ q (bounded i) a]
      · rwa [period_of_support period width (by omega) room left (i+1) _ q (bounded (i+1)) b]
  rw [step_local rule same,compatible i]
  apply Bool.eq_iff_iff.mpr
  change (step rule (place period i (frames i)) p || step rule (place period (i+1) (frames (i+1))) p) = true ↔
    place period j (step rule (frames j)) p = true
  rw [Bool.or_eq_true]
  have computed (k : Int) : step rule (place period k (frames k)) = place period k (step rule (frames k)) :=
    step_shift _ _ _
  simp only [computed]
  constructor
  · intro alive
    rcases alive with a|b
    · change place period (slot period next p.1) (step rule (frames (slot period next p.1))) p = true
      rwa [period_of_support period width (by omega) room next i _ p (after i) a]
    · change place period (slot period next p.1) (step rule (frames (slot period next p.1))) p = true
      rwa [period_of_support period width (by omega) room next (i+1) _ p (after (i+1)) b]
  · intro alive
    by_cases looks : j = i ∨ j = i+1
    · rcases looks with a|b
      · exact Or.inl (by rwa [a] at alive)
      · exact Or.inr (by rwa [b] at alive)
    · have dark : agreeWithin 1 p (place period j (frames j)) emptyConfig := by
        intro q near
        exact Bool.eq_false_iff.mpr (fun lit => looks (inStencil j q near lit))
      have dead := step_local rule dark
      rw [step_empty rule quiet,computed] at dead
      rw [dead] at alive
      contradiction

theorem evolve_view (rule : Rule) (quiet : rule false 0 = false) (period width : Nat)
    (two : 2 ≤ period) (room : width ≤ period) (left : Nat → Int) (pieces : Int → Config)
    (bounded : ∀ i t p, evolve rule t (pieces i) p = true → InStrip width (left t) p)
    (compatible : ∀ i t, step rule (configOr
      (place period i (evolve rule t (pieces i))) (place period (i+1) (evolve rule t (pieces (i+1))))) =
      configOr (step rule (place period i (evolve rule t (pieces i))))
        (step rule (place period (i+1) (evolve rule t (pieces (i+1))))))
    (t : Nat) :
    evolve rule t (view period (left 0) pieces) =
      view period (left t) (fun i => evolve rule t (pieces i)) := by
  induction t with
  | zero => rfl
  | succ t previous =>
    rw [evolve,previous]
    exact step_view rule quiet period width two room (left t) (left (t+1)) _
      (fun i p => bounded i t p) (fun i p => bounded i (t+1) p) (fun i => compatible i t)

end CVLab.IndexedStrips.Tight
