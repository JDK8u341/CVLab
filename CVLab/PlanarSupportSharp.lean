import CVLab.PlanarSupportGate
import CVLab.PeriodicFront

namespace CVLab.PlanarSupport

/-! Sharpness at *all* ages in the shallow sector and on the diagonal.
The first witness changes width with age. The second is a single glider. -/

private theorem enough (r : Rule) (supported : r = life ∨ r = highLife)
    (p q : Int) (pos : 0 ≤ p) (ord : p ≤ q) (t : Nat) (b : Int) (h : budget p q t ≤ b) :
    Works r p q t b := by
  intro a X fit x y lit
  have := bound r supported p q pos ord _ _ fit t x y lit
  omega

/-- A horizontal bar of 2t+1 cells attains the bound at any requested
    age, independently of the slope in the shallow sector. -/
theorem exact_shallow (r : Rule) (supported : r = life ∨ r = highLife)
    (p q : Int) (pos : 0 ≤ p) (low : 2*p ≤ q) (t : Nat) (b : Int) :
    Works r p q t b ↔ (q-p)*(t : Int) ≤ b := by
  constructor
  · intro claim
    let row := fun x : Int => decide (-(t : Int) ≤ x ∧ x ≤ (t : Int))
    have initial : Above p q ((q-p)*(t : Int)) (PeriodicColumns.rowSeed t row) := by
      intro x y active
      simp only [PeriodicColumns.rowSeed,row,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at active
      have lower := Int.mul_le_mul_of_nonneg_left active.2.1 pos
      rw [Int.mul_neg] at lower
      rw [active.1,Int.sub_mul]
      omega
    have live := (PeriodicColumns.rowSeed_front r supported t row t 0).mpr (by
      intro x lo hi
      exact decide_eq_true (by omega))
    have := claim _ _ initial _ _ live
    simp at this
    omega
  · intro h
    apply enough r supported p q pos (by omega) t b
    rw [shallow_budget p q t pos low]
    exact h

private def ship := finitePattern [(0,0),(0,1),(1,-1),(1,0),(2,1)]

private def swap (d : Point) := (d.2,d.1)

private theorem ship_cycle (r : Rule) (supported : r = life ∨ r = highLife) :
    evolve r 2 ship = shift (0,-1) (ship ∘ swap) := by
  let phase : List Point := [(0,-1),(0,0),(0,1),(1,-1),(2,0)]
  have first : step r ship = finitePattern phase := by
    apply certify_step r _ (0,-1) 3 3
    all_goals rcases supported with rfl | rfl <;> decide
  let next : List Point := [(0,-1),(1,-1),(-1,0),(0,0),(1,1)]
  have second : step r (finitePattern phase) = finitePattern next := by
    apply certify_step r _ (0,-1) 3 3
    all_goals rcases supported with rfl | rfl <;> decide
  change step r (step r ship) = _
  rw [first,second]
  funext ⟨x,y⟩
  apply Bool.eq_iff_iff.mpr
  simp [ship,next,shift,swap,sub,finitePattern]
  omega

private theorem reach (r : Rule) (supported : r = life ∨ r = highLife) (t : Nat) :
    ∃ x y : Int, evolve r t ship (x,y) = true ∧ x+y = -((((t+1)/2 : Nat) : Int)) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    match t with
    | 0 => exact ⟨0,0,rfl,by decide⟩
    | 1 =>
      refine ⟨0,-1,?_,by decide⟩
      rcases supported with rfl | rfl <;> decide
    | t+2 =>
      obtain ⟨x,y,live,edge⟩ := ih t (by omega)
      refine ⟨y,x-1,?_,by omega⟩
      rw [Nat.add_comm t 2,evolve_add,ship_cycle r supported,evolve_shift,
        evolve_reindex r swap (fun _ _ => rfl) (by decide +kernel)]
      change evolve r t ship (x-1-(-1),y-0) = true
      simpa only [show x-1-(-1) = x by omega,Int.sub_zero] using live

/-- This phase of the glider attains the odd as well as the even
    diagonal support bound, for both rules. -/
theorem exact_diagonal (r : Rule) (supported : r = life ∨ r = highLife)
    (p : Int) (pos : 0 ≤ p) (t : Nat) (b : Int) :
    Works r p p t b ↔ p*(((t+1)/2 : Nat) : Int) ≤ b := by
  constructor
  · intro claim
    have initial : Above p p 0 ship := by
      intro x y live
      simp [ship,finitePattern] at live
      have h := Int.mul_le_mul_of_nonneg_left (show 0 ≤ x+y by omega) pos
      simpa only [Int.mul_zero,Int.mul_add] using h
    obtain ⟨x,y,live,edge⟩ := reach r supported t
    have h := claim 0 _ initial x y live
    rw [← Int.mul_add,edge,Int.mul_neg] at h
    omega
  · intro h
    apply enough r supported p p pos (by omega) t b
    rw [steep_budget p p t pos (by omega),show 2*p-p = p by omega,← Int.mul_add,
      show ((t/2 : Nat) : Int)+((t%2 : Nat) : Int) = (((t+1)/2 : Nat) : Int) by omega]
    exact h

end CVLab.PlanarSupport
