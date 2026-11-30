import CVLab.Dynamics

namespace CVLab.UniformRows

abbrev Signal := Int → Bool

def place (row : Signal) : Config := fun p => row p.2

def lifeLaw (a b c : Bool) : Bool := Bool.xor (Bool.xor (Bool.xor a b) c) (a && b && c)
def highLifeLaw (a b c : Bool) : Bool := Bool.xor (Bool.xor (Bool.xor a b) c) (a && c)

def law (high : Bool) (a b c : Bool) : Bool :=
  if high then highLifeLaw a b c else lifeLaw a b c

def tick (high : Bool) (row : Signal) : Signal :=
  fun y => law high (row (y-1)) (row y) (row (y+1))

def replay (high : Bool) : Nat → Signal → Signal
  | 0, row => row
  | n+1, row => tick high (replay high n row)

theorem neighbors (row : Signal) (x y : Int) :
    neighborCount (place row) (x,y) = 3*bit (row (y-1)) + 2*bit (row y) + 3*bit (row (y+1)) := by
  unfold neighborCount
  rw [← List.countP_eq_length_filter]
  simp only [moore,List.countP_cons,List.countP_nil,place,add,Prod.snd,Int.add_zero,Int.add_neg_eq_sub]
  change 0 + bit (row (y+1)) + bit (row (y+1)) + bit (row (y+1)) + bit (row y) + bit (row y) +
      bit (row (y-1)) + bit (row (y-1)) + bit (row (y-1)) =
    3*bit (row (y-1)) + 2*bit (row y) + 3*bit (row (y+1))
  omega

theorem local_exact (high a b c : Bool) :
    (if high then highLife else life) b (3*bit a+2*bit b+3*bit c) = law high a b c := by
  cases high <;> cases a <;> cases b <;> cases c <;> decide +kernel

theorem wolfram_code (high a b c : Bool) :
    law high a b c = (if high then 54 else 22 : Nat).testBit (4*bit a+2*bit b+bit c) := by
  cases high <;> cases a <;> cases b <;> cases c <;> decide +kernel

theorem step_exact (high : Bool) (row : Signal) :
    step (if high then highLife else life) (place row) = place (tick high row) := by
  funext p
  obtain ⟨x,y⟩ := p
  change (if high then highLife else life) (row y) (neighborCount (place row) (x,y)) = _
  rw [neighbors]
  exact local_exact high (row (y-1)) (row y) (row (y+1))

/-- Horizontally constant configurations evolve within the row algebra
    at all times on the unrestricted plane. -/
theorem replay_exact (high : Bool) (row : Signal) (time : Nat) :
    evolve (if high then highLife else life) time (place row) = place (replay high time row) := by
  induction time with
  | zero => rfl
  | succ t ih => rw [evolve,ih,step_exact]; rfl

def xorRows (a b : Signal) : Signal := fun y => Bool.xor (a y) (b y)

theorem nonlinear (high : Bool) :
    ¬ ∀ a b, tick high (xorRows a b) =
      xorRows (xorRows (tick high a) (tick high b)) (tick high (fun _ => false)) := by
  intro preserving
  cases high
  · have broken := congrFun (preserving (fun y => decide (y = -1 ∨ y = 0)) (fun y => decide (y = 1))) 0
    exact (by decide : false ≠ true) broken
  · have broken := congrFun (preserving (fun y => decide (y = -1)) (fun y => decide (y = 1))) 0
    exact (by decide : true ≠ false) broken

def pulse (origin : Int) : Signal := fun y => decide (y = origin)

theorem pulse_front (high : Bool) (origin : Int) (time : Nat) :
    replay high time (pulse origin) (origin+(time : Int)) = true ∧
      ∀ y, origin+(time : Int) < y → replay high time (pulse origin) y = false := by
  induction time with
  | zero =>
    constructor
    · simp [replay,pulse]
    · intro y far
      simp [replay,pulse,show y ≠ origin by omega]
  | succ t ih =>
    let front := origin+(t : Int)
    let next := origin+((t+1 : Nat) : Int)
    have found : next-1 = front := by dsimp [front,next]; omega
    constructor
    · change law high (replay high t (pulse origin) (next-1)) (replay high t (pulse origin) next)
        (replay high t (pulse origin) (next+1)) = true
      rw [found,ih.1,ih.2 next (by omega),ih.2 (next+1) (by omega)]
      cases high <;> rfl
    · intro y far
      change next < y at far
      change law high (replay high t (pulse origin) (y-1)) (replay high t (pulse origin) y)
        (replay high t (pulse origin) (y+1)) = false
      rw [ih.2 (y-1) (by omega),ih.2 y (by omega),ih.2 (y+1) (by omega)]
      cases high <;> rfl

private theorem vacuum (high : Bool) (time : Nat) : replay high time (fun _ => false) = fun _ => false := by
  induction time with
  | zero => rfl
  | succ t ih =>
    rw [replay,ih]
    funext y
    cases high <;> rfl

/-- The radius grows at one row per step even on the invariant row
    subspace. Looking only at a smaller fixed input window loses information. -/
theorem radius_necessary (high : Bool) (time radius : Nat) (smaller : radius < time) :
    ∃ a b : Signal, (∀ y : Int, -(radius : Int) ≤ y → y ≤ (radius : Int) → a y = b y) ∧
      replay high time a 0 ≠ replay high time b 0 := by
  refine ⟨pulse (-(time : Int)),fun _ => false,?_,?_⟩
  · intro y above _
    simp [pulse,show y ≠ -(time : Int) by omega]
  · have live := (pulse_front high (-(time : Int)) time).1
    rw [show -(time : Int)+(time : Int) = 0 by omega] at live
    rw [live,vacuum]
    decide

end CVLab.UniformRows
