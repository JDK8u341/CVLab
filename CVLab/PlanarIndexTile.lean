import CVLab.PackedPlanarReplay

namespace CVLab.PlanarIndex

open PlanarRaster

/-! A finite, kernel-checked physical read head. All coordinates are
absolute on the infinite plane. No prescribed boundary trace is used. -/

def data (high : Bool) : List Point :=
  let x : Int := if high then -5 else -8
  [(x,1),(x,3),(x+1,4),(x+2,4),(x+3,1),(x+3,4),(x+4,2),(x+4,3),(x+4,4)]

def latch (high : Bool) : List Point :=
  if high then [(0,9),(0,10),(1,8),(1,11),(2,8),(2,10),(3,9)]
  else [(0,9),(0,10),(1,8),(1,10),(2,9)]

def clock (high : Bool) : List Point :=
  if high then [(8,10),(9,9),(9,10),(9,11),(10,9),(10,11),(10,12),
                (11,10),(11,11),(11,12),(12,10),(12,11)]
  else [(8,9),(8,10),(8,11),(9,9),(9,12),(10,9),(11,9),(12,10),(12,12)]

def tile (high on : Bool) : List Point :=
  (if on then data high else []) ++ (latch high ++ clock high)

def settled (high on : Bool) : List Point :=
  (if high then [(6,9),(6,10),(7,9),(7,10)] else []) ++
    if on then
      if high then [(0,10),(0,11),(1,10),(1,11)]
      else [(0,9),(0,10),(1,9),(1,10)]
    else []

def packetBox : PlanarRaster := ⟨(-10,-1),14,9⟩
def timerBox : PlanarRaster := ⟨(4,6),11,9⟩
def tileBox : PlanarRaster := ⟨(-10,-2),25,17⟩

def inBox (l r b t : Int) (p : Point) := decide (l ≤ p.1 ∧ p.1 ≤ r ∧ b ≤ p.2 ∧ p.2 ≤ t)

theorem data_init_bounds (high : Bool) (p : Point) (hit : p ∈ data high) :
    -8 ≤ p.1 ∧ p.1 ≤ -1 ∧ 1 ≤ p.2 ∧ p.2 ≤ 4 := by
  rcases p with ⟨x,y⟩
  cases high <;> simp [data] at hit <;> rcases hit with h | h | h | h | h | h | h | h | h <;>
    rcases h with ⟨rfl,rfl⟩ <;> omega

theorem clock_init_bounds (high : Bool) (p : Point) (hit : p ∈ clock high) :
    8 ≤ p.1 ∧ p.1 ≤ 12 ∧ 9 ≤ p.2 ∧ p.2 ≤ 12 := by
  rcases p with ⟨x,y⟩
  cases high <;> simp [clock] at hit <;>
    repeat (rcases hit with ⟨rfl,rfl⟩ | hit) <;>
    first | omega | (rcases hit with ⟨rfl,rfl⟩; omega)

theorem latch_clock_length (high : Bool) :
    (latch high).length + (clock high).length ≤ 19 := by
  cases high <;> decide

set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

theorem data_cycle (high : Bool) :
    evolve (rasterRule high) 4 (finitePattern (data high)) =
      shift (2,0) (finitePattern (data high)) := by
  rw [← translate_finitePattern]
  apply checksEvolution_sound (box:=packetBox)
  cases high <;> decide +kernel

theorem clock_cycle (high : Bool) :
    evolve (rasterRule high) 4 (finitePattern (clock high)) =
      shift (-2,0) (finitePattern (clock high)) := by
  rw [← translate_finitePattern]
  apply checksEvolution_sound (box:=timerBox)
  cases high <;> decide +kernel

theorem data_sweep (high : Bool) (t : Nat) (early : t ≤ 3) (p : Point)
    (hit : evolve (rasterRule high) t (finitePattern (data high)) p = true) :
    -8 ≤ p.1 ∧ p.1 ≤ 1 ∧ 1 ≤ p.2 ∧ p.2 ≤ 5 := by
  have h : packetBox.checksContained high 3 (data high) (inBox (-8) 1 1 5) = true := by
    cases high <;> decide +kernel
  exact of_decide_eq_true (checksContained_sound h t early p hit)

theorem clock_sweep (high : Bool) (t : Nat) (early : t ≤ 3) (p : Point)
    (hit : evolve (rasterRule high) t (finitePattern (clock high)) p = true) :
    6 ≤ p.1 ∧ p.1 ≤ 12 ∧ 8 ≤ p.2 ∧ p.2 ≤ 12 := by
  have h : timerBox.checksContained high 3 (clock high) (inBox 6 12 8 12) = true := by
    cases high <;> decide +kernel
  exact of_decide_eq_true (checksContained_sound h t early p hit)

theorem latch_fixed (high : Bool) :
    step (rasterRule high) (finitePattern (latch high)) = finitePattern (latch high) := by
  apply checksEvolution_sound (box:=⟨(-2,6),8,8⟩) (time:=1)
  cases high <;> decide +kernel

theorem tile_sweep (high on : Bool) (t : Nat) (early : t ≤ 26) (p : Point)
    (hit : evolve (rasterRule high) t (finitePattern (tile high on)) p = true) :
    -8 ≤ p.1 ∧ p.1 ≤ 12 ∧ 0 ≤ p.2 ∧ p.2 ≤ 12 := by
  have h : tileBox.checksContained high 26 (tile high on) (inBox (-8) 12 0 12) = true := by
    cases high <;> cases on <;> decide +kernel
  exact of_decide_eq_true (checksContained_sound h t early p hit)

theorem tile_settles (high on : Bool) :
    evolve (rasterRule high) 26 (finitePattern (tile high on)) = finitePattern (settled high on) := by
  apply checksEvolution_sound (box:=tileBox)
  cases high <;> cases on <;> decide +kernel

theorem settled_fixed (high on : Bool) :
    step (rasterRule high) (finitePattern (settled high on)) = finitePattern (settled high on) := by
  apply checksEvolution_sound (box:=⟨(-2,7),12,7⟩) (time:=1)
  cases high <;> cases on <;> decide +kernel

theorem marker (high on : Bool) :
    finitePattern (settled high on) (0,10) = on := by
  cases high <;> cases on <;> decide

end CVLab.PlanarIndex
