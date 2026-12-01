import CVLab.FrontierExterior

namespace CVLab

/-- A finite rectangle stored by rows, with no boundary convention. -/
abbrev Patch (width height : Nat) := Vector (Vector Bool width) height

namespace Patch

open CausalColumnSeam (step_three_columns verticalCount sideCount)

def sample (grid : Config) (width height : Nat) (origin : Point) : Patch width height :=
  .ofFn fun y => .ofFn fun x => grid (origin.1+(x.val : Int),origin.2+(y.val : Int))

def shrink (rule : Rule) {w h : Nat} (data : Patch (w+2) (h+2)) : Patch w h :=
  .ofFn fun y => .ofFn fun x =>
    let a := data[y.val]
    let b := data[y.val+1]
    let c := data[y.val+2]
    rule b[x.val+1]
      (tripleCount a[x.val] b[x.val] c[x.val] +
        (bit a[x.val+1] + bit c[x.val+1]) +
        tripleCount a[x.val+2] b[x.val+2] c[x.val+2])

theorem shrink_sample (rule : Rule) (grid : Config) (w h : Nat) (origin : Point) :
    shrink rule (sample grid (w+2) (h+2) origin) =
      sample (step rule grid) w h (origin.1+1,origin.2+1) := by
  rcases origin with ⟨x,y⟩
  apply Vector.ext
  intro i insideY
  apply Vector.ext
  intro j insideX
  simp only [shrink,sample,Vector.getElem_ofFn,Prod.fst,Prod.snd,Int.natCast_succ,Int.natCast_add,Int.natCast_one]
  rw [step_three_columns]
  simp only [verticalCount,sideCount]
  have west : x+1+(j : Int)-1 = x+(j : Int) := by omega
  have east : x+1+(j : Int)+1 = x+((j : Int)+2) := by omega
  have midX : x+1+(j : Int) = x+((j : Int)+1) := by omega
  have low : y+1+(i : Int)-1 = y+(i : Int) := by omega
  have up : y+1+(i : Int)+1 = y+((i : Int)+2) := by omega
  have midY : y+1+(i : Int) = y+((i : Int)+1) := by omega
  rw [west,east,midX,low,up,midY]
  rw [show (j : Int)+1+1 = (j : Int)+2 by omega,show (i : Int)+1+1 = (i : Int)+2 by omega]

/-- Each generation realizes every required intermediate cell once. The
    surrounding one-cell margin is discarded after the local updates. -/
def evolveInterior (rule : Rule) (w h : Nat) : (t : Nat) → Patch (w+2*t) (h+2*t) → Patch w h
  | 0, data => data
  | t+1, data => evolveInterior rule w h t (shrink rule data)

theorem evolveInterior_sample (rule : Rule) (w h t : Nat) (grid : Config) (origin : Point) :
    evolveInterior rule w h t (sample grid (w+2*t) (h+2*t) origin) =
      sample (evolve rule t grid) w h (origin.1+(t : Int),origin.2+(t : Int)) := by
  induction t generalizing grid origin with
  | zero => simp [evolveInterior,evolve]
  | succ t earlier =>
    rw [evolveInterior]
    change evolveInterior rule w h t (shrink rule (sample grid (w+2*t+2) (h+2*t+2) origin)) = _
    rw [shrink_sample,earlier]
    have generation : evolve rule t (step rule grid) = evolve rule (t+1) grid := by
      rw [show t+1 = 1+t by omega,evolve_add]
      rfl
    rw [generation]
    congr 1
    apply Prod.ext <;> simp only [Prod.fst,Prod.snd,Int.natCast_succ] <;> omega

/-- Number of local rule evaluations, counting one update per retained cell
    on each successive layer. -/
def updateCount (w h : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => (w+2*t)*(h+2*t)+updateCount w h t

theorem updateCount_bound (w h t : Nat) : updateCount w h t ≤ t*(w+2*t)*(h+2*t) := by
  induction t with
  | zero => simp [updateCount]
  | succ t earlier =>
    rw [updateCount]
    let cells := (w+2*t)*(h+2*t)
    have older : updateCount w h t ≤ t*cells := by simpa only [cells,Nat.mul_assoc] using earlier
    calc
      cells+updateCount w h t ≤ cells+t*cells := Nat.add_le_add_left older _
      _ = (t+1)*cells := by simp [Nat.add_mul,Nat.add_comm]
      _ ≤ (t+1)*(w+2*(t+1))*(h+2*(t+1)) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))

end Patch
end CVLab
