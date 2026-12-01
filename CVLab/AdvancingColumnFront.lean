import CVLab.CausalColumnSeam

namespace CVLab.CausalColumnSeam

/-- The fixed exterior contributes a center bit and a count from the
    five neighbors on the exterior side of the advancing column. -/
abbrev FrontierSupply := Nat → Int → Bool × Nat

def frontierSupply (reference : Nat → Config) : FrontierSupply := fun age row =>
  let h := (age : Int)+1
  let exterior (p : Point) := reference age (p.1+h,p.2)
  (exterior (0,row),maskedNeighborCount (fun p => !decide (p.1 < 0)) exterior (0,row))

def frontierUpdate (rule : Rule) (supply : Int → Bool × Nat) (line : Int → Bool) (y : Int) : Bool :=
  rule (supply y).1 (tripleCount (line (y-1)) (line y) (line (y+1)) + (supply y).2)

/-- An exact one-dimensional recursion along the first arrival front. -/
def marchFront (rule : Rule) (supply : FrontierSupply) (clock : Nat) :
    Nat → (Int → Bool) → Int → Bool
  | 0, line => line
  | n+1, line => frontierUpdate rule (supply (clock+n)) (marchFront rule supply clock n line)

theorem marchFront_concat (rule : Rule) (supply : FrontierSupply) (clock first later : Nat) (line : Int → Bool) :
    marchFront rule supply clock (first+later) line =
      marchFront rule supply (clock+first) later (marchFront rule supply clock first line) := by
  induction later with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ]
    change frontierUpdate rule (supply (clock+(first+n))) (marchFront rule supply clock (first+n) line) =
      frontierUpdate rule (supply (clock+first+n)) (marchFront rule supply (clock+first) n
        (marchFront rule supply clock first line))
    rw [Nat.add_assoc,ih]

private theorem exterior_agrees (rule : Rule) (line other : Int → Bool) (west east : Config)
    (age : Nat) (p : Point) (ahead : (age : Int) < p.1) :
    evolve rule age (ContiguousSeam.paste line west east) p =
      evolve rule age (ContiguousSeam.paste other west east) p := by
  apply evolve_local
  intro q inCone
  have pos : 0 < q.1 := by omega
  simp [ContiguousSeam.paste,pos,show ¬ q.1 < 0 by omega]

theorem front_one (rule : Rule) (line other : Int → Bool) (west east : Config)
    (age : Nat) (row : Int) :
    evolve rule (age+1) (ContiguousSeam.paste line west east) ((age : Int)+1,row) =
      frontierUpdate rule (frontierSupply (fun t => evolve rule t (ContiguousSeam.paste other west east)) age)
        (fun j => evolve rule age (ContiguousSeam.paste line west east) (age,j)) row := by
  let frontier (j : Int) := evolve rule age (ContiguousSeam.paste line west east) (age,j)
  let dx : Point := ((age : Int)+1,0)
  let ext (p : Point) := evolve rule age (ContiguousSeam.paste other west east) (p.1+dx.1,p.2)
  let next := selectSites (fun p => decide (p.1 < 0)) (fun p => frontier p.2) ext
  have result : frontierUpdate rule (frontierSupply (fun t => evolve rule t (ContiguousSeam.paste other west east)) age)
      frontier row = seamReadout rule frontier ext row := by
    rw [seamReadout_formula]
    rfl
  rw [result,evolve]
  have shifted := congrFun (step_shift rule next dx) ((age : Int)+1,row)
  change step rule (shift dx next) ((age : Int)+1,row) = step rule next (sub ((age : Int)+1,row) dx) at shifted
  rw [show sub ((age : Int)+1,row) dx = (0,row) by simp [dx,sub]] at shifted
  change _ = seamReadout rule frontier ext row at shifted
  rw [← shifted]
  apply step_local
  intro q near
  by_cases lead : q.1 = (age : Int)
  · have low : q.1-((age : Int)+1) < 0 := by omega
    simp only [shift,sub,dx,next,selectSites,Prod.fst,Prod.snd,decide_eq_true low,if_true,Int.sub_zero,frontier]
    exact congrArg (fun x : Int => evolve rule age (ContiguousSeam.paste line west east) (x,q.2)) lead
  · have great : (age : Int) < q.1 := by omega
    have nonneg : ¬ q.1-((age : Int)+1) < 0 := by omega
    simp only [shift,sub,dx,next,selectSites,Prod.fst,Prod.snd,decide_eq_false nonneg,Bool.false_eq_true,
      if_false,ext,Int.sub_zero,Int.sub_add_cancel]
    exact exterior_agrees rule line other west east age q great

/-- A single reference trajectory supplies all the exterior reads for
    every possible initial column. The reference column is arbitrary. -/
theorem advance_exact (rule : Rule) (line reference : Int → Bool) (west east : Config) (time : Nat) :
    marchFront rule (frontierSupply (fun n => evolve rule n (ContiguousSeam.paste reference west east))) 0 time line =
      fun y => evolve rule time (ContiguousSeam.paste line west east) (time,y) := by
  induction time with
  | zero =>
    funext y
    simp [marchFront,evolve,ContiguousSeam.paste]
  | succ t ih =>
    funext y
    rw [marchFront,Nat.zero_add,ih,show ((t+1 : Nat) : Int) = (t : Int)+1 by simp]
    exact (front_one rule line reference west east t y).symm

private theorem get_ofFn (f : Fin n → α) (i : Fin n) : (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = _
  simp only [Vector.getElem_ofFn]

private def slot (height : Nat) (i : Fin height) (advance : Fin 3) : Fin (height+2) :=
  ⟨i.val+advance.val,by have a := i.isLt; have b := advance.isLt; omega⟩

private def bufferStep (rule : Rule) (supply : Int → Bool × Nat) (height : Nat) (origin : Int)
    (past : Vector Bool (height+2)) : Vector Bool height :=
  .ofFn fun i =>
    let (center,count) := supply (origin+i.val)
    rule center (tripleCount (past.get (slot height i 0)) (past.get (slot height i 1))
      (past.get (slot height i 2)) + count)

/-- Execute only the rows that can reach the requested final interval.
    For a fixed exterior this uses a one-dimensional shrinking buffer. -/
def bufferFront (rule : Rule) (supply : FrontierSupply) (clock : Nat) :
    (time height : Nat) → Int → (Int → Bool) → Vector Bool height
  | 0, _, origin, line => .ofFn fun i => line (origin+i.val)
  | t+1, height, origin, line =>
    bufferStep rule (supply (clock+t)) height origin (bufferFront rule supply clock t (height+2) (origin-1) line)

theorem bufferFront_exact (rule : Rule) (supply : FrontierSupply) (clock time height : Nat)
    (origin : Int) (line : Int → Bool) (i : Fin height) :
    (bufferFront rule supply clock time height origin line).get i =
      marchFront rule supply clock time line (origin+i.val) := by
  induction time generalizing height origin with
  | zero => simp only [bufferFront,get_ofFn,marchFront]
  | succ t ih =>
    simp only [bufferFront,bufferStep,get_ofFn,ih]
    rw [marchFront]
    unfold frontierUpdate
    have atSlot (j : Fin 3) : origin-1+((slot height i j).val : Int) = origin+i.val+j.val-1 := by
      simp only [slot,Fin.val_mk,Int.natCast_add]
      omega
    rw [atSlot,atSlot,atSlot]
    have d₀ : ((0 : Fin 3).val : Int) = 0 := by decide
    have d₁ : ((1 : Fin 3).val : Int) = 1 := by decide
    have d₂ : ((2 : Fin 3).val : Int) = 2 := by decide
    simp only [d₀,d₁,d₂,Int.add_zero,Int.add_sub_cancel,
      show origin+(i.val : Int)+2-1 = origin+(i.val : Int)+1 by omega]

theorem bufferFront_planar_exact (rule : Rule) (line reference : Int → Bool) (west east : Config)
    (time height : Nat) (origin : Int) (i : Fin height) :
    (bufferFront rule (frontierSupply (fun t => evolve rule t (ContiguousSeam.paste reference west east)))
      0 time height origin line).get i =
      evolve rule time (ContiguousSeam.paste line west east) (time,origin+i.val) := by
  rw [bufferFront_exact,advance_exact]

def frontUpdates : Nat → Nat → Nat
  | 0, _ => 0
  | t+1, h => h+frontUpdates t (h+2)

theorem frontUpdates_exact (time height : Nat) :
    frontUpdates time height + time = time*(height+time) := by
  induction time generalizing height with
  | zero => simp [frontUpdates]
  | succ t ih =>
    have statement := ih (height+2)
    simp only [frontUpdates,Nat.succ_mul,Nat.mul_add,Nat.mul_one] at *
    omega

end CVLab.CausalColumnSeam
