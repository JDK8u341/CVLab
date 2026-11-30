import CVLab.LocalPolynomialEvolution

namespace CVLab.PeriodicColumns

abbrev Row (periodMinusOne : Nat) := Fin (periodMinusOne+1) → Bool
abbrev Signal (periodMinusOne : Nat) := Int → Row periodMinusOne

def residue (p : Nat) (x : Int) : Fin (p+1) :=
  ⟨(x % ((p+1 : Nat) : Int)).toNat, by
    have lo := Int.emod_nonneg x (b := ((p+1 : Nat) : Int)) (by omega)
    have hi := Int.emod_lt_of_pos x (b := ((p+1 : Nat) : Int)) (by omega)
    exact (Int.toNat_lt lo).mpr hi⟩

theorem residue_value (p : Nat) (x : Int) :
    ((residue p x).val : Int) = x % ((p+1 : Nat) : Int) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

theorem residue_repr (p : Nat) (i : Fin (p+1)) : residue p (i.val : Int) = i := by
  apply Fin.ext
  have bound := i.isLt
  have h := residue_value p (i.val : Int)
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at h
  omega

def translate (p : Nat) (i : Fin (p+1)) (dx : Int) : Fin (p+1) :=
  residue p ((i.val : Int)+dx)

theorem translate_residue (p : Nat) (x dx : Int) :
    translate p (residue p x) dx = residue p (x+dx) := by
  apply Fin.ext
  have h : ((translate p (residue p x) dx).val : Int) = ((residue p (x+dx)).val : Int) := by
    simp only [translate,residue_value,Int.emod_add_emod]
  omega

def place {p : Nat} (rows : Signal p) : Config :=
  fun q => rows q.2 (residue p q.1)

def sample {p : Nat} (grid : Config) : Signal p :=
  fun y i => grid (i.val,y)

theorem sample_place {p : Nat} (rows : Signal p) : sample (place rows) = rows := by
  funext y i
  change rows y (residue p i.val) = rows y i
  rw [residue_repr]

def Periodic (p : Nat) (grid : Config) : Prop :=
  ∀ x y : Int, grid (x+((p+1 : Nat) : Int),y) = grid (x,y)

theorem place_periodic {p : Nat} (rows : Signal p) : Periodic p (place rows) := by
  intro x y
  apply congrArg (rows y)
  apply Fin.ext
  change (residue p (x+((p+1 : Nat) : Int))).val = (residue p x).val
  have h := residue_value p (x+((p+1 : Nat) : Int))
  have h' := residue_value p x
  rw [Int.add_emod,Int.emod_self,Int.add_zero,Int.emod_emod] at h
  omega

private theorem repeat_period {p : Nat} {grid : Config} (periodic : Periodic p grid) (x y k : Int) :
    grid (x+((p+1 : Nat) : Int)*k,y) = grid (x,y) := by
  let m : Int := (p+1 : Nat)
  have forward (n : Nat) (pos : Int) : grid (pos+m*(n : Int),y) = grid (pos,y) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have loc : pos+m*((n+1 : Nat) : Int) = pos+m*(n : Int)+m := by
        simp only [Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one]
        omega
      rw [loc,periodic,ih]
  cases k with
  | ofNat n => exact forward n x
  | negSucc n =>
    have previous := forward (n+1) (x-m*((n+1 : Nat) : Int))
    have earlier : x-m*((n+1 : Nat) : Int)+m*((n+1 : Nat) : Int) = x := by omega
    rw [earlier] at previous
    have displacement : (Int.negSucc n) = -((n+1 : Nat) : Int) := rfl
    change grid (x+m*(Int.negSucc n),y) = _
    rw [displacement,Int.mul_neg,← Int.sub_eq_add_neg]
    exact previous.symm

theorem place_sample {p : Nat} (grid : Config) (agrees : Periodic p grid) :
    place (sample (p := p) grid) = grid := by
  funext q
  obtain ⟨x,y⟩ := q
  let m : Int := (p+1 : Nat)
  have pos : x % m + m * (x / m) = x := Int.emod_add_ediv x m
  have moved := repeat_period agrees (x % m) y (x / m)
  change grid (x % m + m*(x/m),y) = grid (x%m,y) at moved
  rw [pos] at moved
  change grid (((residue p x).val : Int),y) = grid (x,y)
  rw [residue_value]
  exact moved.symm

theorem periodic_iff {p : Nat} (grid : Config) :
    Periodic p grid ↔ ∃ rows : Signal p, place rows = grid :=
  ⟨fun h => ⟨sample grid,place_sample grid h⟩,fun ⟨rows,h⟩ => h ▸ place_periodic rows⟩

def tick {r : Rule} {p : Nat} (encoding : LocalPolynomialRule r) (rows : Signal p) : Signal p :=
  fun y col => encoding.formula.eval (fun d => rows (y+d.2) (translate p col d.1))

theorem tick_exact {r : Rule} {p : Nat} (encoding : LocalPolynomialRule r) (rows : Signal p) :
    place (tick encoding rows) = step r (place rows) := by
  funext q
  rw [← encoding.sound]
  apply BooleanPolynomial.eval_congr
  intro d _
  change rows (q.2+d.2) (translate p (residue p q.1) d.1) =
    rows (q.2+d.2) (residue p (q.1+d.1))
  rw [translate_residue]

theorem tick_counts {r : Rule} {p : Nat} (encoding : LocalPolynomialRule r) (rows : Signal p)
    (y : Int) (i : Fin (p+1)) :
    tick encoding rows y i = r (rows y i)
      (moore.filter fun d => rows (y+d.2) (translate p i d.1)).length := by
  have result := congrFun (tick_exact encoding rows) ((i.val : Int),y)
  change tick encoding rows y (residue p i.val) = r (rows y (residue p i.val))
    (moore.filter fun d => rows (y+d.2) (translate p i d.1)).length at result
  rw [residue_repr] at result
  exact result

def replay {r : Rule} {p : Nat} (encoding : LocalPolynomialRule r) : Nat → Signal p → Signal p
  | 0, rows => rows
  | t+1, rows => tick encoding (replay encoding t rows)

theorem replay_exact {r : Rule} {p : Nat} (encoding : LocalPolynomialRule r) (time : Nat) (rows : Signal p) :
    place (replay encoding time rows) = evolve r time (place rows) := by
  induction time with
  | zero => rfl
  | succ t ih => rw [replay,tick_exact,ih,evolve]

private theorem replay_first {r : Rule} {p : Nat} (encoding : LocalPolynomialRule r) (time : Nat) (rows : Signal p) :
    replay encoding time (tick encoding rows) = replay encoding (time+1) rows := by
  induction time with
  | zero => rfl
  | succ t ih =>
    change tick encoding (replay encoding t (tick encoding rows)) = _
    rw [ih]
    rfl

abbrev Band (p height : Nat) := Vector (Vector Bool (p+1)) height

def crop {p : Nat} (base : Int) (height : Nat) (rows : Signal p) : Band p height :=
  Vector.ofFn fun j => Vector.ofFn fun i => rows (base+(j.val : Int)) i

private def lookup {p height : Nat} (grid : Band p height) (j : Int) (i : Fin (p+1)) : Bool :=
  if h : 0 ≤ j ∧ j < (height : Int) then
    (grid[j.toNat]'((Int.toNat_lt h.1).mpr h.2))[i]
  else false

private theorem lookup_crop {p : Nat} (rows : Signal p) (base j : Int) (height : Nat) (i : Fin (p+1))
    (inside : 0 ≤ j ∧ j < (height : Int)) : lookup (crop base height rows) j i = rows (base+j) i := by
  rw [lookup,dif_pos inside]
  simp only [crop,Vector.getElem_ofFn,Int.toNat_of_nonneg inside.1]
  exact Vector.getElem_ofFn i.isLt

/-- Each round shares rows across the updates and discards the two outer
    rows when their values are no longer sufficient to compute a next row. -/
def advanceBand {r : Rule} {p h : Nat} (encoding : LocalPolynomialRule r) (grid : Band p (h+2)) : Band p h :=
  Vector.ofFn fun (j : Fin h) => Vector.ofFn fun i =>
    encoding.formula.eval (fun d => lookup grid ((j.val : Int)+1+d.2) (translate p i d.1))

theorem advanceBand_exact {r : Rule} {p : Nat} (encoding : LocalPolynomialRule r) (rows : Signal p)
    (base : Int) (height : Nat) :
    advanceBand encoding (crop (base-1) (height+2) rows) = crop base height (tick encoding rows) := by
  apply Vector.ext
  intro j valid
  apply Vector.ext
  intro col inRange
  let i : Fin (p+1) := ⟨col,inRange⟩
  simp only [advanceBand,crop,Vector.getElem_ofFn,tick]
  apply BooleanPolynomial.eval_congr
  intro d listed
  have near := encoding.stencil d listed
  change lookup (crop (base-1) (height+2) rows) ((j : Int)+1+d.2) (translate p i d.1) =
    rows (base+(j : Int)+d.2) (translate p i d.1)
  rw [lookup_crop _ _ _ _ _ (by omega)]
  rw [show base-1+((j : Int)+1+d.2) = base+(j : Int)+d.2 by omega]

def expandedHeight (height : Nat) : Nat → Nat
  | 0 => height
  | t+1 => expandedHeight height t + 2

theorem expandedHeight_exact (height time : Nat) : expandedHeight height time = height+2*time := by
  induction time with
  | zero => rfl
  | succ t ih => simp only [expandedHeight,ih,Nat.mul_succ,Nat.add_assoc]

def runBand {r : Rule} {p : Nat} (encoding : LocalPolynomialRule r) (height : Nat) :
    (time : Nat) → Band p (expandedHeight height time) → Band p height
  | 0, grid => grid
  | t+1, grid => runBand encoding height t (advanceBand encoding grid)

theorem runBand_exact {r : Rule} {p : Nat} (encoding : LocalPolynomialRule r)
    (base : Int) (height time : Nat) (rows : Signal p) :
    runBand encoding height time (crop (base-(time : Int)) (expandedHeight height time) rows) =
      crop base height (replay encoding time rows) := by
  induction time generalizing rows with
  | zero => simp [runBand,expandedHeight,replay]
  | succ t ih =>
    have loc : base-((t+1 : Nat) : Int) = base-(t : Int)-1 := by omega
    simp only [runBand,expandedHeight,loc,advanceBand_exact,ih,replay_first]

/-- Site updates in the shared vertical light cone for a requested band. -/
def rowUpdates (height : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => rowUpdates height t + expandedHeight height t

theorem rowUpdates_closed (height time : Nat) : rowUpdates height time + time = time*(height+time) := by
  induction time with
  | zero => simp [rowUpdates]
  | succ t ih =>
    calc
      rowUpdates height (t+1)+(t+1) = (rowUpdates height t+t)+(height+2*t+1) := by
        simp only [rowUpdates,expandedHeight_exact]
        omega
      _ = (t+1)*(height+(t+1)) := by
        rw [ih]
        simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
        omega

end CVLab.PeriodicColumns
