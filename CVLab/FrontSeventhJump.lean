import CVLab.FrontSeventhTable

namespace CVLab.FrontSeventh.Jump

open PeriodicColumns

def phase (t : Nat) : Fin 4 := ⟨(t-30)%4,by omega⟩

/-- The input is the maximal live interval containing x, or that interval
    clipped to the radius-t cone. No searches, recurrence or replay here. -/
def fromRun (high : Bool) (lo hi : Int) (t : Nat) (x : Int) : Bool :=
  let u := (lo-(x-t)).toNat
  let v := (x+t-hi).toNat
  if u < 10 ∧ v < 10 then (Table.bank high (phase t)).getLsbD (10*u+v)
  else false

/-- Every terminal case seen by a live central core reduces directly
    to one of the four clocks 30..33. The t mod 4 information is real:
    these are not four successive simulation steps at query time. -/
theorem reduce (high : Bool) (t : Nat) (x : Int) (late : 30 ≤ t)
    (u v : Nat) (lu : u < 10) (lv : v < 10) :
    (Table.bank high (phase t)).getLsbD (10*u+v) =
      read high t (liveInterval (x-t+u) (x+t-v)) x := by
  let cycles := (t-30)/4+3
  let n := 30+(phase t).val
  let s := 4*(cycles-min 3 cycles)
  have age : t = s+n := by dsimp [s,n,phase,cycles]; omega
  have room : x-t+u+18+8*(cycles : Int) ≤ x+t-v := by dsimp [cycles]; omega
  have ready : 4*cycles+1 ≤ t := by dsimp [cycles]; omega
  have trim := seventhReplay_trim high (x-t+u) (x+t-v) cycles t room ready
  change seventhReplay _ _ t =
    seventhReplay _ (liveInterval (x-t+u+s) (x+t-v-s)) (t-s) at trim
  rw [show x-t+u+s = x-n+u by omega,show x+t-v-s = x+n-v by omega,
    show t-s = n by omega] at trim
  rw [Table.bank_exact _ _ _ _ lu lv x,read,read,trim]

/-- For a single interval the table already works at age 30, even
    outside the seed. No claim that this threshold is minimal. -/
theorem interval (high : Bool) (lo hi : Int) (t : Nat) (x : Int) (late : 30 ≤ t)
    (order : lo ≤ hi) :
    fromRun high lo hi t x = read high t (liveInterval lo hi) x := by
  let u := (lo-(x-t)).toNat
  let v := (x+t-hi).toNat
  change (if u < 10 ∧ v < 10 then _ else _) = _
  split
  · rename_i tight
    rw [reduce high t x late u v tight.1 tight.2]
    apply read_agrees
    intro z l r
    simp only [liveInterval,decide_eq_decide,u,v]
    omega
  · symm
    apply Bool.eq_false_iff.mpr
    intro yes
    let w := (hi-lo+1).toNat
    have positive : 0 < w := by dsimp [w]; omega
    have m := SeventhTerminal.interval_support high lo w t x positive (by omega)
      (by rw [show lo+w-1 = hi by dsimp [w]; omega]; exact yes)
    dsimp [u,v,w] at *
    omega

theorem fromRun_exact (high : Bool) {row : Int → Bool} (r : FrontPair.Run row)
    (t : Nat) (x : Int) (late : 77 ≤ t) (inside : r.lo ≤ x ∧ x ≤ r.hi) :
    fromRun high r.lo r.hi t x = read high t row x := by
  rw [interval high _ _ _ _ (by omega) (by omega)]
  exact (isolated high r t late x inside).symm

def Core (row : Int → Bool) (t : Nat) (x : Int) : Prop :=
  ∀ z, x-(t : Int)+9 ≤ z → z ≤ x+t-9 → row z = true

/-- The caller supplies one range-AND bit. If it passes, start exactly
    nine cells from either end of the cone. This also covers infinite
    rows, half-lines, and a run wider than the entire cone. -/
def withCore (high : Bool) (row : Int → Bool) (t : Nat) (x : Int) (late : 77 ≤ t)
    (clear : Bool) (valid : clear = true ↔ Core row t x) : Bool :=
  if yes : clear = true then
    match FrontStream.locate row t x (t-8) (by omega)
        (fun z lo hi => valid.mp yes z (by omega) (by omega)) with
    | .dead _ => false
    | .live r _ => fromRun high r.lo r.hi t x
  else false

theorem withCore_exact (high : Bool) (row : Int → Bool) (t : Nat) (x : Int) (late : 77 ≤ t)
    (clear : Bool) (valid : clear = true ↔ Core row t x) :
    withCore high row t x late clear valid =
      evolve (planarRule high) t (rowSeed 0 row) (x,-(t : Int)+6) := by
  rw [← read_planar]
  unfold withCore
  split
  · rename_i yes
    rw [← read_agrees high t (FrontStream.clipped row t x) row x
      (fun z l r => if_pos ⟨l,r⟩)]
    split
    · rename_i dead _
      have lit : FrontStream.clipped row t x x = true :=
        (if_pos (by omega : x-(t : Int) ≤ x ∧ x ≤ x+t)).trans (valid.mp yes x (by omega) (by omega))
      exact False.elim (Bool.false_ne_true (dead.symm.trans lit))
    · rename_i run inside _
      exact fromRun_exact high run t x late inside
  · rename_i no
    symm
    apply Bool.eq_false_iff.mpr
    exact fun lit => no (valid.mpr (central_of_live high t late row x lit))

end CVLab.FrontSeventh.Jump
