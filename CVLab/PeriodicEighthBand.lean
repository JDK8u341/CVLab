import CVLab.PeriodicSeventhBand

namespace CVLab.PeriodicColumns

abbrev EighthRows := SeventhRows × (Int → Bool)

def eighthSeed (row : Int → Bool) : EighthRows :=
  (seventhSeed row, fun _ => false)

def eighthTick (rule : Rule) (band : EighthRows) : EighthRows :=
  (seventhTick rule band.1, innerStep rule band.1.1.2 band.1.2 band.2)

def eighthReplay (rule : Rule) (row : Int → Bool) (t : Nat) : EighthRows :=
  iterate (eighthTick rule) t (eighthSeed row)

theorem eighth_prefix (rule : Rule) (row : Int → Bool) (t : Nat) :
    (eighthReplay rule row t).1 = seventhReplay rule row t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change seventhTick rule (eighthReplay rule row t).1 = seventhTick rule (seventhReplay rule row t)
    rw [ih]

theorem eighth_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int → Bool) (origin : Int) (t : Nat) (x : Int) :
    (eighthReplay rule row t).2 x = evolve rule t (rowSeed origin row) (x,origin-t+7) := by
  induction t generalizing x with
  | zero =>
    have different : origin+7 ≠ origin := by omega
    simp [eighthReplay,eighthSeed,iterate,evolve,rowSeed,beq_eq_false_iff_ne.mpr different]
  | succ t ih =>
    change innerStep rule (eighthReplay rule row t).1.1.2 (eighthReplay rule row t).1.2
      (eighthReplay rule row t).2 x = _
    rw [eighth_prefix,seventh_prefix,funext (sixth_exact rule supported row origin t),
      funext (seventh_exact rule supported row origin t),funext ih]
    have edge : origin-((t+1 : Nat) : Int)+7 = origin-t+6 := by omega
    rw [edge,evolve,← innerStep_planar]
    rw [show origin-(t : Nat)+6-1 = origin-t+5 by omega,
      show origin-(t : Nat)+6+1 = origin-t+7 by omega]

structure EighthColumn where
  outer : SeventhColumn
  eighth : Bool
  deriving DecidableEq

def EighthRows.column (band : EighthRows) (x : Int) : EighthColumn :=
  ⟨band.1.column x,band.2 x⟩

def EighthColumn.next (rule : Rule) (l m r : EighthColumn) : EighthColumn :=
  ⟨SeventhColumn.next rule l.outer m.outer r.outer,
    rule m.outer.seventh (bit l.outer.outer.sixth+bit m.outer.outer.sixth+bit r.outer.outer.sixth+
      bit l.outer.seventh+bit r.outer.seventh+bit l.eighth+bit m.eighth+bit r.eighth)⟩

theorem eighthTick_column (rule : Rule) (band : EighthRows) (x : Int) :
    (eighthTick rule band).column x =
      EighthColumn.next rule (band.column (x-1)) (band.column x) (band.column (x+1)) := rfl

/-- Exact evaluation of an eighth-line column in its finite cone. -/
def eighthCone (rule : Rule) (row : Int → Bool) (t : Nat) (x : Int) : EighthColumn :=
  runColumnCone (EighthColumn.next rule) t (Vector.ofFn fun i =>
    ⟨⟨⟨FifthColumn.seed (row (x-t+i.val)),false⟩,false⟩,false⟩)

theorem eighthCone_exact (rule : Rule) (row : Int → Bool) (t : Nat) (x : Int) :
    eighthCone rule row t x = (eighthReplay rule row t).column x :=
  runColumnCone_exact (eighthTick rule) EighthRows.column (EighthColumn.next rule)
    (eighthTick_column rule) t (eighthSeed row) x

theorem eighthCone_planar (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int → Bool) (origin : Int) (t : Nat) (x : Int) :
    (eighthCone rule row t x).eighth = evolve rule t (rowSeed origin row) (x,origin-t+7) := by
  rw [eighthCone_exact]
  exact eighth_exact rule supported row origin t x

theorem eighth_above (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int → Bool) (origin : Int) (t : Nat) (x : Int) :
    (eighthReplay rule row t).2 x = evolve rule t (rowSeed origin row) (x,origin+t-7) := by
  rw [rowSeed_evolve_reflect rule origin row t (x,origin+t-7)]
  change _ = evolve rule t (rowSeed (-origin) row) (x,-(origin+(t : Int)-7))
  rw [show -(origin+(t : Int)-7) = -origin-(t : Int)+7 by omega]
  exact eighth_exact rule supported row (-origin) t x

end CVLab.PeriodicColumns
