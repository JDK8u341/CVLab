import CVLab.PeriodicSixthBand

namespace CVLab.PeriodicColumns

abbrev SeventhRows := SixthRows × (Int → Bool)

def seventhSeed (row : Int → Bool) : SeventhRows :=
  (sixthSeed row, fun _ => false)

def seventhTick (rule : Rule) (band : SeventhRows) : SeventhRows :=
  (sixthTick rule band.1, innerStep rule band.1.1.2 band.1.2 band.2)

def seventhReplay (rule : Rule) (row : Int → Bool) (t : Nat) : SeventhRows :=
  iterate (seventhTick rule) t (seventhSeed row)

theorem seventh_prefix (rule : Rule) (row : Int → Bool) (t : Nat) :
    (seventhReplay rule row t).1 = sixthReplay rule row t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change sixthTick rule (seventhReplay rule row t).1 = sixthTick rule (sixthReplay rule row t)
    rw [ih]

theorem seventh_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int → Bool) (origin : Int) (t : Nat) (x : Int) :
    (seventhReplay rule row t).2 x = evolve rule t (rowSeed origin row) (x,origin-t+6) := by
  induction t generalizing x with
  | zero =>
    have different : origin+6 ≠ origin := by omega
    simp [seventhReplay,seventhSeed,iterate,evolve,rowSeed,beq_eq_false_iff_ne.mpr different]
  | succ t ih =>
    change innerStep rule (seventhReplay rule row t).1.1.2 (seventhReplay rule row t).1.2
      (seventhReplay rule row t).2 x = _
    rw [seventh_prefix,sixth_prefix,funext (fifth_exact rule supported row origin t),
      funext (sixth_exact rule supported row origin t),funext ih]
    have edge : origin-((t+1 : Nat) : Int)+6 = origin-t+5 := by omega
    rw [edge,evolve,← innerStep_planar]
    rw [show origin-(t : Nat)+5-1 = origin-t+4 by omega,
      show origin-(t : Nat)+5+1 = origin-t+6 by omega]

structure SeventhColumn where
  outer : SixthColumn
  seventh : Bool
  deriving DecidableEq

def SeventhRows.column (band : SeventhRows) (x : Int) : SeventhColumn :=
  ⟨band.1.column x,band.2 x⟩

def SeventhColumn.next (rule : Rule) (l m r : SeventhColumn) : SeventhColumn :=
  ⟨SixthColumn.next rule l.outer m.outer r.outer,
    rule m.outer.sixth (bit l.outer.outer.fifth+bit m.outer.outer.fifth+bit r.outer.outer.fifth+
      bit l.outer.sixth+bit r.outer.sixth+bit l.seventh+bit m.seventh+bit r.seventh)⟩

theorem seventhTick_column (rule : Rule) (band : SeventhRows) (x : Int) :
    (seventhTick rule band).column x =
      SeventhColumn.next rule (band.column (x-1)) (band.column x) (band.column (x+1)) := rfl

/-- Exact evaluation of a seventh-line column in its finite cone. -/
def seventhCone (rule : Rule) (row : Int → Bool) (t : Nat) (x : Int) : SeventhColumn :=
  runColumnCone (SeventhColumn.next rule) t (Vector.ofFn fun i =>
    ⟨⟨FifthColumn.seed (row (x-t+i.val)),false⟩,false⟩)

theorem seventhCone_exact (rule : Rule) (row : Int → Bool) (t : Nat) (x : Int) :
    seventhCone rule row t x = (seventhReplay rule row t).column x :=
  runColumnCone_exact (seventhTick rule) SeventhRows.column (SeventhColumn.next rule)
    (seventhTick_column rule) t (seventhSeed row) x

theorem seventhCone_planar (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int → Bool) (origin : Int) (t : Nat) (x : Int) :
    (seventhCone rule row t x).seventh = evolve rule t (rowSeed origin row) (x,origin-t+6) := by
  rw [seventhCone_exact]
  exact seventh_exact rule supported row origin t x

theorem seventh_above (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int → Bool) (origin : Int) (t : Nat) (x : Int) :
    (seventhReplay rule row t).2 x = evolve rule t (rowSeed origin row) (x,origin+t-6) := by
  rw [rowSeed_evolve_reflect rule origin row t (x,origin+t-6)]
  change _ = evolve rule t (rowSeed (-origin) row) (x,-(origin+(t : Int)-6))
  rw [show -(origin+(t : Int)-6) = -origin-(t : Int)+6 by omega]
  exact seventh_exact rule supported row (-origin) t x

end CVLab.PeriodicColumns
