import CVLab.PeriodicEighthBand

namespace CVLab.PeriodicColumns

abbrev NinthRows := EighthRows × (Int → Bool)

def ninthSeed (row : Int → Bool) : NinthRows :=
  (eighthSeed row,fun _ => false)

def ninthTick (rule : Rule) (band : NinthRows) : NinthRows :=
  (eighthTick rule band.1,innerStep rule band.1.1.2 band.1.2 band.2)

def ninthReplay (rule : Rule) (row : Int → Bool) (t : Nat) : NinthRows :=
  iterate (ninthTick rule) t (ninthSeed row)

theorem ninth_prefix (rule : Rule) (row : Int → Bool) (t : Nat) :
    (ninthReplay rule row t).1 = eighthReplay rule row t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change eighthTick rule (ninthReplay rule row t).1 = eighthTick rule (eighthReplay rule row t)
    rw [ih]

theorem ninth_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int → Bool) (origin : Int) (t : Nat) (x : Int) :
    (ninthReplay rule row t).2 x = evolve rule t (rowSeed origin row) (x,origin-t+8) := by
  induction t generalizing x with
  | zero =>
    have different : origin+8 ≠ origin := by omega
    simp [ninthReplay,ninthSeed,iterate,evolve,rowSeed,beq_eq_false_iff_ne.mpr different]
  | succ t ih =>
    change innerStep rule (ninthReplay rule row t).1.1.2 (ninthReplay rule row t).1.2
      (ninthReplay rule row t).2 x = _
    rw [ninth_prefix,eighth_prefix,funext (seventh_exact rule supported row origin t),
      funext (eighth_exact rule supported row origin t),funext ih]
    have edge : origin-((t+1 : Nat) : Int)+8 = origin-t+7 := by omega
    rw [edge,evolve,← innerStep_planar]
    rw [show origin-(t : Nat)+7-1 = origin-t+6 by omega,
      show origin-(t : Nat)+7+1 = origin-t+8 by omega]

structure NinthColumn where
  outer : EighthColumn
  ninth : Bool
  deriving DecidableEq

def NinthRows.column (band : NinthRows) (x : Int) : NinthColumn :=
  ⟨band.1.column x,band.2 x⟩

def NinthColumn.next (rule : Rule) (l m r : NinthColumn) : NinthColumn :=
  ⟨EighthColumn.next rule l.outer m.outer r.outer,
    rule m.outer.eighth (bit l.outer.outer.seventh+bit m.outer.outer.seventh+bit r.outer.outer.seventh+
      bit l.outer.eighth+bit r.outer.eighth+bit l.ninth+bit m.ninth+bit r.ninth)⟩

theorem ninthTick_column (rule : Rule) (band : NinthRows) (x : Int) :
    (ninthTick rule band).column x =
      NinthColumn.next rule (band.column (x-1)) (band.column x) (band.column (x+1)) := rfl

end CVLab.PeriodicColumns
