import CVLab.PeriodicFifthRunProgram

namespace CVLab.PeriodicColumns

abbrev SixthRows := FifthRows × (Int → Bool)

def sixthSeed (row : Int → Bool) : SixthRows :=
  (fifthSeed row,fun _ => false)

def sixthTick (rule : Rule) (band : SixthRows) : SixthRows :=
  (fifthTick rule band.1,innerStep rule band.1.1.2 band.1.2 band.2)

def sixthReplay (rule : Rule) (row : Int → Bool) (t : Nat) : SixthRows :=
  iterate (sixthTick rule) t (sixthSeed row)

theorem sixth_prefix (rule : Rule) (row : Int → Bool) (t : Nat) :
    (sixthReplay rule row t).1 = fifthReplay rule row t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change fifthTick rule (sixthReplay rule row t).1 = fifthTick rule (fifthReplay rule row t)
    rw [ih]

theorem sixth_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int → Bool) (origin : Int) (t : Nat) (x : Int) :
    (sixthReplay rule row t).2 x = evolve rule t (rowSeed origin row) (x,origin-t+5) := by
  induction t generalizing x with
  | zero =>
    have different : origin+5 ≠ origin := by omega
    simp [sixthReplay,sixthSeed,iterate,evolve,rowSeed,beq_eq_false_iff_ne.mpr different]
  | succ t ih =>
    change innerStep rule (sixthReplay rule row t).1.1.2 (sixthReplay rule row t).1.2
      (sixthReplay rule row t).2 x = _
    rw [sixth_prefix,fifth_prefix,funext (fourth_exact rule supported row origin t),
      funext (fifth_exact rule supported row origin t),funext ih]
    have edge : origin-((t+1 : Nat) : Int)+5 = origin-t+4 := by omega
    rw [edge,evolve,← innerStep_planar]
    rw [show origin-(t : Int)+4-1 = origin-t+3 by omega,
      show origin-(t : Int)+4+1 = origin-t+5 by omega]

structure SixthColumn where
  outer : FifthColumn
  sixth : Bool
  deriving DecidableEq

def SixthRows.column (band : SixthRows) (x : Int) : SixthColumn :=
  ⟨band.1.column x,band.2 x⟩

def SixthColumn.next (rule : Rule) (l m r : SixthColumn) : SixthColumn :=
  ⟨FifthColumn.next rule l.outer m.outer r.outer,
    rule m.outer.fifth (bit l.outer.fourth+bit m.outer.fourth+bit r.outer.fourth+
      bit l.outer.fifth+bit r.outer.fifth+bit l.sixth+bit m.sixth+bit r.sixth)⟩

theorem sixthTick_column (rule : Rule) (band : SixthRows) (x : Int) :
    (sixthTick rule band).column x =
      SixthColumn.next rule (band.column (x-1)) (band.column x) (band.column (x+1)) := rfl

/-- Calculate one exact sixth-line column without constructing the plane. -/
def sixthCone (rule : Rule) (row : Int → Bool) (t : Nat) (x : Int) : SixthColumn :=
  runColumnCone (SixthColumn.next rule) t (Vector.ofFn fun i =>
    ⟨FifthColumn.seed (row (x-t+i.val)),false⟩)

theorem sixthCone_exact (rule : Rule) (row : Int → Bool) (t : Nat) (x : Int) :
    sixthCone rule row t x = (sixthReplay rule row t).column x :=
  runColumnCone_exact (sixthTick rule) SixthRows.column (SixthColumn.next rule)
    (sixthTick_column rule) t (sixthSeed row) x

theorem sixthCone_planar (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int → Bool) (origin : Int) (t : Nat) (x : Int) :
    (sixthCone rule row t x).sixth = evolve rule t (rowSeed origin row) (x,origin-t+5) := by
  rw [sixthCone_exact]
  exact sixth_exact rule supported row origin t x

theorem sixthCone_above (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int → Bool) (origin : Int) (t : Nat) (x : Int) :
    (sixthCone rule row t x).sixth = evolve rule t (rowSeed origin row) (x,origin+t-5) := by
  rw [rowSeed_evolve_reflect rule origin row t (x,origin+t-5)]
  change _ = evolve rule t (rowSeed (-origin) row) (x,-(origin+(t : Int)-5))
  rw [show -(origin+(t : Int)-5) = -origin-(t : Int)+5 by omega]
  exact sixthCone_planar rule supported row (-origin) t x

/-- A five-cell run with independently optional neighbors, each
separated from the run by one blank column. -/
def sixthSeamSeed (left right : Bool) (x : Int) : Bool :=
  liveInterval 1 5 x || (left && liveInterval (-5) (-1) x) ||
    (right && liveInterval 7 11 x)

theorem sixthSeam_same_ports (left right : Bool) :
    FifthRunProgram.ofSeed (sixthSeamSeed left right) 1 5 =
      FifthRunProgram.ofSeed (liveInterval 1 5) 1 5 := by
  cases left <;> cases right <;> rfl

/-- The entire five-line history of the central run agrees with an
isolated copy, including the steps after the port exchange. -/
theorem sixthSeam_same_five (high left right : Bool) (t : Nat) :
    cropFifth (fifthReplay (planarRule high) (sixthSeamSeed left right) t) 1 5 =
      cropFifth (fifthReplay (planarRule high) (liveInterval 1 5) t) 1 5 := by
  have live (x : Int) (lo : 1 ≤ x) (hi : x ≤ 5) : liveInterval 1 5 x = true :=
    decide_eq_true ⟨lo,hi⟩
  let row := sixthSeamSeed left right
  have liveSeam (x : Int) (lo : 1 ≤ x) (hi : x ≤ 5) : row x = true := by
    simp [row,sixthSeamSeed,live x lo hi]
  have holeLeft : row 0 = false := by
    cases left <;> cases right <;> rfl
  have holeRight : row 6 = false := by
    cases left <;> cases right <;> rfl
  by_cases early : t ≤ 5
  · apply Vector.ext
    intro i bound
    simp only [cropFifth,Vector.getElem_ofFn]
    exact fifth_before_exchange high row 1 5 liveSeam holeLeft holeRight
      t early (1+i) (by omega) (by omega)
  · obtain ⟨delta,rfl⟩ : ∃ d : Nat, t = d+6 := ⟨t-6,by omega⟩
    change cropFifth (fifthReplay (planarRule high) row (delta+6)) 1 5 = _
    have seam := FifthRunProgram.afterExchange_exact row high 1 5 delta
      (fun x lo hi => liveSeam x lo (by omega)) holeLeft holeRight
    have isolated := FifthRunProgram.afterExchange_exact (liveInterval 1 5) high 1 5 delta
      (fun x lo hi => live x lo (by omega)) (by decide) (by decide)
    rw [← seam,← isolated]
    cases left <;> cases right <;> rfl

def sixthSeamEndpoints (high left right : Bool) : Bool × Bool :=
  let time : Nat := if high then 7 else 6
  let plane := evolve (planarRule high) time (rowSeed 0 (sixthSeamSeed left right))
  (plane (1,5-time),plane (5,5-time))

/-- The two external choices are read independently even though the
fifth-line interface and the entire five-row history are independent of them. -/
theorem sixthSeam_endpoints (high left right : Bool) :
    sixthSeamEndpoints high left right = (Bool.xor high left,Bool.xor high right) := by
  have supported : planarRule high = life ∨ planarRule high = highLife := by
    cases high
    · exact .inl rfl
    · exact .inr rfl
  let t : Nat := if high then 7 else 6
  let row := sixthSeamSeed left right
  have probe (x : Int) : (sixthCone (planarRule high) row t x).sixth =
      evolve (planarRule high) t (rowSeed 0 row) (x,5-t) := by
    rw [show (5 : Int)-t = 0-t+5 by omega]
    exact sixthCone_planar _ supported _ _ _ _
  change (evolve (planarRule high) t (rowSeed 0 row) (1,5-t),
    evolve (planarRule high) t (rowSeed 0 row) (5,5-t)) = _
  rw [← probe 1,← probe 5]
  cases high <;> cases left <;> cases right <;> decide +kernel

/-- With the same original descriptor in all four cases, one extra bit
cannot record enough information for both sixth-line endpoints. -/
theorem sixthSeam_no_single_bit (high : Bool) (encode : Bool → Bool → Bool)
    (decode : Bool → Bool × Bool) :
    ¬ ∀ left right, decode (encode left right) = sixthSeamEndpoints high left right := by
  intro correct
  have read (left right : Bool) : decode (encode left right) =
      (Bool.xor high left,Bool.xor high right) :=
    (correct left right).trans (sixthSeam_endpoints high left right)
  have identity {l₁ r₁ l₂ r₂ : Bool} (same : encode l₁ r₁ = encode l₂ r₂) :
      (l₁,r₁) = (l₂,r₂) := by
    have out := congrArg decode same
    rw [read,read] at out
    cases high <;> simp_all
  have ab : encode false false ≠ encode false true := by
    intro same
    have bad := congrArg Prod.snd (identity same)
    contradiction
  have ac : encode false false ≠ encode true false := by
    intro same
    have bad := congrArg Prod.fst (identity same)
    contradiction
  have bc : encode false true ≠ encode true false := by
    intro same
    have bad := congrArg Prod.fst (identity same)
    contradiction
  generalize encode false false = a at ab ac
  generalize encode false true = b at ab bc
  generalize encode true false = c at ac bc
  cases a <;> cases b <;> cases c <;> contradiction

/-- An asymmetric pair of runs keeps the original gap alive through
generation eight in Life and generation nine in HighLife. -/
theorem sixthSeam_late_gap (high : Bool) :
    let row := fun x => liveInterval (-5) (-1) x || liveInterval 1 4 x
    let t : Nat := if high then 9 else 8
    row 0 = false ∧ evolve (planarRule high) t (rowSeed 0 row) (0,5-t) = true := by
  have supported : planarRule high = life ∨ planarRule high = highLife := by
    cases high
    · exact .inl rfl
    · exact .inr rfl
  let row := fun x => liveInterval (-5) (-1) x || liveInterval 1 4 x
  let t : Nat := if high then 9 else 8
  change row 0 = false ∧ evolve (planarRule high) t (rowSeed 0 row) (0,5-t) = true
  rw [show (5 : Int)-t = 0-t+5 by omega,← sixthCone_planar _ supported]
  cases high <;> decide +kernel

end CVLab.PeriodicColumns
