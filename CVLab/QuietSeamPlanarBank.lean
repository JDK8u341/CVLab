import CVLab.QuietSeamBank

namespace CVLab.CausalColumnSeam.QuietProbe

def clearAt (high : Bool) (rows : Int → Row) (y : Int) : Bool :=
  quiet high (rows (y-1)) (rows y) (rows (y+1))

def Observation.inCone (q : Observation span) (origin y : Int) : Prop :=
  origin+(q.center : Int)-(q.delay : Int) ≤ y ∧ y ≤ origin+(q.center : Int)+(q.delay : Int)

theorem Observation.inCone_index (q : Observation span) (origin : Int) (i : Nat) :
    q.inCone origin (origin+(i : Int)) ↔ q.lo ≤ i ∧ i ≤ q.hi := by
  have left := q.leftFits
  unfold Observation.inCone Observation.lo Observation.hi
  omega

theorem Observation.quantify_cone (q : Observation span) (origin : Int) (p : Int → Prop) :
    (∀ y, q.inCone origin y → p y) ↔ ∀ i, q.lo ≤ i → i ≤ q.hi → p (origin+(i : Int)) := by
  constructor
  · intro all i lo hi
    exact all _ ((q.inCone_index origin i).mpr ⟨lo,hi⟩)
  · intro all y inside
    let i := (y-origin).toNat
    have left := q.leftFits
    have place : origin+(i : Int) = y := by unfold Observation.inCone at inside; dsimp [i]; omega
    have indices := (q.inCone_index origin i).mp (place.symm ▸ inside)
    exact place ▸ all i indices.1 indices.2

def windowRows (origin : Int) (rows : Int → Row) (i : Nat) : Row := rows (origin+(i : Int)-1)

def seamCounts (origin : Int) (line : Int → Bool) (i : Nat) : Nat := verticalCount line (origin+(i : Int))

private theorem clear_sample (high : Bool) (origin : Int) (rows : Int → Row) (i : Nat) :
    clearAt high rows (origin+(i : Int)) = rowClear high (windowRows origin rows) i := by
  simp only [clearAt,rowClear,windowRows,Int.natCast_add,Int.natCast_one]
  congr 2 <;> omega

private theorem front_sample (high : Bool) (origin : Int) (line : Int → Bool) (rows : Int → Row) (i : Nat) :
    active high (rows (origin+(i : Int)-1)) (rows (origin+(i : Int))) (rows (origin+(i : Int)+1)) 1
      (verticalCount line (origin+(i : Int))) = rowFront high (seamCounts origin line) (windowRows origin rows) i := by
  simp only [rowFront,seamCounts,windowRows,Int.natCast_add,Int.natCast_one]
  congr 2 <;> omega

def Observation.physical (q : Observation span) (high : Bool) (origin : Int)
    (line : Int → Bool) (rows : Int → Row) : Prop :=
  (∀ y, q.inCone origin y → clearAt high rows y = true) ∧
  readout (probeRule high) q.delay line (exterior rows) (origin+(q.center : Int)) = q.live

private theorem false_in_interval (q : Observation span) (front : Nat → Bool) :
    (¬ ∀ i, q.lo ≤ i → i ≤ q.hi → front i = true) ↔
      ∃ i, q.lo ≤ i ∧ i ≤ q.hi ∧ front i = false := by
  constructor
  · intro notAll
    apply Classical.byContradiction
    intro noDead
    apply notAll
    intro i lo hi
    cases value : front i with
    | true => rfl
    | false => exact False.elim (noDead ⟨i,lo,hi,value⟩)
  · rintro ⟨i,lo,hi,dead⟩ all
    have contradiction := all i lo hi
    rw [dead] at contradiction
    cases contradiction

theorem Observation.physical_iff (q : Observation span) (high : Bool) (origin : Int)
    (line : Int → Bool) (rows : Int → Row) :
    q.physical high origin line rows ↔
      q.satisfied (rowClear high (windowRows origin rows)) (rowFront high (seamCounts origin line) (windowRows origin rows)) := by
  have clear : (∀ y, q.inCone origin y → clearAt high rows y = true) ↔
      ∀ i, q.lo ≤ i → i ≤ q.hi → rowClear high (windowRows origin rows) i = true := by
    simpa only [clear_sample] using q.quantify_cone origin (fun y => clearAt high rows y = true)
  let front := rowFront high (seamCounts origin line) (windowRows origin rows)
  have readAlive (ahead : ∀ y, q.inCone origin y → clearAt high rows y = true) :
      readout (probeRule high) q.delay line (exterior rows) (origin+(q.center : Int)) = true ↔
        ∀ i, q.lo ≤ i → i ≤ q.hi → front i = true := by
    have physical := quiet_readout high q.delay (origin+(q.center : Int)) line rows
      (fun y l h => ahead y ⟨l,h⟩)
    apply physical.trans
    simpa only [Observation.inCone,and_imp,front_sample] using q.quantify_cone origin
      (fun y => active high (rows (y-1)) (rows y) (rows (y+1)) 1 (verticalCount line y) = true)
  have readDesired (ahead : ∀ y, q.inCone origin y → clearAt high rows y = true) :
      readout (probeRule high) q.delay line (exterior rows) (origin+(q.center : Int)) = q.live ↔
        if q.live then (∀ i, q.lo ≤ i → i ≤ q.hi → front i = true)
        else (∃ i, q.lo ≤ i ∧ i ≤ q.hi ∧ front i = false) := by
    cases wants : q.live with
    | true => simpa only [if_true] using readAlive ahead
    | false =>
      rw [show (if false then (∀ i, q.lo ≤ i → i ≤ q.hi → front i = true)
        else (∃ i, q.lo ≤ i ∧ i ≤ q.hi ∧ front i = false)) = _ from rfl]
      rw [← false_in_interval q front,← readAlive ahead]
      cases readout (probeRule high) q.delay line (exterior rows) (origin+(q.center : Int)) <;> simp
  exact ⟨fun ⟨ahead,observed⟩ => ⟨clear.mp ahead,(readDesired ahead).mp observed⟩,
    fun ⟨ahead,valid⟩ => ⟨clear.mpr ahead,(readDesired (clear.mpr ahead)).mpr valid⟩⟩

/-- Place a finite stream of exterior rows at the given vertical origin.
    The two extra rows are the halo of the first-step scan. -/
def placeBankRows (origin : Int) (span : Nat) (rows : Nat → Row) (y : Int) : Row :=
  if origin-1 ≤ y ∧ y ≤ origin+(span : Int) then rows (y-origin+1).toNat else 0

theorem window_place (origin : Int) (span : Nat) (rows : Nat → Row) (i : Nat) (inside : i ≤ span+1) :
    windowRows origin (placeBankRows origin span rows) i = rows i := by
  unfold windowRows placeBankRows
  rw [if_pos (by omega),show (origin+(i : Int)-1-origin+1).toNat = i by omega]

theorem bank_place_exact (high : Bool) (origin : Int) (line : Int → Bool) (qs : List (Observation span))
    (rows : Nat → Row) :
    (∀ q ∈ qs, q.physical high origin line (placeBankRows origin span rows)) ↔
      ∀ q ∈ qs, q.satisfied (rowClear high rows) (rowFront high (seamCounts origin line) rows) := by
  have same (q : Observation span) (i : Nat) (bound : i ≤ q.hi) :
      rowClear high (windowRows origin (placeBankRows origin span rows)) i = rowClear high rows i ∧
      rowFront high (seamCounts origin line) (windowRows origin (placeBankRows origin span rows)) i =
        rowFront high (seamCounts origin line) rows i := by
    have fits := q.inside_span bound
    simp only [rowClear,rowFront,window_place origin span rows i (by omega),
      window_place origin span rows (i+1) (by omega),window_place origin span rows (i+2) (by omega),and_self]
  suffices move : ∀ q : Observation span,
    q.satisfied (rowClear high (windowRows origin (placeBankRows origin span rows)))
      (rowFront high (seamCounts origin line) (windowRows origin (placeBankRows origin span rows))) ↔
    q.satisfied (rowClear high rows) (rowFront high (seamCounts origin line) rows) by
    exact ⟨fun all q h => (move q).mp ((q.physical_iff ..).mp (all q h)),
      fun all q h => (q.physical_iff ..).mpr ((move q).mpr (all q h))⟩
  intro q
  unfold Observation.satisfied
  have agrees := same q
  constructor
  · rintro ⟨ahead,observed⟩
    refine ⟨fun i lo hi => (agrees i hi).1 ▸ ahead i lo hi,?_⟩
    cases wants : q.live with
    | true =>
      simp only [wants,if_true] at observed ⊢
      exact fun i lo hi => (agrees i hi).2 ▸ observed i lo hi
    | false =>
      simp only [wants,Bool.false_eq_true,if_false] at observed ⊢
      obtain ⟨i,lo,hi,dead⟩ := observed
      exact ⟨i,lo,hi,(agrees i hi).2 ▸ dead⟩
  · rintro ⟨ahead,observed⟩
    refine ⟨fun i lo hi => (agrees i hi).1.symm ▸ ahead i lo hi,?_⟩
    cases wants : q.live with
    | true =>
      simp only [wants,if_true] at observed ⊢
      exact fun i lo hi => (agrees i hi).2.symm ▸ observed i lo hi
    | false =>
      simp only [wants,Bool.false_eq_true,if_false] at observed ⊢
      obtain ⟨i,lo,hi,dead⟩ := observed
      exact ⟨i,lo,hi,(agrees i hi).2.symm ▸ dead⟩

def solvePlanarBank (high : Bool) (origin : Int) (line : Int → Bool) (queries : List (Observation span)) : Bool :=
  solveBank high (seamCounts origin line) queries

/-- An accepted bank has one shared physical exterior. Completeness is
    for exteriors that clear the first-step forward columns in each cone. -/
theorem solvePlanarBank_exact (high : Bool) (origin : Int) (line : Int → Bool) (queries : List (Observation span)) :
    solvePlanarBank high origin line queries = true ↔
      ∃ rows : Int → Row, ∀ q ∈ queries, q.physical high origin line rows := by
  rw [solvePlanarBank,solveBank_exact]
  constructor
  · rintro ⟨rows,valid⟩
    exact ⟨placeBankRows origin span rows,(bank_place_exact high origin line queries rows).mpr valid⟩
  · rintro ⟨rows,valid⟩
    exact ⟨windowRows origin rows,fun q h => (q.physical_iff ..).mp (valid q h)⟩

end CVLab.CausalColumnSeam.QuietProbe
