import CVLab.RowLift
import CVLab.CountFeedback

namespace CVLab

abbrev DoubleColumn := Bool × Bool

def columnPopulation (column : DoubleColumn) : Nat := bit column.1 + bit column.2

def columnTotal (row : Int → DoubleColumn) (x : Int) : Nat :=
  columnPopulation (row (x - 1)) + columnPopulation (row x) + columnPopulation (row (x + 1))

def twoRowsConfig (row : Int → DoubleColumn) : Config := fun p =>
  if p.2 = 0 then (row p.1).1 else if p.2 = 1 then (row p.1).2 else false

theorem twoRows_neighborTotal (row : Int → DoubleColumn) (x : Int) :
    neighborCount (twoRowsConfig row) (x, 0) + bit (row x).1 = columnTotal row x ∧
    neighborCount (twoRowsConfig row) (x, 1) + bit (row x).2 = columnTotal row x := by
  have previous : x + (-1) = x - 1 := by omega
  constructor <;>
    simp [neighborCount, ← List.countP_eq_length_filter, moore, List.countP_cons, add,
      twoRowsConfig, previous, columnTotal, columnPopulation, bit] <;> omega

def stepDoubleColumn (total : Nat) (column : DoubleColumn) : DoubleColumn :=
  if total = 3 then (true, true) else if total = 4 then column else (false, false)

theorem twoRows_step (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int → DoubleColumn) (x : Int) :
    (step rule (twoRowsConfig row) (x, 0), step rule (twoRowsConfig row) (x, 1)) =
      stepDoubleColumn (columnTotal row x) (row x) := by
  have counts := twoRows_neighborTotal row x
  have cap (c : DoubleColumn) : columnPopulation c ≤ 2 := by
    obtain ⟨first, second⟩ := c
    cases first <;> cases second <;> decide
  have limits := And.intro (cap (row (x - 1))) (cap (row (x + 1)))
  have cellUpdate (c : Bool) (n total : Nat) (same : n + bit c = total) (bound : n ≤ 5) :
      rule c n = if total = 3 then true else if total = 4 then c else false := by
    subst total
    let k : Fin 6 := ⟨n, by omega⟩
    rcases supported with rfl | rfl
    · exact (by decide : ∀ (alive : Bool) (count : Fin 6), life alive count.val =
        if count.val + bit alive = 3 then true else if count.val + bit alive = 4 then alive else false) c k
    · exact (by decide : ∀ (alive : Bool) (count : Fin 6), highLife alive count.val =
        if count.val + bit alive = 3 then true else if count.val + bit alive = 4 then alive else false) c k
  have topCap : neighborCount (twoRowsConfig row) (x, 0) ≤ 5 := by
    have bottom : bit (row x).2 ≤ 1 := by cases (row x).2 <;> decide
    unfold columnTotal columnPopulation at counts limits
    omega
  have botCap : neighborCount (twoRowsConfig row) (x, 1) ≤ 5 := by
    have top : bit (row x).1 ≤ 1 := by cases (row x).1 <;> decide
    unfold columnTotal columnPopulation at counts limits
    omega
  have topStep := cellUpdate (row x).1 _ _ counts.1 topCap
  have botStep := cellUpdate (row x).2 _ _ counts.2 botCap
  have topValue : twoRowsConfig row (x,0) = (row x).1 := rfl
  have botValue : twoRowsConfig row (x,1) = (row x).2 := rfl
  simp only [step, topValue, botValue]
  rw [topStep, botStep]
  unfold stepDoubleColumn
  split <;> try rfl
  split <;> rfl

theorem population_step (total : Nat) (column : DoubleColumn) :
    columnPopulation (stepDoubleColumn total column) =
      if total = 3 then 2 else if total = 4 then columnPopulation column else 0 := by
  unfold stepDoubleColumn
  split <;> try rfl
  split <;> rfl

theorem singleton_persistence (total : Nat) (column : DoubleColumn) :
    columnPopulation (stepDoubleColumn total column) = 1 ↔ total = 4 ∧ columnPopulation column = 1 := by
  rw [population_step]
  by_cases born : total = 3
  · simp [born]
  · by_cases stay : total = 4 <;> simp [born, stay]

abbrev DoubleRowState (width : Nat) := Fin width → DoubleColumn

def extendColumns (width : Nat) (state : DoubleRowState width) (x : Int) : DoubleColumn :=
  if inside : 0 ≤ x ∧ x < (width : Int) then
    state ⟨x.toNat, (Int.toNat_lt inside.1).mpr inside.2⟩ else (false, false)

def twoRowStep (width : Nat) (state : DoubleRowState width) : DoubleRowState width :=
  fun i => stepDoubleColumn (columnTotal (extendColumns width state) i.val) (state i)

theorem extendColumns_at (width : Nat) (state : DoubleRowState width) (i : Fin width) :
    extendColumns width state (i.val : Int) = state i := by
  have valid : 0 ≤ (i.val : Int) ∧ (i.val : Int) < (width : Int) := ⟨by omega, by exact_mod_cast i.isLt⟩
  have index : (⟨(i.val : Int).toNat, (Int.toNat_lt valid.1).mpr valid.2⟩ : Fin width) = i :=
    Fin.ext (by change (i.val : Int).toNat = i.val; omega)
  rw [extendColumns, dif_pos valid, index]

theorem twoRowStep_matches (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (width : Nat) (state : DoubleRowState width) :
    maskedEvolve rule (rectMask width 2) 1 (twoRowsConfig (extendColumns width state)) =
      twoRowsConfig (extendColumns width (twoRowStep width state)) := by
  funext p
  obtain ⟨x, y⟩ := p
  by_cases xpos : 0 ≤ x ∧ x < (width : Int)
  · let i : Fin width := ⟨x.toNat, (Int.toNat_lt xpos.1).mpr xpos.2⟩
    have cast : (i.val : Int) = x := Int.toNat_of_nonneg xpos.1
    have next : extendColumns width (twoRowStep width state) x =
        stepDoubleColumn (columnTotal (extendColumns width state) x) (extendColumns width state x) := by
      rw [← cast, extendColumns_at, extendColumns_at]
      rfl
    have same := twoRows_step rule supported (extendColumns width state) x
    by_cases top : y = 0
    · subst y
      have inside : inRect (0,0) width 2 (x,0) := by simpa [inRect] using xpos
      simp only [maskedEvolve, rectMask, decide_eq_true inside, Bool.true_and]
      rw [twoRowsConfig, if_pos rfl, next]
      exact congrArg Prod.fst same
    · by_cases bottom : y = 1
      · subst y
        have inside : inRect (0,0) width 2 (x,1) := by simpa [inRect] using xpos
        simp only [maskedEvolve, rectMask, decide_eq_true inside, Bool.true_and]
        rw [twoRowsConfig, if_neg top, if_pos rfl, next]
        exact congrArg Prod.snd same
      · have outside : ¬ inRect (0,0) width 2 (x,y) := by simp only [inRect, Int.zero_add]; omega
        simp [maskedEvolve, rectMask, decide_eq_false outside, twoRowsConfig, top, bottom]
  · have outside : ¬ inRect (0,0) width 2 (x,y) := by simp only [inRect, Int.zero_add]; omega
    simp [maskedEvolve, rectMask, decide_eq_false outside, twoRowsConfig, extendColumns, xpos]

def columnProjection (state : DoubleRowState width) : Fin width → Nat := fun i => columnPopulation (state i)

def populationAt (width : Nat) (weights : Fin width → Nat) (x : Int) : Nat :=
  if inside : 0 ≤ x ∧ x < (width : Int) then weights ⟨x.toNat, (Int.toNat_lt inside.1).mpr inside.2⟩ else 0

def twoRowPopulationStep (width : Nat) (weights : Fin width → Nat) : Fin width → Nat := fun i =>
  let x : Int := i.val
  let total := populationAt width weights (x - 1) + weights i + populationAt width weights (x + 1)
  if total = 3 then 2 else if total = 4 then weights i else 0

theorem twoRowPopulation_commutes (width : Nat) (state : DoubleRowState width) :
    columnProjection (twoRowStep width state) = twoRowPopulationStep width (columnProjection state) := by
  have lookup (x : Int) : columnPopulation (extendColumns width state x) = populationAt width (columnProjection state) x := by
    by_cases inside : 0 ≤ x ∧ x < (width : Int) <;>
      simp [extendColumns, populationAt, inside, columnProjection, columnPopulation, bit]
  funext i
  simp only [columnProjection, twoRowStep, twoRowPopulationStep, population_step, columnTotal,
    extendColumns_at, lookup]

theorem twoRowPopulation_iterate (width time : Nat) (state : DoubleRowState width) :
    columnProjection (iterate (twoRowStep width) time state) =
      iterate (twoRowPopulationStep width) time (columnProjection state) := by
  induction time with
  | zero => rfl
  | succ time ih => simp only [iterate, twoRowPopulation_commutes, ih]

theorem twoRowStep_iterate_matches (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (width time : Nat) (state : DoubleRowState width) :
    maskedEvolve rule (rectMask width 2) time (twoRowsConfig (extendColumns width state)) =
      twoRowsConfig (extendColumns width (iterate (twoRowStep width) time state)) := by
  induction time with
  | zero => rfl
  | succ time ih =>
    change maskedEvolve rule (rectMask width 2) 1
      (maskedEvolve rule (rectMask width 2) time (twoRowsConfig (extendColumns width state))) = _
    rw [ih, twoRowStep_matches rule supported]
    rfl

def twoRowInputPopulation (input : ExteriorColumn 2) : Nat :=
  bit (input.val.testBit 0) + bit (input.val.testBit 1)

theorem twoRow_input_signature (input : ExteriorColumn 2) :
    exteriorSignature 2 input = [twoRowInputPopulation input, twoRowInputPopulation input] :=
  (by decide +kernel : ∀ i : Fin 4,
    exteriorSignature 2 i = [twoRowInputPopulation i, twoRowInputPopulation i]) input

theorem twoRow_boundary_signature (width : Nat) (state : InteriorBits width 2) :
    stripSignal width 2 state =
      [twoRowInputPopulation (ownEdgeColumn width 2 state), twoRowInputPopulation (ownEdgeColumn width 2 state)] := by
  rw [strip_emit_as_signature, twoRow_input_signature]

theorem twoRow_input_same_population (rule : Rule) (width : Nat) (a b : ExteriorColumn 2)
    (same : twoRowInputPopulation a = twoRowInputPopulation b) (state : InteriorBits width 2) :
    stripAdvance rule width 2 a state = stripAdvance rule width 2 b state := by
  apply advance_of_signature
  rw [twoRow_input_signature, twoRow_input_signature, same]

private theorem stripWithInput_twoRows (width : Nat) (input : ExteriorColumn 2) (state : InteriorBits width 2) :
    stripWithInput width 2 input state =
      twoRowsConfig (fun x => (stripWithInput width 2 input state (x,0), stripWithInput width 2 input state (x,1))) := by
  funext p
  obtain ⟨x, y⟩ := p
  by_cases top : y = 0
  · subst y
    rfl
  · by_cases bottom : y = 1
    · subst y
      rfl
    · have outside : ¬ (0 ≤ y ∧ y < 2) := by omega
      have notIn : ¬ inRect (0,0) width 2 (x,y) := by
        intro inside
        exact outside ⟨inside.2.2.1, by simpa using inside.2.2.2⟩
      simp [twoRowsConfig, top, bottom, stripWithInput, selectSites, readExterior, outside, stripCell, notIn]

theorem twoRow_stripAdvance_same_rule (width : Nat) (input : ExteriorColumn 2) (state : InteriorBits width 2) :
    stripAdvance life width 2 input state = stripAdvance highLife width 2 input state := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [stripAdvance, testBit_packBits, Nat.zero_le, Nat.zero_add, true_and]
  split
  · rename_i within
    have positive : 0 < width := by omega
    have vertical : i / width = 0 ∨ i / width = 1 := by
      have small : i / width < 2 := (Nat.div_lt_iff_lt_mul positive).mpr
        (by simpa only [Nat.mul_comm] using within)
      cases div : i / width with
      | zero => exact Or.inl rfl
      | succ k => exact Or.inr (by omega)
    rw [stripWithInput_twoRows width input state]
    let row := fun x : Int => (stripWithInput width 2 input state (x,0), stripWithInput width 2 input state (x,1))
    have both := (twoRows_step life (Or.inl rfl) row (i % width : Nat)).trans
      (twoRows_step highLife (Or.inr rfl) row (i % width : Nat)).symm
    rcases vertical with top | bottom
    · simpa only [top, Int.natCast_zero, row] using congrArg Prod.fst both
    · simpa only [bottom, Int.natCast_one, row] using congrArg Prod.snd both
  · rfl

/-- Two strips agree in the number of live cells at each column, including the dead exterior. -/
def SameColumnPopulations (w : Nat) (a b : InteriorBits w 2) : Prop :=
  ∀ x : Int,
    columnPopulation (stripCell w 2 a (x,0), stripCell w 2 a (x,1)) =
    columnPopulation (stripCell w 2 b (x,0), stripCell w 2 b (x,1))

theorem same_populations_signal (w : Nat) {a b : InteriorBits w 2} (same : SameColumnPopulations w a b) :
    stripSignal w 2 a = stripSignal w 2 b := by
  have present (state : InteriorBits w 2) (y : Int) (outside : y < 0 ∨ 2 ≤ y) :
      stripCell w 2 state ((w : Int) - 1, y) = false := by
    apply if_neg
    simp only [inRect, Int.zero_add]
    omega
  have viaColumns (state : InteriorBits w 2) :
      stripSignal w 2 state =
        List.replicate 2 (columnPopulation (stripCell w 2 state ((w : Int)-1,0),
          stripCell w 2 state ((w : Int)-1,1))) := by
    have range : List.range 2 = [0,1] := by decide
    simp only [stripSignal, range, List.map_cons, List.map_nil, Int.natCast_zero, Int.natCast_one,
      List.replicate_succ, List.replicate_zero]
    change [tripleCount (stripCell w 2 state ((w : Int)-1,-1)) (stripCell w 2 state ((w : Int)-1,0))
      (stripCell w 2 state ((w : Int)-1,1)),
      tripleCount (stripCell w 2 state ((w : Int)-1,0)) (stripCell w 2 state ((w : Int)-1,1))
      (stripCell w 2 state ((w : Int)-1,2))] = _
    simp only [present state (-1) (by omega), present state 2 (by omega),
      tripleCount, columnPopulation, bit, Bool.false_eq_true, if_false, Nat.zero_add, Nat.add_zero]
  rw [viaColumns a, viaColumns b, same ((w : Int) - 1)]

theorem same_populations_advance (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (w : Nat) (input : ExteriorColumn 2) {a b : InteriorBits w 2} (same : SameColumnPopulations w a b) :
    SameColumnPopulations w (stripAdvance rule w 2 input a) (stripAdvance rule w 2 input b) := by
  intro x
  by_cases inside : 0 ≤ x ∧ x < (w : Int)
  · have top : inRect (0,0) w 2 (x,0) := by simpa [inRect] using inside
    have bottom : inRect (0,0) w 2 (x,1) := by simpa [inRect] using inside
    let row (state : InteriorBits w 2) (z : Int) : DoubleColumn :=
      (stripWithInput w 2 input state (z,0), stripWithInput w 2 input state (z,1))
    have agree (z : Int) : columnPopulation (row a z) = columnPopulation (row b z) := by
      by_cases atInput : z = (w : Int)
      · simp [row, stripWithInput, selectSites, atInput]
      · simpa [row, stripWithInput, selectSites, atInput] using same z
    have totals : columnTotal (row a) x = columnTotal (row b) x := by simp only [columnTotal, agree]
    have next (state : InteriorBits w 2) :
        (stripCell w 2 (stripAdvance rule w 2 input state) (x,0),
          stripCell w 2 (stripAdvance rule w 2 input state) (x,1)) =
          stepDoubleColumn (columnTotal (row state) x) (row state x) := by
      rw [stripAdvance_cell _ _ _ _ _ _ top, stripAdvance_cell _ _ _ _ _ _ bottom,
        stripWithInput_twoRows w input state]
      exact twoRows_step rule supported (row state) x
    rw [next a, next b, population_step, population_step, totals, agree x]
  · have outside (y : Int) : ¬ inRect (0,0) w 2 (x,y) := by
      intro valid
      exact inside ⟨valid.1, by simpa using valid.2.1⟩
    simp only [stripCell, if_neg (outside 0), if_neg (outside 1)]

theorem same_populations_behavior (rule : Rule) (supported : rule = life ∨ rule = highLife) (w : Nat)
    {a b : InteriorBits w 2} (same : SameColumnPopulations w a b) :
    (controlledStrip rule w 2).Equivalent a b :=
  (controlledStrip rule w 2).equivalent_of_invariant (SameColumnPopulations w)
    (fun _ _ agrees => same_populations_signal w agrees)
    (fun input _ _ agrees => same_populations_advance rule supported w input agrees) same

end CVLab
