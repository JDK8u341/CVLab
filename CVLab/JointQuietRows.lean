import CVLab.InterleavedRowGrammar
import CVLab.WindowPreimage

namespace CVLab

abbrev JointQuietColumn := Fin 8
abbrev JointQuietLabel := Fin 4
abbrev JointQuietParents := Fin 3 → Int → Bool

def jointQuietInputBit (a : JointQuietColumn) (i : Nat) : Bool := a.val.testBit i

def jointQuietColumns (rows : JointQuietParents) (x : Int) : JointQuietColumn :=
  ⟨bit (rows 0 x) + 2*bit (rows 1 x) + 4*bit (rows 2 x), by
    have finite (a b c : Bool) : bit a + 2*bit b + 4*bit c < 8 := by
      cases a <;> cases b <;> cases c <;> decide
    exact finite ..⟩

theorem jointQuietColumns_bit (rows : JointQuietParents) (x : Int) (i : Fin 3) :
    jointQuietInputBit (jointQuietColumns rows x) i.val = rows i x := by
  have fields : ∀ a b c : Bool,
      let n := bit a + 2*bit b + 4*bit c
      n.testBit 0 = a ∧ n.testBit 1 = b ∧ n.testBit 2 = c := by decide
  have facts := fields (rows 0 x) (rows 1 x) (rows 2 x)
  have cases : i = 0 ∨ i = 1 ∨ i = 2 := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i
  rcases cases with rfl | rfl | rfl
  · exact facts.1
  · exact facts.2.1
  · exact facts.2.2

def jointTripleQuiet (a b c : JointQuietColumn) : Bool :=
  (a.val &&& b.val &&& c.val) == 0

def jointPairTotal (a b c : JointQuietColumn) (i : Nat) : Nat :=
  (bit (jointQuietInputBit a i) + bit (jointQuietInputBit a (i+1))) +
  (bit (jointQuietInputBit b i) + bit (jointQuietInputBit b (i+1))) +
  (bit (jointQuietInputBit c i) + bit (jointQuietInputBit c (i+1)))

def jointQuietEdge (a b c : JointQuietColumn) (symbol : JointQuietLabel) : Bool :=
  jointTripleQuiet a b c &&
    ((jointPairTotal a b c 0 == 3) == symbol.val.testBit 0) &&
    ((jointPairTotal a b c 1 == 3) == symbol.val.testBit 1)

set_option maxRecDepth 18000 in
theorem jointTripleQuiet_iff (a b c : JointQuietColumn) :
    jointTripleQuiet a b c = true ↔ ∀ i : Fin 3,
      rowLiveTriple (jointQuietInputBit a i.val) (jointQuietInputBit b i.val)
        (jointQuietInputBit c i.val) = false :=
  (by decide +kernel : ∀ a b c : Fin 8, jointTripleQuiet a b c = true ↔ ∀ i : Fin 3,
      rowLiveTriple (jointQuietInputBit a i.val) (jointQuietInputBit b i.val)
        (jointQuietInputBit c i.val) = false) a b c

set_option maxRecDepth 18000 in
theorem jointQuiet_birth (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b c : JointQuietColumn) (quiet : jointTripleQuiet a b c = true) (i : Fin 2) :
    rule false (jointPairTotal a b c i.val) = (jointPairTotal a b c i.val == 3) := by
  rcases supported with rfl | rfl
  · exact (by decide +kernel : ∀ (a b c : Fin 8) (i : Fin 2), jointTripleQuiet a b c = true →
      life false (jointPairTotal a b c i.val) = (jointPairTotal a b c i.val == 3)) a b c i quiet
  · exact (by decide +kernel : ∀ (a b c : Fin 8) (i : Fin 2), jointTripleQuiet a b c = true →
      highLife false (jointPairTotal a b c i.val) = (jointPairTotal a b c i.val == 3)) a b c i quiet

def jointParentSlots (rows : JointQuietParents) (i : Int) : Int → Bool :=
  if h : 0 ≤ i ∧ i < 3 then rows ⟨i.toNat, by omega⟩ else fun _ => false

@[simp] theorem jointParentSlots_at (rows : JointQuietParents) (i : Fin 3) :
    jointParentSlots rows i.val = rows i := by
  unfold jointParentSlots
  rw [dif_pos (by have := i.isLt; omega)]
  apply congrArg rows
  exact Fin.ext (Int.toNat_ofNat i.val)

def jointParentConfig (rows : JointQuietParents) : Config := interleavedRows (jointParentSlots rows)

private theorem jointParent_read (rule : Rule) (rows : JointQuietParents) (x : Int) (i : Fin 2) :
    step rule (jointParentConfig rows) (x,2*(i.val : Int)+1) =
      rule false (jointPairTotal (jointQuietColumns rows (x-1)) (jointQuietColumns rows x)
        (jointQuietColumns rows (x+1)) i.val) := by
  have i0 : i = 0 ∨ i = 1 := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i
  rcases i0 with rfl | rfl
  · change step rule (interleavedRows (jointParentSlots rows)) (x,2*(0 : Int)+1) = _
    rw [interleavedRow_local_step rule _ 0 x 1 (by decide), separatedRows_middle_step]
    have zero : jointParentSlots rows 0 = rows 0 := jointParentSlots_at rows 0
    have one : jointParentSlots rows (0+1) = rows 1 := jointParentSlots_at rows 1
    rw [zero,one]
    unfold jointPairTotal
    simp only [show (0 : Fin 2).val = 0 by rfl, show 0+1 = (1 : Nat) by decide,
      show jointQuietInputBit (jointQuietColumns rows (x-1)) 0 = rows 0 (x-1) from jointQuietColumns_bit rows _ 0,
      show jointQuietInputBit (jointQuietColumns rows (x-1)) 1 = rows 1 (x-1) from jointQuietColumns_bit rows _ 1,
      show jointQuietInputBit (jointQuietColumns rows x) 0 = rows 0 x from jointQuietColumns_bit rows _ 0,
      show jointQuietInputBit (jointQuietColumns rows x) 1 = rows 1 x from jointQuietColumns_bit rows _ 1,
      show jointQuietInputBit (jointQuietColumns rows (x+1)) 0 = rows 0 (x+1) from jointQuietColumns_bit rows _ 0,
      show jointQuietInputBit (jointQuietColumns rows (x+1)) 1 = rows 1 (x+1) from jointQuietColumns_bit rows _ 1]
  · change step rule (interleavedRows (jointParentSlots rows)) (x,2*(1 : Int)+1) = _
    rw [interleavedRow_local_step rule _ 1 x 1 (by decide), separatedRows_middle_step]
    have one : jointParentSlots rows 1 = rows 1 := jointParentSlots_at rows 1
    have two : jointParentSlots rows (1+1) = rows 2 := jointParentSlots_at rows 2
    rw [one,two]
    unfold jointPairTotal
    simp only [show (1 : Fin 2).val = 1 by rfl, show 1+1 = (2 : Nat) by decide,
      show jointQuietInputBit (jointQuietColumns rows (x-1)) 1 = rows 1 (x-1) from jointQuietColumns_bit rows _ 1,
      show jointQuietInputBit (jointQuietColumns rows (x-1)) 2 = rows 2 (x-1) from jointQuietColumns_bit rows _ 2,
      show jointQuietInputBit (jointQuietColumns rows x) 1 = rows 1 x from jointQuietColumns_bit rows _ 1,
      show jointQuietInputBit (jointQuietColumns rows x) 2 = rows 2 x from jointQuietColumns_bit rows _ 2,
      show jointQuietInputBit (jointQuietColumns rows (x+1)) 1 = rows 1 (x+1) from jointQuietColumns_bit rows _ 1,
      show jointQuietInputBit (jointQuietColumns rows (x+1)) 2 = rows 2 (x+1) from jointQuietColumns_bit rows _ 2]

def jointParentsQuiet (rows : JointQuietParents) : Prop :=
  ∀ i x, rowLiveTriple (rows i (x-1)) (rows i x) (rows i (x+1)) = false

/-- The input rows are all dead after one step exactly when none of the three
    input rows contains a live triple. -/
theorem jointParentsQuiet_iff_even_dead (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (rows : JointQuietParents) :
    jointParentsQuiet rows ↔ ∀ i x : Int, step rule (jointParentConfig rows) (x,2*i) = false := by
  have compute (i x : Int) :
      step rule (jointParentConfig rows) (x,2*i) =
        rowLiveTriple (jointParentSlots rows i (x-1)) (jointParentSlots rows i x) (jointParentSlots rows i (x+1)) := by
    have nearby := interleavedRow_local_step rule (jointParentSlots rows) i x 0 (by decide)
    simp only [Int.add_zero] at nearby
    rw [jointParentConfig,nearby,separatedRows_lower_step,(rowTriple_dynamics rule supported ..).1]
  constructor
  · intro quiet i x
    rw [compute]
    by_cases inside : 0 ≤ i ∧ i < 3
    · let row : Fin 3 := ⟨i.toNat, by omega⟩
      simpa only [jointParentSlots,dif_pos inside] using quiet row x
    · simp [jointParentSlots,inside,rowLiveTriple]
  · intro quiet i x
    have atRow := quiet (i.val : Int) x
    rwa [compute,jointParentSlots_at rows i] at atRow

theorem jointParent_edge_iff (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (rows : JointQuietParents) (x : Int) (symbol : JointQuietLabel) :
    jointQuietEdge (jointQuietColumns rows (x-1)) (jointQuietColumns rows x) (jointQuietColumns rows (x+1)) symbol = true ↔
      (∀ i, rowLiveTriple (rows i (x-1)) (rows i x) (rows i (x+1)) = false) ∧
      (step rule (jointParentConfig rows) (x,1) = symbol.val.testBit 0 ∧
        step rule (jointParentConfig rows) (x,3) = symbol.val.testBit 1) := by
  let a := jointQuietColumns rows (x-1)
  let b := jointQuietColumns rows x
  let c := jointQuietColumns rows (x+1)
  have quietEquiv : jointTripleQuiet a b c = true ↔
      ∀ i, rowLiveTriple (rows i (x-1)) (rows i x) (rows i (x+1)) = false := by
    rw [jointTripleQuiet_iff]
    simp only [a,b,c,jointQuietColumns_bit]
  have readLower : step rule (jointParentConfig rows) (x,1) = rule false (jointPairTotal a b c 0) :=
    jointParent_read rule rows x 0
  have readUpper : step rule (jointParentConfig rows) (x,3) = rule false (jointPairTotal a b c 1) :=
    jointParent_read rule rows x 1
  change jointQuietEdge a b c symbol = true ↔ _
  simp only [jointQuietEdge, Bool.and_eq_true_iff, beq_iff_eq, readLower, readUpper]
  constructor
  · rintro ⟨⟨quiet,lower⟩,upper⟩
    refine ⟨quietEquiv.mp quiet, ?_,?_⟩
    · exact (jointQuiet_birth rule supported a b c quiet 0).trans lower
    · exact (jointQuiet_birth rule supported a b c quiet 1).trans upper
  · rintro ⟨localQuiet,lower,upper⟩
    have quiet := quietEquiv.mpr localQuiet
    refine ⟨⟨quiet,?_⟩,?_⟩
    · exact (jointQuiet_birth rule supported a b c quiet 0).symm.trans lower
    · exact (jointQuiet_birth rule supported a b c quiet 1).symm.trans upper

end CVLab
