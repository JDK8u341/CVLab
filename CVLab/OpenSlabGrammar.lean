import CVLab.RowBits
import CVLab.Stack
import CVLab.Locality
import CVLab.Periods
import CVLab.FiniteBoard

namespace CVLab

/-! # Universal Open-Slab & Open-Frame Grammar Theory

Rule-parametric bit-parallel open-slab stacking (`OpenPanel`, `OpenGrammar`),
open frames filling open frames (`OpenPath`, `OpenFrame`), behavioral interface
substitutability (`context_subst_returns`), and local-to-global causal
indivisibility certificates (`upper_collar_indivisible`, `lower_collar_indivisible`,
`checkUpperCollar_sound`, `checkLowerCollar_sound`).
-/

namespace CountLanes

/-- Bit-parallel HighLife (B36/S23) output: Life OR (dead center ∧ count = 6). -/
def outputHighLife (xor and or : α → α → α) (center : α) (count : CountLanes α) : α :=
  let lifeOut := output xor and or center count
  let fourAndTwo := and count.fours count.twos
  let isSix := xor fourAndTwo (and fourAndTwo (or count.ones count.eights))
  let birthSix := xor isSix (and isSix center)
  or lifeOut birthSix

theorem outputHighLife_atBit (center : Nat) (count : CountLanes Nat) (i : Nat) :
    (outputHighLife (· ^^^ ·) (· &&& ·) (· ||| ·) center count).testBit i =
      outputHighLife Bool.xor Bool.and Bool.or (center.testBit i) (count.atBit i) := by
  simp only [outputHighLife, output_atBit, atBit, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or]

set_option maxRecDepth 4000 in
theorem outputHighLife_matches (center a b c d e f g h : Bool) :
    outputHighLife Bool.xor Bool.and Bool.or center (tally false Bool.xor Bool.and [a,b,c,d,e,f,g,h]) =
      highLife center ([a,b,c,d,e,f,g,h].filter id).length :=
  (by decide +kernel : ∀ center a b c d e f g h : Bool,
    outputHighLife Bool.xor Bool.and Bool.or center (tally false Bool.xor Bool.and [a,b,c,d,e,f,g,h]) =
      highLife center ([a,b,c,d,e,f,g,h].filter id).length) center a b c d e f g h

end CountLanes

/-- Apply HighLife to every column of the middle row, with the given rows above and below. -/
def updateRowBitsHighLife (above here below : Nat) : Nat :=
  CountLanes.outputHighLife (· ^^^ ·) (· &&& ·) (· ||| ·) here
    (CountLanes.tally 0 (· ^^^ ·) (· &&& ·)
      [above <<< 1, above, above >>> 1, here <<< 1, here >>> 1, below <<< 1, below, below >>> 1])

theorem updateRowBitsHighLife_at (above here below i : Nat) :
    (updateRowBitsHighLife above here below).testBit i =
      highLife (here.testBit i)
        ([(above <<< 1).testBit i, above.testBit i, (above >>> 1).testBit i,
          (here <<< 1).testBit i, (here >>> 1).testBit i,
          (below <<< 1).testBit i, below.testBit i, (below >>> 1).testBit i].filter id).length := by
  simp only [updateRowBitsHighLife, CountLanes.outputHighLife_atBit, CountLanes.tally_atBit,
    List.map_cons, List.map_nil]
  exact CountLanes.outputHighLife_matches ..

theorem readBits_updateHighLife (a b c : Nat) (x : Int)
    (az : a.testBit 0 = false) (bz : b.testBit 0 = false) (cz : c.testBit 0 = false) :
    readBits (updateRowBitsHighLife a b c) x = highLife (readBits b x)
      ([readBits a (x - 1), readBits a x, readBits a (x + 1), readBits b (x - 1), readBits b (x + 1),
        readBits c (x - 1), readBits c x, readBits c (x + 1)].filter id).length := by
  by_cases inside : 0 ≤ x
  · have asRead (row : Nat) (d : Int) (bound : ∀ j < (-d).toNat, row.testBit j = false) :
        (shiftBits d row).testBit x.toNat = readBits row (x - d) := by
      rw [← readBits_nat, Int.toNat_of_nonneg inside]
      exact readBits_shift d row x bound
    have right (row : Nat) : (row <<< 1).testBit x.toNat = readBits row (x - 1) :=
      asRead row 1 (by intro j invalid; omega)
    have left (row : Nat) (zero : row.testBit 0 = false) :
        (row >>> 1).testBit x.toNat = readBits row (x + 1) := by
      have eq := asRead row (-1) (by
        intro j bound
        have : j = 0 := by omega
        simpa [this] using zero)
      exact eq
    simp only [readBits, if_pos inside, updateRowBitsHighLife_at] at ⊢
    rw [right, right, right, left a az, left b bz, left c cz]
    simp only [readBits, if_pos inside]
  · have negLeft : ¬ 0 ≤ x - 1 := by omega
    have allRight (row : Nat) (zero : row.testBit 0 = false) : readBits row (x + 1) = false := by
      by_cases right : 0 ≤ x + 1
      · have index : x + 1 = 0 := by omega
        simpa [index, readBits] using zero
      · simp [readBits, right]
    rw [allRight a az, allRight b bz, allRight c cz]
    simp [readBits, inside, negLeft, highLife, life]

/-- Supported outer-totalistic rules with verified bit-parallel row evaluators. -/
inductive BitRule where
  | life
  | highLife
  deriving DecidableEq, Repr

namespace BitRule

def toRule : BitRule → Rule
  | .life => CVLab.life
  | .highLife => CVLab.highLife

theorem quiet (br : BitRule) : br.toRule false 0 = false := by
  cases br <;> decide

def updateRowBits : BitRule → Nat → Nat → Nat → Nat
  | .life => CVLab.updateRowBits
  | .highLife => CVLab.updateRowBitsHighLife

theorem readBits_update (br : BitRule) (a b c : Nat) (x : Int)
    (az : a.testBit 0 = false) (bz : b.testBit 0 = false) (cz : c.testBit 0 = false) :
    readBits (br.updateRowBits a b c) x = br.toRule (readBits b x)
      ([readBits a (x - 1), readBits a x, readBits a (x + 1), readBits b (x - 1), readBits b (x + 1),
        readBits c (x - 1), readBits c x, readBits c (x + 1)].filter id).length := by
  cases br
  · exact CVLab.readBits_update a b c x az bz cz
  · exact CVLab.readBits_updateHighLife a b c x az bz cz

theorem updateRowBits_margin (br : BitRule) (a b c : Nat) (m : Nat)
    (ha : ∀ j ≤ m, a.testBit j = false)
    (hb : ∀ j ≤ m, b.testBit j = false)
    (hc : ∀ j ≤ m, c.testBit j = false) :
    ∀ j < m, (br.updateRowBits a b c).testBit j = false := by
  intro j hj
  have az : a.testBit 0 = false := ha 0 (by omega)
  have bz : b.testBit 0 = false := hb 0 (by omega)
  have cz : c.testBit 0 = false := hc 0 (by omega)
  rw [← readBits_nat, br.readBits_update a b c j az bz cz]
  have zeroAt (r : Nat) (hr : ∀ k ≤ m, r.testBit k = false) (t : Int) (ht : t ≤ m) :
      readBits r t = false := by
    unfold readBits
    split
    · exact hr t.toNat (by omega)
    · rfl
  rw [zeroAt a ha (j - 1) (by omega), zeroAt a ha j (by omega), zeroAt a ha (j + 1) (by omega),
      zeroAt b hb (j - 1) (by omega), zeroAt b hb j (by omega), zeroAt b hb (j + 1) (by omega),
      zeroAt c hc (j - 1) (by omega), zeroAt c hc j (by omega), zeroAt c hc (j + 1) (by omega)]
  simp [br.quiet]

end BitRule

/-! ## General Open Panels with Arbitrary Horizontal Seam Exit -/

/-- A bit-packed horizontal open slab with arbitrary horizontal exit offset `exit : Int`. -/
structure OpenPanel where
  exit : Int
  firstRow : Nat
  otherRows : List Nat
  deriving DecidableEq, Repr

namespace OpenPanel

def rows (panel : OpenPanel) : List Nat := panel.firstRow :: panel.otherRows

def height (panel : OpenPanel) : Nat := panel.rows.length

def stride (panel : OpenPanel) : Point := (panel.exit, panel.height)

/-- Pad row bitmasks left by `pad` bits so negative shifts up to `-(pad - 1)` stay lossless. -/
def bits (pad : Nat) (panel : OpenPanel) (y : Int) : Nat :=
  if 0 ≤ y then (panel.rows[y.toNat]?.getD 0) <<< pad else 0

def draw (pad : Nat) (panel : OpenPanel) : Config :=
  fun p => readBits (panel.bits pad p.2) (p.1 + pad)

theorem bits_outside (pad : Nat) (panel : OpenPanel) (y : Int)
    (outside : y < 0 ∨ (panel.height : Int) ≤ y) : panel.bits pad y = 0 := by
  unfold bits
  split
  · have beyond : panel.rows.length ≤ y.toNat := by unfold height at outside; omega
    simp [List.getElem?_eq_none beyond]
  · rfl

theorem bits_padding (pad : Nat) (panel : OpenPanel) (y : Int) (i : Nat) (padding : i < pad) :
    (panel.bits pad y).testBit i = false := by
  unfold bits
  split
  · have before : ¬ pad ≤ i := by omega
    simp only [Nat.testBit_shiftLeft, before, decide_false, Bool.false_and]
  · simp

theorem margin (pad : Nat) (panel : OpenPanel) (y d : Int) (bound : -(pad : Int) ≤ d) :
    ∀ j < (-d).toNat, (panel.bits pad y).testBit j = false := by
  intro j below
  exact panel.bits_padding pad y j (by omega)

theorem draw_shift (pad : Nat) (panel : OpenPanel) (d p : Point) (bound : -(pad : Int) ≤ d.1) :
    shift d (panel.draw pad) p = readBits (shiftBits d.1 (panel.bits pad (p.2 - d.2))) (p.1 + pad) := by
  rw [readBits_shift _ _ _ (panel.margin pad _ _ bound)]
  have index : p.1 + (pad : Int) - d.1 = p.1 - d.1 + pad := by omega
  simp [shift, draw, sub, index]

theorem shifted_bit_zero (pad : Nat) (panel : OpenPanel) (d y : Int) (bound : 1 - (pad : Int) ≤ d) :
    (shiftBits d (panel.bits pad y)).testBit 0 = false := by
  have sat := readBits_shift d (panel.bits pad y) 0 (panel.margin pad y d (by omega))
  rw [show (0 : Int) - d = -d by omega] at sat
  have zero : readBits (panel.bits pad y) (-d) = false := by
    unfold readBits
    split
    · exact panel.bits_padding pad y (-d).toNat (by omega)
    · rfl
  rw [← readBits_nat, ← zero]
  exact sat

def alphabet {Label : Type} (pad : Nat) (panel : Label → OpenPanel) : StackAlphabet Label where
  stride := fun label => (panel label).stride
  draw := fun label => (panel label).draw pad
  positive := by intro label; simp [stride, height, rows]
  supported := by
    intro label point outside
    rw [draw, bits_outside _ _ _ outside, readBits_zero]

def seamBits {Label : Type} (pad : Nat) (panel : Label → OpenPanel)
    (before : Option Label) (head : Label) (after : Option Label) (y : Int) : Nat :=
  let middle := panel head
  if y < 0 then
    match before with
    | none => 0
    | some prev => shiftBits (-(panel prev).exit) ((panel prev).bits pad (y + (panel prev).height))
  else if y < (middle.height : Int) then middle.bits pad y
  else
    match after with
    | none => 0
    | some next => shiftBits middle.exit ((panel next).bits pad (y - middle.height))

theorem seamBits_zero {Label : Type} (pad : Nat) (padPos : 1 ≤ pad) (panel : Label → OpenPanel)
    (exitRange : ∀ s, 1 - (pad : Int) ≤ (panel s).exit ∧ (panel s).exit ≤ (pad : Int) - 1)
    (before : Option Label) (head : Label) (after : Option Label) (y : Int) :
    (seamBits pad panel before head after y).testBit 0 = false := by
  unfold seamBits
  dsimp only
  split
  · cases before with
    | none => simp
    | some prev =>
      have bound := (exitRange prev).2
      exact (panel prev).shifted_bit_zero pad _ _ (by omega)
  · split
    · exact (panel head).bits_padding pad y 0 (by omega)
    · cases after with
      | none => simp
      | some next => exact (panel next).shifted_bit_zero pad _ _ (exitRange head).1

theorem seamBits_reads {Label : Type} (pad : Nat) (panel : Label → OpenPanel)
    (exitRange : ∀ s, 1 - (pad : Int) ≤ (panel s).exit ∧ (panel s).exit ≤ (pad : Int) - 1)
    (before : Option Label) (head : Label) (after : Option Label) (p : Point) :
    (alphabet pad panel).window before head after p =
      readBits (seamBits pad panel before head after p.2) (p.1 + pad) := by
  have noShift (config : Config) : shift (0, 0) config = config := by funext q; simp [shift, sub]
  by_cases top : p.2 < 0
  · simp only [StackAlphabet.window, StackAlphabet.input, joinRows, if_pos top, noShift, seamBits]
    cases before with
    | none => simp [StackAlphabet.preceding, emptyConfig]
    | some prev =>
      have bound := (exitRange prev).2
      have result := (panel prev).draw_shift pad (sub (0, 0) (panel prev).stride) p
        (by simp [sub, stride]; omega)
      simpa [StackAlphabet.preceding, alphabet, stride, sub, Int.sub_eq_add_neg] using result
  · simp only [StackAlphabet.window, StackAlphabet.input, joinRows, if_neg top, StackAlphabet.render,
      noShift, seamBits, alphabet, stride, Int.zero_add]
    by_cases middle : p.2 < (panel head).height
    · simp [middle, draw]
    · rw [if_neg middle, if_neg middle]
      cases after with
      | none => simp [StackAlphabet.render, emptyConfig]
      | some next =>
        have bound := (exitRange head).1
        have translated := (panel next).draw_shift pad (panel head).stride p (by simp [stride]; omega)
        simp only [Option.toList, StackAlphabet.render, joinRows, stride, add, Int.zero_add]
        split
        · exact translated
        · have outside : (panel next).height ≤ p.2 - (panel head).height := by omega
          rw [(panel next).bits_outside pad _ (Or.inr outside)]
          simp [StackAlphabet.render, emptyConfig, shiftBits]

private theorem filter_count_map (f : α → Bool) (xs : List α) :
    (xs.filter f).length = ((xs.map f).filter id).length := by
  induction xs with
  | nil => rfl
  | cons a rest ih => cases b : f a <;> simp [b, ih]

theorem seamBits_step {Label : Type} (br : BitRule) (pad : Nat) (padPos : 1 ≤ pad)
    (panel : Label → OpenPanel)
    (exitRange : ∀ s, 1 - (pad : Int) ≤ (panel s).exit ∧ (panel s).exit ≤ (pad : Int) - 1)
    (before : Option Label) (head : Label) (after : Option Label) (p : Point) :
    step br.toRule ((alphabet pad panel).window before head after) p =
      readBits (br.updateRowBits
        (seamBits pad panel before head after (p.2 - 1))
        (seamBits pad panel before head after p.2)
        (seamBits pad panel before head after (p.2 + 1))) (p.1 + pad) := by
  rw [br.readBits_update _ _ _ _
    (seamBits_zero pad padPos panel exitRange ..)
    (seamBits_zero pad padPos panel exitRange ..)
    (seamBits_zero pad padPos panel exitRange ..)]
  unfold step neighborCount
  rw [filter_count_map]
  simp only [moore, List.map_cons, List.map_nil, seamBits_reads pad panel exitRange, add,
    Int.add_zero, Int.zero_add, Int.sub_eq_add_neg, Int.add_assoc, Int.add_comm, Int.add_left_comm]

def checkBand {Label : Type} (br : BitRule) (pad : Nat) (panel : Label → OpenPanel)
    (advance : Label → Label) (dx : Label → Int)
    (before : Option Label) (head : Label) (after : Option Label) : Bool :=
  let row := seamBits pad panel before head after
  let passes := fun y : Int => br.updateRowBits (row (y - 1)) (row y) (row (y + 1)) ==
    shiftBits (dx head) ((panel (advance head)).bits pad y)
  ((List.range (panel head).height).all fun y => passes (y : Int)) &&
    (!before.isNone || passes (-1)) && (!after.isNone || passes (panel head).height)

theorem checkBand_sound {Label : Type} (br : BitRule) (pad : Nat) (padPos : 1 ≤ pad)
    (panel : Label → OpenPanel)
    (exitRange : ∀ s, 1 - (pad : Int) ≤ (panel s).exit ∧ (panel s).exit ≤ (pad : Int) - 1)
    (advance : Label → Label) (dx : Label → Int)
    (dxRange : ∀ s, -(pad : Int) ≤ dx s)
    (before : Option Label) (head : Label) (after : Option Label)
    (check : checkBand br pad panel advance dx before head after = true) :
    (alphabet pad panel).WindowProof br.toRule advance (fun s => (dx s, 0)) before head after := by
  intro p low high
  let row := seamBits pad panel before head after
  let passes := fun y : Int => br.updateRowBits (row (y - 1)) (row y) (row (y + 1)) ==
    shiftBits (dx head) ((panel (advance head)).bits pad y)
  have every : (((List.range (panel head).height).all fun y => passes (y : Int)) &&
      (!before.isNone || passes (-1)) && (!after.isNone || passes (panel head).height)) = true := check
  simp only [Bool.and_eq_true] at every
  have checkedRow : passes p.2 = true := by
    by_cases inner : 0 ≤ p.2 ∧ p.2 < (panel head).height
    · have bound : p.2.toNat < (panel head).height := (Int.toNat_lt inner.1).mpr inner.2
      have found := List.all_eq_true.mp every.1.1 p.2.toNat (List.mem_range.mpr bound)
      rw [Int.toNat_of_nonneg inner.1] at found
      exact found
    · by_cases top : p.2 < 0
      · cases before with
        | none =>
          have atTop : p.2 = -1 := by simp [StackAlphabet.leftHalo] at low; omega
          rw [atTop]
          simpa using every.1.2
        | some prev => simp [StackAlphabet.leftHalo] at low; omega
      · cases after with
        | none =>
          have atBottom : p.2 = (panel head).height := by
            simp [StackAlphabet.bandStop, alphabet, stride] at high
            omega
          rw [atBottom]
          simpa using every.2
        | some next => simp [StackAlphabet.bandStop, alphabet, stride] at high; omega
  rw [seamBits_step br pad padPos panel exitRange]
  have eqRow : br.updateRowBits (row (p.2 - 1)) (row p.2) (row (p.2 + 1)) =
      shiftBits (dx head) ((panel (advance head)).bits pad p.2) := beq_iff_eq.mp checkedRow
  rw [eqRow]
  have shifted := (panel (advance head)).draw_shift pad (dx head, 0) p (dxRange head)
  simpa [alphabet, Int.sub_zero] using shifted.symm

end OpenPanel

/-! ## General Open-Slab Grammar & Open Frames Filling Open Frames -/

/-- Core function iteration (avoiding Mathlib `f^[n]` notation). -/
def iterFn {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iterFn f k x)

theorem iterFn_succ {α : Type} (f : α → α) (k : Nat) (x : α) :
    iterFn f (k + 1) x = f (iterFn f k x) := rfl

/-- A rule-parametric, period-parametric open-slab grammar with certified local windows. -/
structure OpenGrammar (Label : Type) where
  br : BitRule
  pad : Nat
  padPos : 1 ≤ pad
  period : Nat
  totalDx : Int
  panel : Label → OpenPanel
  exitRange : ∀ s, 1 - (pad : Int) ≤ (panel s).exit ∧ (panel s).exit ≤ (pad : Int) - 1
  advance : Label → Label
  stepDx : Label → Int
  dxRange : ∀ s, -(pad : Int) ≤ stepDx s
  starts : Label → Bool
  finishes : Label → Bool
  edge : Label → Label → Prop
  sameHeight : ∀ s, (panel (advance s)).height = (panel s).height
  advance_edge : ∀ a b, edge a b → edge (advance a) (advance b)
  seam_shift : ∀ a b, edge a b → stepDx a + (panel (advance a)).exit = (panel a).exit + stepDx b
  caps_advance : ∀ s, (starts s = true → starts (advance s) = true) ∧
                      (finishes s = true → finishes (advance s) = true)
  phase_cycle : ∀ s, iterFn advance period s = s
  start_totalDx : ∀ s, starts s = true →
    ((List.range period).map (fun k => stepDx (iterFn advance k s))).sum = totalDx
  window_sound : ∀ head before after,
    (match before with | none => starts head = true | some prev => edge prev head) →
    (match after with | none => finishes head = true | some next => edge head next) →
    (OpenPanel.alphabet pad panel).WindowProof br.toRule advance (fun s => (stepDx s, 0)) before head after

namespace OpenGrammar

variable {Label : Type} (g : OpenGrammar Label)

def alphabet : StackAlphabet Label := OpenPanel.alphabet g.pad g.panel
def delta (s : Label) : Point := (g.stepDx s, 0)

def Before (before : Option Label) (head : Label) : Prop :=
  match before with
  | none => g.starts head = true
  | some prev => g.edge prev head

def After (head : Label) (after : Option Label) : Prop :=
  match after with
  | none => g.finishes head = true
  | some next => g.edge head next

def TailLegal : Label → List Label → Prop
  | head, [] => g.finishes head = true
  | head, next :: tail => g.edge head next ∧ TailLegal next tail

def Legal (head : Label) (tail : List Label) : Prop :=
  g.starts head = true ∧ g.TailLegal head tail

theorem TailLegal.adjacent (head : Label) (tail : List Label) (closed : g.TailLegal head tail) :
    adjacent g.edge (head :: tail) := by
  induction tail generalizing head with
  | nil => trivial
  | cons next tail ih => exact ⟨closed.1, ih next closed.2⟩

theorem TailLegal.certified (head : Label) (tail : List Label) (closed : g.TailLegal head tail)
    (before : Option Label) (hasBefore : g.Before before head) :
    g.alphabet.Certified g.br.toRule g.advance g.delta before head tail := by
  induction tail generalizing head before with
  | nil => exact g.window_sound head before none hasBefore closed
  | cons next tail ih =>
    exact ⟨g.window_sound head before (some next) hasBefore closed.1,
           ih next closed.2 (some head) closed.1⟩

theorem Legal.advance (head : Label) (tail : List Label) (accepted : g.Legal head tail) :
    g.Legal (g.advance head) (tail.map g.advance) := by
  refine ⟨(g.caps_advance head).1 accepted.1, ?_⟩
  have rest := accepted.2
  clear accepted
  induction tail generalizing head with
  | nil => exact (g.caps_advance head).2 rest
  | cons next tail ih => exact ⟨g.advance_edge head next rest.1, ih next rest.2⟩

theorem Legal.advanceIter (k : Nat) (head : Label) (tail : List Label) (accepted : g.Legal head tail) :
    g.Legal (iterFn g.advance k head) (tail.map (iterFn g.advance k)) := by
  induction k with
  | zero =>
    change g.Legal head (tail.map id)
    simpa using accepted
  | succ k ih =>
    have hmap : tail.map (iterFn g.advance (k + 1)) = (tail.map (iterFn g.advance k)).map g.advance := by
      rw [List.map_map]; rfl
    rw [iterFn_succ, hmap]
    exact Legal.advance g _ _ ih

theorem word_step (head : Label) (tail : List Label) (accepted : g.Legal head tail) (origin : Point) :
    step g.br.toRule (g.alphabet.render origin (head :: tail)) =
      g.alphabet.render (add origin (g.delta head)) ((g.advance head) :: tail.map g.advance) := by
  apply g.alphabet.render_step g.br.toRule g.br.quiet g.edge g.advance g.delta
    (fun _ => rfl) (fun s => by simp [alphabet, OpenPanel.alphabet, OpenPanel.stride, g.sameHeight s])
    (fun a b e => by
      apply Prod.ext
      · simpa [delta, alphabet, OpenPanel.alphabet, OpenPanel.stride, add] using g.seam_shift a b e
      · simp [delta, alphabet, OpenPanel.alphabet, OpenPanel.stride, add, g.sameHeight a])
    head tail (TailLegal.adjacent g head tail accepted.2)
    (TailLegal.certified g head tail accepted.2 none accepted.1) origin

private theorem intList_sum_append (xs ys : List Int) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons a rest ih => simp [ih, Int.add_assoc]

def iterDx (head : Label) (k : Nat) : Int :=
  ((List.range k).map (fun i => g.stepDx (iterFn g.advance i head))).sum

theorem iterDx_succ (head : Label) (k : Nat) :
    g.iterDx head (k + 1) = g.iterDx head k + g.stepDx (iterFn g.advance k head) := by
  simp [iterDx, List.range_succ, List.map_append, intList_sum_append]

theorem word_evolve (k : Nat) (head : Label) (tail : List Label) (accepted : g.Legal head tail)
    (origin : Point) :
    evolve g.br.toRule k (g.alphabet.render origin (head :: tail)) =
      g.alphabet.render (add origin (g.iterDx head k, 0))
        ((iterFn g.advance k head) :: tail.map (iterFn g.advance k)) := by
  induction k with
  | zero =>
    have h0 : add origin (g.iterDx head 0, 0) = origin := by
      apply Prod.ext <;> simp [add, iterDx]
    have hmap : tail.map (iterFn g.advance 0) = tail := by
      change tail.map id = tail; simp
    simp [evolve, h0, hmap, iterFn]
  | succ k ih =>
    rw [evolve, ih, g.word_step _ _ (Legal.advanceIter g k head tail accepted)]
    have hpt : add (add origin (g.iterDx head k, 0)) (g.delta (iterFn g.advance k head)) =
        add origin (g.iterDx head (k + 1), 0) := by
      apply Prod.ext
      · simp [add, delta, g.iterDx_succ, Int.add_assoc]
      · simp [add, delta]
    have hmap : (tail.map (iterFn g.advance k)).map g.advance = tail.map (iterFn g.advance (k + 1)) := by
      rw [List.map_map]; rfl
    rw [hpt, hmap, iterFn_succ]

/-- Universal local-to-global return theorem for ANY rule-parametric `OpenGrammar`. -/
theorem word_returns (head : Label) (tail : List Label) (accepted : g.Legal head tail)
    (origin : Point) :
    returns g.br.toRule g.period (g.totalDx, 0) (g.alphabet.render origin (head :: tail)) := by
  unfold returns
  rw [g.word_evolve g.period head tail accepted origin]
  have hdx : g.iterDx head g.period = g.totalDx := g.start_totalDx head accepted.1
  rw [hdx, g.phase_cycle head]
  have htail : tail.map (iterFn g.advance g.period) = tail := by
    clear accepted
    induction tail with
    | nil => rfl
    | cons x xs ih => simp [g.phase_cycle x, ih]
  rw [htail]
  have hcomm : add origin (g.totalDx, 0) = add (g.totalDx, 0) origin := by
    apply Prod.ext <;> simp [add, Int.add_comm]
  rw [hcomm, g.alphabet.render_shift]

/-! ### Typed Open Paths, Open Frames Filling Open Frames, and Context Substitutability -/

def lastOf (a : Label) (xs : List Label) : Label := (a :: xs).getLast (by simp)

structure OpenPath (a b : Label) where
  tail : List Label
  connected : adjacent g.edge (a :: tail)
  last_eq : lastOf a tail = b

def OpenPath.word {g : OpenGrammar Label} {a b : Label} (p : g.OpenPath a b) : List Label := a :: p.tail

theorem OpenPath.ext_tail {g : OpenGrammar Label} {a b : Label} {p q : g.OpenPath a b}
    (h : p.tail = q.tail) : p = q := by
  cases p; cases q; cases h; rfl

def OpenPath.single (g : OpenGrammar Label) (a : Label) : g.OpenPath a a := ⟨[], trivial, rfl⟩

private theorem adjacent_append (a c : Label) (xs ys : List Label)
    (left : adjacent g.edge (a :: xs)) (right : adjacent g.edge (c :: ys))
    (seam : g.edge (lastOf a xs) c) :
    adjacent g.edge ((a :: xs) ++ (c :: ys)) := by
  induction xs generalizing a with
  | nil => exact ⟨seam, right⟩
  | cons b xs ih =>
    exact ⟨left.1, ih b left.2
      (by simpa only [lastOf, List.getLast_cons (by simp : b :: xs ≠ [])] using seam)⟩

def OpenPath.join {g : OpenGrammar Label} {a b c d : Label}
    (p : g.OpenPath a b) (q : g.OpenPath c d) (seam : g.edge b c) :
    g.OpenPath a d :=
  ⟨p.tail ++ q.word,
    g.adjacent_append a c p.tail q.tail p.connected q.connected (p.last_eq.symm ▸ seam),
    by
      change ((a :: p.tail) ++ (c :: q.tail)).getLast _ = d
      rw [List.getLast_append_of_ne_nil _ (by simp)]
      exact q.last_eq⟩

theorem OpenPath.join_assoc {g : OpenGrammar Label} {a b c d e f : Label}
    (p : g.OpenPath a b) (q : g.OpenPath c d) (r : g.OpenPath e f)
    (s1 : g.edge b c) (s2 : g.edge d e) :
    (p.join q s1).join r s2 = p.join (q.join r s2) s1 :=
  OpenPath.ext_tail (by simp [OpenPath.join, OpenPath.word, List.append_assoc])

def OpenPath.decode {g : OpenGrammar Label} {a b : Label} (p : g.OpenPath a b) (origin : Point) : Config :=
  g.alphabet.render origin p.word

private theorem tailLegal_of_adjacent (a : Label) (xs : List Label)
    (edges : adjacent g.edge (a :: xs)) (cap : g.finishes (lastOf a xs) = true) :
    g.TailLegal a xs := by
  induction xs generalizing a with
  | nil => exact cap
  | cons b xs ih =>
    exact ⟨edges.1, ih b edges.2
      (by simpa only [lastOf, List.getLast_cons (by simp : b :: xs ≠ [])] using cap)⟩

theorem OpenPath.closed_legal {g : OpenGrammar Label} {a b : Label} (p : g.OpenPath a b)
    (first : g.starts a = true) (last : g.finishes b = true) : g.Legal a p.tail :=
  ⟨first, g.tailLegal_of_adjacent a p.tail p.connected (p.last_eq.symm ▸ last)⟩

theorem OpenPath.closed_returns {g : OpenGrammar Label} {a b : Label} (p : g.OpenPath a b)
    (first : g.starts a = true) (last : g.finishes b = true) (origin : Point) :
    returns g.br.toRule g.period (g.totalDx, 0) (p.decode origin) :=
  g.word_returns a p.tail (p.closed_legal first last) origin

/-- Open frames with endpoint-typed slots that can be filled by other open frames or terminal paths. -/
inductive OpenFrame (Slot : Label × Label → Type) : Label → Label → Type where
  | single (a : Label) : OpenFrame Slot a a
  | slot : Slot (a, b) → OpenFrame Slot a b
  | join : OpenFrame Slot a b → OpenFrame Slot c d → g.edge b c → OpenFrame Slot a d

def OpenFrame.eval {g : OpenGrammar Label} {Slot : Label × Label → Type} :
    g.OpenFrame Slot a b → (∀ {u v}, Slot (u, v) → g.OpenPath u v) → g.OpenPath a b
  | .single a, _ => OpenPath.single g a
  | .slot name, fill => fill name
  | .join p q seam, fill => (p.eval fill).join (q.eval fill) seam

def OpenFrame.substitute {g : OpenGrammar Label} {Slot Next : Label × Label → Type} :
    g.OpenFrame Slot a b → (∀ {u v}, Slot (u, v) → g.OpenFrame Next u v) → g.OpenFrame Next a b
  | .single a, _ => .single a
  | .slot name, repl => repl name
  | .join p q seam, repl => .join (p.substitute repl) (q.substitute repl) seam

theorem OpenFrame.eval_substitute {g : OpenGrammar Label} {Slot Next : Label × Label → Type}
    (frame : g.OpenFrame Slot a b)
    (repl : ∀ {u v}, Slot (u, v) → g.OpenFrame Next u v)
    (fill : ∀ {u v}, Next (u, v) → g.OpenPath u v) :
    (frame.substitute repl).eval fill = frame.eval (fun name => (repl name).eval fill) := by
  induction frame with
  | single _ => rfl
  | slot _ => rfl
  | join _ _ _ hp hq => simp only [substitute, eval, hp, hq]

theorem OpenFrame.substitute_assoc {g : OpenGrammar Label} {Slot Mid Next : Label × Label → Type}
    (frame : g.OpenFrame Slot a b)
    (f1 : ∀ {u v}, Slot (u, v) → g.OpenFrame Mid u v)
    (f2 : ∀ {u v}, Mid (u, v) → g.OpenFrame Next u v) :
    (frame.substitute f1).substitute f2 =
      frame.substitute (fun name => (f1 name).substitute f2) := by
  induction frame with
  | single _ => rfl
  | slot _ => rfl
  | join _ _ _ hp hq => simp only [substitute, hp, hq]

theorem OpenFrame.closed_returns {g : OpenGrammar Label} {Slot : Label × Label → Type}
    (frame : g.OpenFrame Slot a b) (first : g.starts a = true) (last : g.finishes b = true)
    (fill : ∀ {u v}, Slot (u, v) → g.OpenPath u v) (origin : Point) :
    returns g.br.toRule g.period (g.totalDx, 0) ((frame.eval fill).decode origin) :=
  (frame.eval fill).closed_returns first last origin

/-- Behavioral interface refinement: endpoint pair `(a₂, b₂)` can replace `(a₁, b₁)` in ANY
    enclosing context whenever it accepts every predecessor of `a₁` and every successor of `b₁`. -/
def InterfaceRefines (a₁ b₁ a₂ b₂ : Label) : Prop :=
  (∀ x, g.Before x a₁ → g.Before x a₂) ∧ (∀ y, g.After b₁ y → g.After b₂ y)

/-- Context substitutability without re-checking the enclosing physical structure:
    any open path `(a₁, b₁)` inside an arbitrary valid prefix/suffix can be replaced
    by any interface-compatible open path `(a₂, b₂)` (even with different boundary pixels!). -/
theorem context_subst_returns
    {s0 p0 a₁ b₁ a₂ b₂ q0 t0 : Label}
    (preCtx : g.OpenPath s0 p0) (sufCtx : g.OpenPath q0 t0)
    (hStart : g.starts s0 = true) (hEnd : g.finishes t0 = true)
    (hPre : g.edge p0 a₁) (hSuf : g.edge b₁ q0)
    (compat : g.InterfaceRefines a₁ b₁ a₂ b₂)
    (mid₂ : g.OpenPath a₂ b₂) (origin : Point) :
    returns g.br.toRule g.period (g.totalDx, 0)
      (((preCtx.join mid₂ (compat.1 (some p0) hPre)).join sufCtx (compat.2 (some q0) hSuf)).decode origin) :=
  ((preCtx.join mid₂ (compat.1 (some p0) hPre)).join sufCtx (compat.2 (some q0) hSuf)).closed_returns
    hStart hEnd origin

end OpenGrammar

/-! ## Local-to-Global Causal Indivisibility Theory -/

def cutUpper (cut : Int) (X : Config) : Config := fun p => if p.2 < cut then X p else false
def cutLower (cut : Int) (X : Config) : Config := fun p => if cut ≤ p.2 then X p else false

/-- A configuration is vertically indivisible at row cut `cut` for target `(r, P, dx)`
    if splitting at `cut` cannot yield two independent valid `(r, P, dx)` configurations. -/
def VerticallyIndivisibleAt (r : Rule) (P : Nat) (dx : Int) (X : Config) (cut : Int) : Prop :=
  ¬ (returns r P (dx, 0) (cutUpper cut X) ∧ returns r P (dx, 0) (cutLower cut X))

/-- Local `2P`-row upper collar immediately above `cut`: rows `[cut - 2P, cut)`. -/
def upperCollar (P : Nat) (cut : Int) (X : Config) : Config :=
  fun p => if cut - 2 * (P : Int) ≤ p.2 ∧ p.2 < cut then X p else false

/-- Local `2P`-row lower collar immediately below `cut`: rows `[cut, cut + 2P)`. -/
def lowerCollar (P : Nat) (cut : Int) (X : Config) : Config :=
  fun p => if cut ≤ p.2 ∧ p.2 < cut + 2 * (P : Int) then X p else false

/-- Radius-`P` local upper-collar failure refutes global return of `cutUpper cut X`
    regardless of the configuration above row `cut - 2P` (arbitrary recursion depth!). -/
theorem upper_collar_indivisible (r : Rule) (P : Nat) (dx : Int) (X : Config) (cut : Int)
    (q : Point) (hq : cut - (P : Int) ≤ q.2)
    (hfail : evolve r P (upperCollar P cut X) q ≠ shift (dx, 0) (upperCollar P cut X) q) :
    ¬ returns r P (dx, 0) (cutUpper cut X) := by
  intro hret
  have hagree : agreeWithin P q (cutUpper cut X) (upperCollar P cut X) := by
    intro z hz
    have hlow : cut - 2 * (P : Int) ≤ z.2 := by omega
    unfold cutUpper upperCollar
    by_cases hlt : z.2 < cut
    · simp [hlt, hlow]
    · simp [hlt]
  have hev : evolve r P (cutUpper cut X) q = evolve r P (upperCollar P cut X) q :=
    evolve_local r P hagree
  have hsh : shift (dx, 0) (cutUpper cut X) q = shift (dx, 0) (upperCollar P cut X) q := by
    unfold shift cutUpper upperCollar sub
    dsimp only
    rw [Int.sub_zero]
    have hlow : cut - 2 * (P : Int) ≤ q.2 := by omega
    by_cases hlt : q.2 < cut
    · simp [hlt, hlow]
    · simp [hlt]
  have hqeq := congrFun hret q
  rw [hev, hsh] at hqeq
  exact hfail hqeq

/-- Radius-`P` local lower-collar failure refutes global return of `cutLower cut X`
    regardless of the configuration below row `cut + 2P` (arbitrary recursion depth!). -/
theorem lower_collar_indivisible (r : Rule) (P : Nat) (dx : Int) (X : Config) (cut : Int)
    (q : Point) (hq : q.2 < cut + (P : Int))
    (hfail : evolve r P (lowerCollar P cut X) q ≠ shift (dx, 0) (lowerCollar P cut X) q) :
    ¬ returns r P (dx, 0) (cutLower cut X) := by
  intro hret
  have hagree : agreeWithin P q (cutLower cut X) (lowerCollar P cut X) := by
    intro z hz
    have hhi : z.2 < cut + 2 * (P : Int) := by omega
    unfold cutLower lowerCollar
    by_cases hge : cut ≤ z.2
    · simp [hge, hhi]
    · simp [hge]
  have hev : evolve r P (cutLower cut X) q = evolve r P (lowerCollar P cut X) q :=
    evolve_local r P hagree
  have hsh : shift (dx, 0) (cutLower cut X) q = shift (dx, 0) (lowerCollar P cut X) q := by
    unfold shift cutLower lowerCollar sub
    dsimp only
    rw [Int.sub_zero]
    have hhi : q.2 < cut + 2 * (P : Int) := by omega
    by_cases hge : cut ≤ q.2
    · simp [hge, hhi]
    · simp [hge]
  have hqeq := congrFun hret q
  rw [hev, hsh] at hqeq
  exact hfail hqeq

/-! ### Bit-Parallel Finite Band Evolution & Executable Collar Indivisibility Checkers -/

/-- Row lookup for a finite bit-packed band starting at row `y0`. -/
def bandRow (rows : List Nat) (y0 y : Int) : Nat :=
  if y0 ≤ y then rows[(y - y0).toNat]?.getD 0 else 0

/-- 2D configuration represented by a finite list of `pad`-shifted row bitmasks starting at `y0`. -/
def bandConfig (pad : Nat) (y0 : Int) (rows : List Nat) : Config :=
  fun p => readBits (bandRow rows y0 p.2) (p.1 + pad)

/-- Advance a finite bit-packed band by one step, expanding by 1 row above and 1 row below. -/
def stepBandBits (br : BitRule) (rows : List Nat) : List Nat :=
  let get (i : Int) : Nat := if 0 ≤ i then rows[i.toNat]?.getD 0 else 0
  (List.range (rows.length + 2)).map fun (k : Nat) =>
    let y : Int := (k : Int) - 1
    br.updateRowBits (get (y - 1)) (get y) (get (y + 1))

def evolveBandBits (br : BitRule) : Nat → List Nat → List Nat
  | 0, rows => rows
  | k + 1, rows => stepBandBits br (evolveBandBits br k rows)

theorem bandRow_outside (rows : List Nat) (y0 y : Int)
    (out : y < y0 ∨ y0 + (rows.length : Int) ≤ y) : bandRow rows y0 y = 0 := by
  unfold bandRow
  split
  · have hge : rows.length ≤ (y - y0).toNat := by omega
    simp [List.getElem?_eq_none hge]
  · rfl

theorem stepBandBits_length (br : BitRule) (rows : List Nat) :
    (stepBandBits br rows).length = rows.length + 2 := by
  simp [stepBandBits]

theorem stepBandBits_margin (br : BitRule) (rows : List Nat) (m : Nat)
    (hrows : ∀ r ∈ rows, ∀ j ≤ m, r.testBit j = false) :
    ∀ r ∈ stepBandBits br rows, ∀ j < m, r.testBit j = false := by
  intro r hr j hj
  simp only [stepBandBits, List.mem_map, List.mem_range] at hr
  rcases hr with ⟨k, _, rfl⟩
  have hget (i : Int) : ∀ t ≤ m, (if 0 ≤ i then rows[i.toNat]?.getD 0 else 0).testBit t = false := by
    intro t ht
    split
    · cases h : rows[i.toNat]? with
      | none => simp
      | some v => exact hrows v (List.mem_of_getElem? h) t ht
    · simp
  exact br.updateRowBits_margin _ _ _ m (hget _) (hget _) (hget _) j hj

theorem evolveBandBits_margin (br : BitRule) (steps : Nat) (rows : List Nat) (m : Nat)
    (hsteps : steps ≤ m) (hrows : ∀ r ∈ rows, ∀ j ≤ m, r.testBit j = false) :
    ∀ r ∈ evolveBandBits br steps rows, ∀ j ≤ m - steps, r.testBit j = false := by
  induction steps generalizing m with
  | zero => simpa [evolveBandBits] using hrows
  | succ k ih =>
    intro r hr j hj
    have hprev := ih m (by omega) hrows
    exact stepBandBits_margin br (evolveBandBits br k rows) (m - k) hprev r hr j (by omega)

private theorem filter_count_map' (f : α → Bool) (xs : List α) :
    (xs.filter f).length = ((xs.map f).filter id).length := by
  induction xs with
  | nil => rfl
  | cons a rest ih => cases b : f a <;> simp [b, ih]

theorem stepBandBits_sound (br : BitRule) (pad : Nat) (y0 : Int) (rows : List Nat)
    (hzero : ∀ r ∈ rows, r.testBit 0 = false) :
    step br.toRule (bandConfig pad y0 rows) = bandConfig pad (y0 - 1) (stepBandBits br rows) := by
  funext p
  have hrow0 (y : Int) : (bandRow rows y0 y).testBit 0 = false := by
    unfold bandRow
    split
    · cases h : rows[(y - y0).toNat]? with
      | none => simp
      | some v => exact hzero v (List.mem_of_getElem? h)
    · simp
  have hstep : step br.toRule (bandConfig pad y0 rows) p =
      readBits (br.updateRowBits (bandRow rows y0 (p.2 - 1)) (bandRow rows y0 p.2)
        (bandRow rows y0 (p.2 + 1))) (p.1 + pad) := by
    rw [br.readBits_update _ _ _ _ (hrow0 _) (hrow0 _) (hrow0 _)]
    unfold step neighborCount
    rw [filter_count_map']
    simp only [moore, List.map_cons, List.map_nil, bandConfig, add,
      Int.add_zero, Int.zero_add, Int.sub_eq_add_neg, Int.add_assoc, Int.add_comm, Int.add_left_comm]
  rw [hstep]
  unfold bandConfig
  congr 1
  by_cases inside : y0 - 1 ≤ p.2 ∧ p.2 < y0 + (rows.length : Int) + 1
  · unfold bandRow
    rw [if_pos inside.1]
    have hlt : (p.2 - (y0 - 1)).toNat < rows.length + 2 := by omega
    simp only [stepBandBits, List.getElem?_map, List.getElem?_range hlt]
    dsimp only [Option.map]
    rw [Option.getD_some]
    have hidx (d : Int) :
        (if 0 ≤ (((p.2 - (y0 - 1)).toNat : Int) - 1) + d
         then rows[((((p.2 - (y0 - 1)).toNat : Int) - 1) + d).toNat]?.getD 0
         else 0) = bandRow rows y0 (p.2 + d) := by
      unfold bandRow
      have heq : (((p.2 - (y0 - 1)).toNat : Int) - 1) + d = (p.2 + d) - y0 := by omega
      rw [heq]
      by_cases hnon : y0 ≤ p.2 + d
      · rw [if_pos (by omega), if_pos hnon]
      · rw [if_neg (by omega), if_neg hnon]
    have h1 : (if 0 ≤ (((p.2 - (y0 - 1)).toNat : Int) - 1) - 1
               then rows[((((p.2 - (y0 - 1)).toNat : Int) - 1) - 1).toNat]?.getD 0
               else 0) = bandRow rows y0 (p.2 - 1) := by
      simpa [Int.sub_eq_add_neg] using hidx (-1)
    have h2 : (if 0 ≤ (((p.2 - (y0 - 1)).toNat : Int) - 1)
               then rows[((((p.2 - (y0 - 1)).toNat : Int) - 1)).toNat]?.getD 0
               else 0) = bandRow rows y0 p.2 := by
      simpa [Int.add_zero] using hidx 0
    have h3 : (if 0 ≤ (((p.2 - (y0 - 1)).toNat : Int) - 1) + 1
               then rows[((((p.2 - (y0 - 1)).toNat : Int) - 1) + 1).toNat]?.getD 0
               else 0) = bandRow rows y0 (p.2 + 1) := hidx 1
    change br.updateRowBits (bandRow rows y0 (p.2 - 1)) (bandRow rows y0 p.2) (bandRow rows y0 (p.2 + 1)) = _
    rw [h1, h2, h3]
  · rw [bandRow_outside (stepBandBits br rows) (y0 - 1) p.2 (by rw [stepBandBits_length]; omega)]
    have ha : bandRow rows y0 (p.2 - 1) = 0 := bandRow_outside rows y0 (p.2 - 1) (by omega)
    have hb : bandRow rows y0 p.2 = 0 := bandRow_outside rows y0 p.2 (by omega)
    have hc : bandRow rows y0 (p.2 + 1) = 0 := bandRow_outside rows y0 (p.2 + 1) (by omega)
    rw [ha, hb, hc]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit, ← readBits_nat, br.readBits_update 0 0 0 i (by simp) (by simp) (by simp)]
    simp [br.quiet]

theorem evolveBandBits_sound (br : BitRule) (pad : Nat) (y0 : Int) (steps : Nat) (rows : List Nat)
    (hmargin : ∀ r ∈ rows, ∀ j ≤ steps, r.testBit j = false) :
    evolve br.toRule steps (bandConfig pad y0 rows) =
      bandConfig pad (y0 - (steps : Int)) (evolveBandBits br steps rows) := by
  induction steps with
  | zero => simp [evolve, evolveBandBits]
  | succ k ih =>
    have hmk : ∀ r ∈ rows, ∀ j ≤ k, r.testBit j = false := fun r hr j hj => hmargin r hr j (by omega)
    rw [evolve, ih hmk, stepBandBits_sound]
    · have hy : y0 - (k : Int) - 1 = y0 - ((k + 1 : Nat) : Int) := by omega
      simp only [evolveBandBits, hy]
    · intro r hr
      exact evolveBandBits_margin br k rows (k + 1) (by omega) hmargin r hr 0 (by omega)

/-- Helper: check if two row bitmasks differ when `target` is shifted by `dx`. -/
def checkBandDiffAt (br : BitRule) (P : Nat) (dx : Int) (rows : List Nat) (yRel : Int) : Bool :=
  let evolved := evolveBandBits br P rows
  let got := bandRow evolved (-(P : Int)) yRel
  let expected := shiftBits dx (bandRow rows 0 yRel)
  got != expected

/-- Executable checker for upper collar failure: `rows` gives the `2P` rows `[cut - 2P, cut)`
    (indexed as `yRel ∈ [0, 2P)`), and we test rows `yRel ∈ [P, 3P)`. -/
def checkUpperCollar (br : BitRule) (P : Nat) (dx : Int) (rows : List Nat) : Bool :=
  (List.range (2 * P)).any fun k => checkBandDiffAt br P dx rows ((P + k : Nat) : Int)

/-- Executable checker for lower collar failure: `rows` gives the `2P` rows `[cut, cut + 2P)`
    (indexed as `yRel ∈ [0, 2P)`), and we test rows `yRel ∈ [-P, P)`. -/
def checkLowerCollar (br : BitRule) (P : Nat) (dx : Int) (rows : List Nat) : Bool :=
  (List.range (2 * P)).any fun k => checkBandDiffAt br P dx rows ((k : Int) - (P : Int))

theorem checkBandDiffAt_sound (br : BitRule) (pad : Nat) (P : Nat) (dx : Int)
    (y0 : Int) (rows : List Nat) (yRel : Int)
    (hmargin : ∀ r ∈ rows, ∀ j ≤ P, r.testBit j = false)
    (hdxMargin : ∀ r ∈ rows, ∀ j < (-dx).toNat, r.testBit j = false)
    (hdiff : checkBandDiffAt br P dx rows yRel = true) :
    ∃ x : Int, evolve br.toRule P (bandConfig pad y0 rows) (x, y0 + yRel) ≠
               shift (dx, 0) (bandConfig pad y0 rows) (x, y0 + yRel) := by
  unfold checkBandDiffAt at hdiff
  have hne : bandRow (evolveBandBits br P rows) (-(P : Int)) yRel ≠
             shiftBits dx (bandRow rows 0 yRel) := bne_iff_ne.mp hdiff
  have hbit : ∃ i : Nat, (bandRow (evolveBandBits br P rows) (-(P : Int)) yRel).testBit i ≠
                          (shiftBits dx (bandRow rows 0 yRel)).testBit i := by
    apply Classical.byContradiction
    intro hall
    apply hne
    apply Nat.eq_of_testBit_eq
    intro i
    apply Classical.byContradiction
    intro hi
    exact hall ⟨i, hi⟩
  rcases hbit with ⟨i, hi⟩
  refine ⟨(i : Int) - (pad : Int), ?_⟩
  rw [evolveBandBits_sound br pad y0 P rows hmargin]
  have hrow1 : bandRow (evolveBandBits br P rows) (y0 - (P : Int)) (y0 + yRel) =
               bandRow (evolveBandBits br P rows) (-(P : Int)) yRel := by
    unfold bandRow
    have heq : y0 + yRel - (y0 - (P : Int)) = yRel - (-(P : Int)) := by omega
    have hcond : (y0 - (P : Int) ≤ y0 + yRel) ↔ (-(P : Int) ≤ yRel) := by omega
    simp only [heq, hcond]
  have hrow2 : bandRow rows y0 (y0 + yRel) = bandRow rows 0 yRel := by
    unfold bandRow
    have heq : y0 + yRel - y0 = yRel - 0 := by omega
    have hcond : (y0 ≤ y0 + yRel) ↔ (0 ≤ yRel) := by omega
    simp only [heq, hcond]
  have hbm : ∀ j < (-dx).toNat, (bandRow rows 0 yRel).testBit j = false := by
    intro j hj
    unfold bandRow
    split
    · cases h : rows[(yRel - 0).toNat]? with
      | none => simp
      | some v => exact hdxMargin v (List.mem_of_getElem? h) j hj
    · simp
  have hidx : ((i : Int) - (pad : Int)) + (pad : Int) = (i : Int) := by omega
  have hidx2 : ((i : Int) - (pad : Int)) - dx + (pad : Int) = (i : Int) - dx := by omega
  unfold bandConfig shift sub
  dsimp only
  rw [Int.sub_zero, hrow1, hrow2, hidx, hidx2, readBits_nat, ← readBits_shift dx _ (i : Int) hbm, readBits_nat]
  exact hi

theorem checkUpperCollar_sound (br : BitRule) (pad : Nat) (P : Nat) (dx : Int)
    (X : Config) (cut : Int) (rows : List Nat)
    (hcollar : upperCollar P cut X = bandConfig pad (cut - 2 * (P : Int)) rows)
    (hmargin : ∀ r ∈ rows, ∀ j ≤ P, r.testBit j = false)
    (hdxMargin : ∀ r ∈ rows, ∀ j < (-dx).toNat, r.testBit j = false)
    (hcheck : checkUpperCollar br P dx rows = true) :
    ¬ returns br.toRule P (dx, 0) (cutUpper cut X) := by
  simp only [checkUpperCollar, List.any_eq_true, List.mem_range] at hcheck
  rcases hcheck with ⟨k, _, hdiff⟩
  obtain ⟨x, hne⟩ := checkBandDiffAt_sound br pad P dx (cut - 2 * (P : Int)) rows ((P + k : Nat) : Int)
    hmargin hdxMargin hdiff
  rw [← hcollar] at hne
  exact upper_collar_indivisible br.toRule P dx X cut (x, (cut - 2 * (P : Int)) + ((P + k : Nat) : Int))
    (by dsimp only; omega) hne

theorem checkLowerCollar_sound (br : BitRule) (pad : Nat) (P : Nat) (dx : Int)
    (X : Config) (cut : Int) (rows : List Nat)
    (hcollar : lowerCollar P cut X = bandConfig pad cut rows)
    (hmargin : ∀ r ∈ rows, ∀ j ≤ P, r.testBit j = false)
    (hdxMargin : ∀ r ∈ rows, ∀ j < (-dx).toNat, r.testBit j = false)
    (hcheck : checkLowerCollar br P dx rows = true) :
    ¬ returns br.toRule P (dx, 0) (cutLower cut X) := by
  simp only [checkLowerCollar, List.any_eq_true, List.mem_range] at hcheck
  rcases hcheck with ⟨k, hk, hdiff⟩
  obtain ⟨x, hne⟩ := checkBandDiffAt_sound br pad P dx cut rows ((k : Int) - (P : Int))
    hmargin hdxMargin hdiff
  rw [← hcollar] at hne
  exact lower_collar_indivisible br.toRule P dx X cut (x, cut + ((k : Int) - (P : Int)))
    (by dsimp only; omega) hne

/-! ### General Minimal Period-2 Lemma (complementing `CVLab/Periods.lean`) -/

private theorem bottommost (cells : List Point) (nonempty : cells ≠ []) :
    ∃ p ∈ cells, ∀ q ∈ cells, q.2 ≤ p.2 := by
  induction cells with
  | nil => contradiction
  | cons head tail ih =>
    by_cases empty : tail = []
    · subst tail
      refine ⟨head, by simp, fun q mem => ?_⟩
      have hq : q = head := by simpa using mem
      rw [hq]; exact Int.le_refl _
    · obtain ⟨last, member, maximal⟩ := ih empty
      by_cases later : head.2 ≤ last.2
      · refine ⟨last, List.mem_cons_of_mem head member, fun q found => ?_⟩
        rcases List.mem_cons.mp found with rfl | inTail
        · exact later
        · exact maximal q inTail
      · refine ⟨head, by simp, fun q found => ?_⟩
        rcases List.mem_cons.mp found with rfl | inTail
        · exact Int.le_refl _
        · have bound := maximal q inTail; omega

theorem finite_shift_same_y (cells : List Point) (nonempty : cells ≠ []) (a b : Point)
    (same : shift a (finitePattern cells) = shift b (finitePattern cells)) : a.2 = b.2 := by
  obtain ⟨p, member, maximal⟩ := bottommost cells nonempty
  have compare (first second : Point)
      (samePicture : shift first (finitePattern cells) = shift second (finitePattern cells)) :
      first.2 ≤ second.2 := by
    have coordinate : sub (add p first) first = p := by
      apply Prod.ext <;> simp [sub, add, Int.add_sub_cancel]
    have lit : shift first (finitePattern cells) (add p first) = true := by
      simp [shift, coordinate, finitePattern, List.contains_iff_mem, member]
    rw [samePicture] at lit
    have pulled := List.contains_iff_mem.mp (show cells.contains (sub (add p first) second) = true from lit)
    have limit := maximal _ pulled
    simp only [add, sub] at limit
    omega
  exact Int.le_antisymm (compare a b same) (compare b a same.symm)

theorem no_shorter_period_two {r : Rule} {cells : List Point} (nonempty : cells ≠ [])
    (two : returns r 2 (0, 0) (finitePattern cells))
    (oscillates : step r (finitePattern cells) ≠ finitePattern cells) :
    ¬ ∃ d, returns r 1 d (finitePattern cells) := by
  rintro ⟨d, one⟩
  have doubled := return_twice one
  change evolve r 2 (finitePattern cells) = shift (add d d) (finitePattern cells) at doubled
  change evolve r 2 (finitePattern cells) = shift (0, 0) (finitePattern cells) at two
  have hx := finite_shift_same_x cells nonempty _ _ (doubled.symm.trans two)
  have hy := finite_shift_same_y cells nonempty _ _ (doubled.symm.trans two)
  simp only [add] at hx hy
  have hd : d = (0, 0) := by apply Prod.ext <;> omega
  subst hd
  apply oscillates
  change evolve r 1 (finitePattern cells) = shift (0, 0) (finitePattern cells) at one
  have hsh : shift (0, 0) (finitePattern cells) = finitePattern cells := by
    funext p; simp [shift, sub]
  simpa [evolve, hsh] using one

end CVLab
