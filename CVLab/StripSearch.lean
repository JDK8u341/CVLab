import CVLab.FiniteBoard
import CVLab.Strip
import CVLab.WindowSearch

namespace CVLab

abbrev StripSymbol (height period : Nat) := Fin (2 ^ (period * height))

def blankSymbol (height period : Nat) : StripSymbol height period :=
  ⟨0, Nat.two_pow_pos _⟩

def readSymbol {h p : Nat} (column : StripSymbol h p) (time : Nat) (y : Int) : Bool :=
  if time < p ∧ 0 ≤ y ∧ y < h then column.val.testBit (time * h + y.toNat) else false

@[simp] theorem read_blank (h p t : Nat) (y : Int) : readSymbol (blankSymbol h p) t y = false := by
  simp [readSymbol, blankSymbol]

def encodeSymbol (h p : Nat) (value : Nat → Column) : StripSymbol h p :=
  ⟨packBits (fun i => value (i / h) (i % h : Nat)) 0 (p * h), packBits_bound _ _⟩

theorem read_encodeSymbol (value : Nat → Column) {h p t : Nat} {y : Int}
    (time : t < p) (low : 0 ≤ y) (high : y < h) :
    readSymbol (encodeSymbol h p value) t y = value t y := by
  have ybound : y.toNat < h := (Int.toNat_lt low).mpr high
  have hpos : 0 < h := by omega
  have bound : t * h + y.toNat < p * h := calc
    _ < t * h + h := Nat.add_lt_add_left ybound _
    _ = (t + 1) * h := (Nat.succ_mul ..).symm
    _ ≤ p * h := Nat.mul_le_mul_right _ time
  unfold readSymbol encodeSymbol
  rw [if_pos ⟨time, low, high⟩]
  simp only [testBit_packBits, Nat.zero_le, Nat.zero_add, true_and, if_pos bound]
  rw [Nat.add_comm (t * h) y.toNat, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt ybound, Nat.zero_add]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ybound, Int.toNat_of_nonneg low]

def symbolTarget {h p : Nat} (dy : Int) (middle : StripSymbol h p) (t : Nat) (y : Int) : Bool :=
  if t + 1 < p then readSymbol middle (t + 1) y else readSymbol middle 0 (y - dy)

def legalWindow {h p : Nat} (rule : Rule) (dy : Int) (left middle right : StripSymbol h p) : Prop :=
  ∀ t, t < p → ∀ y : Int,
    columnStep rule (readSymbol left t) (readSymbol middle t) (readSymbol right t) y =
      symbolTarget dy middle t y

theorem columnStep_quiescent (rule : Rule) (quiet : rule false 0 = false)
    {left middle right : Column} (y : Int)
    (empty : ∀ j : Int, y - 1 ≤ j → j ≤ y + 1 → left j = false ∧ middle j = false ∧ right j = false) :
    columnStep rule left middle right y = false := by
  have center := (empty y (by omega) (by omega)).2.1
  have noNeighbors : moore.filter (fun d => columnWindow left middle right (add (0, y) d)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro d hd
    have bounds := moore_bounds hd
    obtain ⟨deadLeft, deadMiddle, deadRight⟩ := empty (y + d.2) (by omega) (by omega)
    simp [columnWindow, add, deadLeft, deadMiddle, deadRight]
  have readCenter : columnWindow left middle right (0, y) = false := by simp [columnWindow, center]
  simp only [columnStep, step, neighborCount, readCenter, noNeighbors, List.length_nil, quiet]

theorem blank_window (rule : Rule) (quiet : rule false 0 = false) (dy : Int) (h p : Nat) :
    legalWindow rule dy (blankSymbol h p) (blankSymbol h p) (blankSymbol h p) := by
  intro t _ y
  have dead := columnStep_quiescent rule quiet y
    (left := readSymbol (blankSymbol h p) t) (middle := readSymbol (blankSymbol h p) t)
    (right := readSymbol (blankSymbol h p) t) (fun j _ _ => by simp)
  rw [dead]
  simp [symbolTarget]

private def rowMargin (dy : Int) : Nat := dy.natAbs + 1

def checkWindow {h p : Nat} (rule : Rule) (dy : Int) (left middle right : StripSymbol h p) : Bool :=
  (List.range p).all fun t => (List.range (h + 2 * rowMargin dy)).all fun row =>
    let y : Int := (row : Int) - rowMargin dy
    columnStep rule (readSymbol left t) (readSymbol middle t) (readSymbol right t) y ==
      symbolTarget dy middle t y

theorem checkWindow_iff {h p : Nat} (rule : Rule) (quiet : rule false 0 = false) (dy : Int)
    (left middle right : StripSymbol h p) :
    checkWindow rule dy left middle right = true ↔ legalWindow rule dy left middle right := by
  simp only [checkWindow, List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · intro check t time y
    by_cases inside : -(rowMargin dy : Int) ≤ y ∧ y < (h : Int) + rowMargin dy
    · let index := (y + rowMargin dy).toNat
      have bound : index < h + 2 * rowMargin dy := by dsimp [index]; omega
      have back : (index : Int) - rowMargin dy = y := by dsimp [index]; omega
      rw [← back]
      exact check t time index bound
    · have driftHigh : dy ≤ (dy.natAbs : Int) := Int.le_natAbs
      have driftLow : -dy ≤ (dy.natAbs : Int) := by simpa using (Int.le_natAbs (a := -dy))
      have deadRows (j : Int) (low : y - 1 ≤ j) (high : j ≤ y + 1) : ¬ (0 ≤ j ∧ j < h) := by
        unfold rowMargin at inside
        omega
      have zero := columnStep_quiescent rule quiet y (left := readSymbol left t)
        (middle := readSymbol middle t) (right := readSymbol right t) (fun j lo hi => by
          have outside : ¬ (t < p ∧ 0 ≤ j ∧ j < h) := fun valid => deadRows j lo hi valid.2
          exact ⟨if_neg outside, if_neg outside, if_neg outside⟩)
      rw [zero]
      have finalOutside : ¬ (0 < p ∧ 0 ≤ y - dy ∧ y - dy < h) := by
        unfold rowMargin at inside
        omega
      have middleOutside : ¬ (t + 1 < p ∧ 0 ≤ y ∧ y < h) := fun valid => deadRows y (by omega) (by omega) valid.2
      unfold symbolTarget readSymbol
      simp [middleOutside, finalOutside]
  · intro legal t time row _
    exact legal t time ((row : Int) - rowMargin dy)

def wordTrace {h p : Nat} (dy : Int) (word : List (StripSymbol h p)) : ColumnTrace := fun t x y =>
  let column := paddedSymbol (blankSymbol h p) word x
  if t = p then readSymbol column 0 (y - dy) else readSymbol column t y

theorem wordTrace_column {h p t : Nat} (dy : Int) (word : List (StripSymbol h p)) (time : t < p) (x : Int) :
    wordTrace dy word t x = readSymbol (paddedSymbol (blankSymbol h p) word x) t := by
  funext y
  simp [wordTrace, Nat.ne_of_lt time]

theorem wordTrace_step {h p : Nat} (dy : Int) (word : List (StripSymbol h p)) {t : Nat}
    (time : t < p) (x y : Int) :
    wordTrace dy word (t + 1) x y = symbolTarget dy (paddedSymbol (blankSymbol h p) word x) t y := by
  by_cases later : t + 1 < p
  · simp [wordTrace, symbolTarget, later, Nat.ne_of_lt later]
  · have last : t + 1 = p := by omega
    simp [wordTrace, symbolTarget, later, last]

theorem wordTrace_legal {h p : Nat} (rule : Rule) (quiet : rule false 0 = false) (dy : Int)
    (word : List (StripSymbol h p)) (period : 0 < p) :
    sweep (legalWindow rule dy) (blankSymbol h p) (blankSymbol h p) (blankSymbol h p) word ↔
      legalTrace rule p dy (wordTrace dy word) := by
  rw [sweep_iff_padded _ _ (blank_window rule quiet dy h p)]
  constructor
  · intro windows
    refine ⟨?_, ?_⟩
    · intro t time x y
      rw [wordTrace_step dy word time x y]
      simpa only [wordTrace_column dy word time] using windows x t time y
    · intro x y
      simp [wordTrace, Nat.ne_of_lt period]
  · intro legal x t time y
    have next := legal.1 t time x y
    rw [wordTrace_step dy word time x y] at next
    simpa only [wordTrace_column dy word time] using next

def stripWords (rule : Rule) (width height period : Nat) (dy : Int) : List (List (StripSymbol height period)) :=
  let blank := blankSymbol height period
  windowWords (List.finRange _) (checkWindow rule dy) blank width blank blank

def stripPrefixes {h p : Nat} (rule : Rule) (remaining : Nat) (dy : Int)
    (first : StripSymbol h p) : List (List (StripSymbol h p)) :=
  let blank := blankSymbol h p
  if checkWindow rule dy blank blank first then
    (windowWords (List.finRange _) (checkWindow rule dy) blank remaining blank first).map (first :: ·)
  else []

theorem stripWords_succ (rule : Rule) (width h p : Nat) (dy : Int) :
    stripWords rule (width + 1) h p dy = (List.finRange _).flatMap (stripPrefixes rule width dy) := rfl

theorem stripWords_eq_of_step_eq {r s : Rule} (sameStep : ∀ x, step r x = step s x)
    (w h p : Nat) (dy : Int) : stripWords r w h p dy = stripWords s w h p dy := by
  have windows : @checkWindow h p r dy = @checkWindow h p s dy := by
    funext left middle right
    simp only [checkWindow, columnStep, sameStep]
  simp only [stripWords, windows]

theorem stripWords_life_algebraic (w h p : Nat) (dy : Int) :
    stripWords life w h p dy = stripWords lifeANF w h p dy ∧
      stripWords life w h p dy = stripWords lifeNewton w h p dy :=
  ⟨stripWords_eq_of_step_eq step_eq_anf w h p dy, stripWords_eq_of_step_eq step_eq_newton w h p dy⟩

theorem stripWords_highLife_algebraic (w h p : Nat) (dy : Int) :
    stripWords highLife w h p dy = stripWords highLifeANF w h p dy :=
  stripWords_eq_of_step_eq step_eq_highLife_anf w h p dy

def initialMask {h p : Nat} (w : Nat) (dy : Int) (word : List (StripSymbol h p)) : Nat :=
  packBits (fun i => wordTrace dy word 0 (i % w : Nat) (i / w : Nat)) 0 (w * h)

theorem initialMask_at {w h p : Nat} (dy : Int) (word : List (StripSymbol h p)) (x : Fin w) (y : Fin h) :
    (initialMask w dy word).testBit (x.val + y.val * w) = wordTrace dy word 0 x.val y.val := by
  have positive : 0 < w := Nat.zero_lt_of_lt x.isLt
  have indexBound : x.val + y.val * w < w * h := calc
    _ < w + y.val * w := Nat.add_lt_add_right x.isLt _
    _ = (y.val + 1) * w := by rw [Nat.succ_mul, Nat.add_comm]
    _ ≤ h * w := Nat.mul_le_mul_right _ y.isLt
    _ = w * h := Nat.mul_comm _ _
  simp only [initialMask, testBit_packBits, Nat.zero_le, Nat.zero_add, true_and, if_pos indexBound]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.isLt, Nat.add_mul_div_right _ _ positive,
    Nat.div_eq_of_lt x.isLt, Nat.zero_add]

theorem mem_stripWords (rule : Rule) (quiet : rule false 0 = false)
    {w h p : Nat} {dy : Int} (period : 0 < p) (word : List (StripSymbol h p)) :
    word ∈ stripWords rule w h p dy ↔ word.length = w ∧ legalTrace rule p dy (wordTrace dy word) := by
  unfold stripWords
  rw [mem_windowWords _ mem_finRange, ← wordTrace_legal rule quiet dy word period]
  have agreement : (fun l m r : StripSymbol h p => checkWindow rule dy l m r = true) = legalWindow rule dy := by
    funext l m r
    exact propext (checkWindow_iff rule quiet dy l m r)
  rw [agreement]

theorem wordTrace_fits {h p : Nat} (dy : Int) (word : List (StripSymbol h p)) {t : Nat}
    (time : t < p) : deadOutside (fromColumns (wordTrace dy word t)) (0, 0) word.length h := by
  intro point outside
  rcases point with ⟨x, y⟩
  simp only [fromColumns, wordTrace, if_neg (Nat.ne_of_lt time)]
  by_cases insideColumn : 0 ≤ x ∧ x < word.length
  · have badRow : ¬ (t < p ∧ 0 ≤ y ∧ y < h) := by
      change ¬ (0 ≤ x ∧ x < 0 + (word.length : Int) ∧ 0 ≤ y ∧ y < 0 + (h : Int)) at outside
      omega
    exact if_neg badRow
  · rw [paddedSymbol_outside _ _ _ (by omega), read_blank]

def encodeWord (w h p : Nat) (trace : ColumnTrace) : List (StripSymbol h p) :=
  (List.range w).map fun (x : Nat) => encodeSymbol h p (fun t y => trace t (x : Int) y)

theorem encodeWord_trace {w h p : Nat} (dy : Int) (trace : ColumnTrace)
    (fits : ∀ t, t < p → deadOutside (fromColumns (trace t)) (0, 0) w h)
    {t : Nat} (time : t < p) (x y : Int) : wordTrace dy (encodeWord w h p trace) t x y = trace t x y := by
  have fit := fits t time
  simp only [wordTrace, if_neg (Nat.ne_of_lt time)]
  by_cases insideColumn : 0 ≤ x ∧ x < w
  · have col : paddedSymbol (blankSymbol h p) (encodeWord w h p trace) x =
        encodeSymbol h p (fun t y => trace t x y) := by
      have cast : (x.toNat : Int) = x := Int.toNat_of_nonneg insideColumn.1
      have valid : x.toNat < w := (Int.toNat_lt insideColumn.1).mpr insideColumn.2
      simp [paddedSymbol, insideColumn.1, symbolAt, encodeWord, List.getElem?_range valid, cast]
    rw [col]
    by_cases insideRow : 0 ≤ y ∧ y < h
    · exact read_encodeSymbol _ time insideRow.1 insideRow.2
    · have badRow : ¬ (t < p ∧ 0 ≤ y ∧ y < h) := fun ok => insideRow ok.2
      rw [readSymbol, if_neg badRow]
      exact (fit (x, y) (by change ¬ (0 ≤ x ∧ x < 0 + (w : Int) ∧ 0 ≤ y ∧ y < 0 + (h : Int)); omega)).symm
  · have out : x < 0 ∨ ((encodeWord w h p trace).length : Int) ≤ x := by
      simp [encodeWord]
      omega
    rw [paddedSymbol_outside _ _ _ out, read_blank]
    exact (fit (x, y) (by change ¬ (0 ≤ x ∧ x < 0 + (w : Int) ∧ 0 ≤ y ∧ y < 0 + (h : Int)); omega)).symm

theorem stripWords_iff_returns (rule : Rule) (quiet : rule false 0 = false)
    (w h p : Nat) (period : 0 < p) (dy : Int) (initial : Config) :
    (∃ word ∈ stripWords rule w h p dy, fromColumns (wordTrace dy word 0) = initial) ↔
      returns rule p (0, dy) initial ∧
        ∀ t, t < p → deadOutside (evolve rule t initial) (0, 0) w h := by
  constructor
  · rintro ⟨word, found, init⟩
    have ⟨width, legal⟩ := (mem_stripWords rule quiet period word).mp found
    refine ⟨(legalTrace_iff_returns rule p dy initial).mp ⟨wordTrace dy word, init, legal⟩, ?_⟩
    intro t time
    rw [← init, ← trace_evolves rule legal t (Nat.le_of_lt time), ← width]
    exact wordTrace_fits dy word time
  · rintro ⟨returnsToStart, fits⟩
    let trace : ColumnTrace := fun t x y => evolve rule t initial (x, y)
    let word := encodeWord w h p trace
    have copied (t : Nat) (small : t < p) (x y : Int) : wordTrace dy word t x y = trace t x y :=
      encodeWord_trace dy trace fits small x y
    have initialCopied : fromColumns (wordTrace dy word 0) = initial := by
      funext point
      exact copied 0 period point.1 point.2
    have translation (x y : Int) : trace p x y = trace 0 x (y - dy) := by
      have pointEq := congrFun returnsToStart (x, y)
      simpa [trace, evolve, shift, sub] using pointEq
    have last (t : Nat) (bound : t ≤ p) (x y : Int) : wordTrace dy word t x y = trace t x y := by
      by_cases earlier : t < p
      · exact copied t earlier x y
      · have eq : t = p := by omega
        rw [eq, translation, ← copied 0 period x (y - dy)]
        simp [wordTrace, Nat.ne_of_lt period]
    have legal : legalTrace rule p dy (wordTrace dy word) := by
      refine ⟨?_, ?_⟩
      · intro t time x y
        have input (j : Int) : wordTrace dy word t j = trace t j := by
          funext row
          exact copied t time j row
        rw [input, input, input, last _ time]
        exact (step_columns rule (trace t) x y).symm
      · intro x y
        simp [wordTrace, Nat.ne_of_lt period]
    exact ⟨word, (mem_stripWords rule quiet period word).mpr ⟨by simp [word, encodeWord], legal⟩, initialCopied⟩

end CVLab
