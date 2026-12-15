import CVLab.OpenSlabGrammar

namespace CVLab.SynthRuleSepP2

/-! # L4: Cross-Rule Generalization, Bidirectional Rule Separation & Formal Width-3 Obstruction

Applies the EXACT same `OpenSlabGrammar` & local-to-global collar indivisibility framework across
two CA rules (`life` B3/S23 and `highLife` B36/S23) on period-2 oscillators (`P = 2, dx = 0`):

  1. **HighLife `W = 3, P = 2` (`HighLifeW3`)**: Zero-prior synthesized infinite, minimal-period-2,
     100% ALL-ROWS vertically-indivisible oscillator family (`Pre · Loop^n · Suf`, height `6 + 5n`,
     strictly supported in columns `0 ≤ x < 3`).
  2. **Conway's Life `W = 4, P = 2` (`LifeW4`)**: Zero-prior synthesized exponentially-branching
     (`{A, B}^*`), minimal-period-2, translation-invariant injective, 100% ALL-ROWS
     vertically-indivisible oscillator family strictly supported in columns `0 ≤ x < 4`.
  3. **Conway's Life `W = 3, P = 2` Formal Obstruction (`LifeW3Obstruction`)**:
     Kernel-verified impossibility theorem (`life_width3_oscillator_height_bound`):
     EVERY finite, vertically-indivisible, genuinely period-2 (`T²(X) = X ∧ T(X) ≠ X`)
     oscillator supported in a width-3 strip (`0 ≤ x < 3`) of Conway's Life has height `H ≤ 3`
     (in fact, `H = 3`, uniquely the two phases of the Blinker)!
     Combined with `HighLifeW3` and `SynthLifeC3`, this establishes a sharp **two-way rule separation**
     between Conway's Life and HighLife under the same open-slab framework.
-/

/-! ## Part 1: HighLife `W = 3, P = 2` Infinite Indivisible Oscillator Family -/

namespace HighLifeW3

abbrev Label := Fin 6

def pad : Nat := 4

def panel : Label → OpenPanel
  | ⟨0, _⟩ => ⟨0, 0, [7, 0, 7]⟩       -- Pre  phase 0 (h=4; row 0 dead at t=0, live at t=1)
  | ⟨1, _⟩ => ⟨0, 2, [2, 2, 7]⟩       -- Pre  phase 1
  | ⟨2, _⟩ => ⟨0, 2, [7, 0, 0, 7]⟩    -- Loop phase 0 (h=5)
  | ⟨3, _⟩ => ⟨0, 0, [7, 2, 2, 7]⟩    -- Loop phase 1
  | ⟨4, _⟩ => ⟨0, 2, [2, 2]⟩          -- Suf  phase 0 (h=3)
  | ⟨5, _⟩ => ⟨0, 0, [7, 0]⟩          -- Suf  phase 1

def advance (s : Label) : Label := ⟨(s.val / 2) * 2 + (s.val + 1) % 2, by omega⟩
def stepDx (_ : Label) : Int := 0
def starts (s : Label) : Bool := s.val < 2
def finishes (s : Label) : Bool := 4 ≤ s.val
def edgeBool (a b : Label) : Bool := (a.val < 4) && (2 ≤ b.val) && (a.val % 2 == b.val % 2)
def edge (a b : Label) : Prop := edgeBool a b = true
instance (a b : Label) : Decidable (edge a b) := inferInstanceAs (Decidable (edgeBool a b = true))

private def beforeOpts (s : Label) : List (Option Label) :=
  (if starts s then [none] else []) ++ ((List.finRange 6).filter fun a => edgeBool a s).map some

private def afterOpts (s : Label) : List (Option Label) :=
  (if finishes s then [none] else []) ++ ((List.finRange 6).filter fun b => edgeBool s b).map some

private def allWindows : List (Label × Option Label × Option Label) :=
  (List.finRange 6).flatMap fun s =>
    (beforeOpts s).flatMap fun a => (afterOpts s).map fun b => (s, a, b)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 4000000 in
private theorem check_all_windows :
    allWindows.all (fun (s, a, b) => OpenPanel.checkBand .highLife pad panel advance stepDx a s b) = true := by
  decide +kernel

def grammar : OpenGrammar Label where
  br := .highLife
  pad := pad
  padPos := by decide
  period := 2
  totalDx := 0
  panel := panel
  exitRange := by decide +kernel
  advance := advance
  stepDx := stepDx
  dxRange := by decide +kernel
  starts := starts
  finishes := finishes
  edge := edge
  sameHeight := by decide +kernel
  advance_edge := by decide +kernel
  seam_shift := by decide +kernel
  caps_advance := by decide +kernel
  phase_cycle := by decide +kernel
  start_totalDx := by decide +kernel
  window_sound := by
    intro head before after hBefore hAfter
    apply OpenPanel.checkBand_sound .highLife pad (by decide) panel (by decide +kernel) advance stepDx (by decide +kernel)
    apply List.all_eq_true.mp check_all_windows (head, before, after)
    apply List.mem_flatMap.mpr
    refine ⟨head, mem_finRange head, ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨before, ?_, List.mem_map.mpr ⟨after, ?_, rfl⟩⟩
    · cases before with
      | none => simp [beforeOpts, hBefore]
      | some prev => simp [beforeOpts, mem_finRange prev, show edgeBool prev head = true from hBefore]
    · cases after with
      | none => simp [afterOpts, hAfter]
      | some next => simp [afterOpts, mem_finRange next, show edgeBool head next = true from hAfter]

@[simp] theorem grammar_stride (s : Label) : grammar.alphabet.stride s = (panel s).stride := rfl
@[simp] theorem grammar_draw (s : Label) : grammar.alphabet.draw s = (panel s).draw pad := rfl

abbrev preL  : Label := ⟨0, by decide⟩
abbrev loopL : Label := ⟨2, by decide⟩
abbrev sufL  : Label := ⟨4, by decide⟩

def loopTail : Nat → List Label
  | 0 => [sufL]
  | n + 1 => loopL :: loopTail n

def familyWord (n : Nat) : List Label := preL :: loopTail n

def familyConfig (n : Nat) (origin : Point) : Config :=
  grammar.alphabet.render origin (familyWord n)

theorem loopTail_legal (prev : Label) (hp : prev = preL ∨ prev = loopL) (n : Nat) :
    grammar.TailLegal prev (loopTail n) := by
  induction n generalizing prev with
  | zero =>
    change edge prev sufL ∧ finishes sufL = true
    rcases hp with rfl | rfl <;> decide
  | succ n ih =>
    have he : edge prev loopL := by rcases hp with rfl | rfl <;> decide
    exact ⟨he, ih loopL (Or.inr rfl)⟩

theorem familyWord_legal (n : Nat) : grammar.Legal preL (loopTail n) :=
  ⟨by decide, loopTail_legal preL (Or.inl rfl) n⟩

theorem highLifeW3_returns (n : Nat) (origin : Point) :
    returns highLife 2 (0, 0) (familyConfig n origin) :=
  grammar.word_returns preL (loopTail n) (familyWord_legal n) origin

private theorem panel_living_inside (s : Label) (p : Point) (lit : (panel s).draw pad p = true) :
    inRect (0, 0) 3 (panel s).height p := by
  have hrb : ∀ s : Label, ((panel s).rows.all fun n => decide (n < 8)) = true := by decide +kernel
  have hbits : (panel s).bits pad p.2 < 2 ^ 7 := by
    unfold OpenPanel.bits
    split
    · cases h : (panel s).rows[p.2.toNat]? with
      | none => simp
      | some raw =>
        have hb : raw < 8 := of_decide_eq_true (List.all_eq_true.mp (hrb s) raw (List.mem_of_getElem? h))
        simp only [Option.getD_some, Nat.shiftLeft_eq, pad]
        change raw * 16 < 128; omega
    · decide
  change (0 : Int) ≤ p.1 ∧ p.1 < 0 + 3 ∧ 0 ≤ p.2 ∧ p.2 < 0 + ((panel s).height : Int)
  by_cases lower : 0 ≤ p.1 + pad
  · have actual : ((panel s).bits pad p.2).testBit (p.1 + pad).toNat = true := by
      simpa only [OpenPanel.draw, readBits, if_pos lower] using lit
    have left : 0 ≤ p.1 := by
      apply Classical.byContradiction; intro bad
      rw [(panel s).bits_padding pad p.2 (p.1 + pad).toNat (by unfold pad; omega)] at actual; contradiction
    have right : p.1 < 3 := by
      apply Classical.byContradiction; intro bad
      have hpow : 2 ^ 7 ≤ 2 ^ (p.1 + pad).toNat := Nat.pow_le_pow_right (by decide) (by unfold pad; omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hbits hpow)] at actual; contradiction
    have vert : 0 ≤ p.2 ∧ p.2 < (panel s).height := by
      apply Classical.byContradiction; intro bad
      rw [(panel s).bits_outside pad p.2 (by omega), Nat.zero_testBit] at actual; contradiction
    exact ⟨left, right, vert.1, by simpa only [Int.zero_add] using vert.2⟩
  · simp [OpenPanel.draw, readBits, lower] at lit

private theorem render_in_width3 (w : List Label) (y0 : Int) (p : Point)
    (lit : grammar.alphabet.render (0, y0) w p = true) : 0 ≤ p.1 ∧ p.1 < 3 := by
  induction w generalizing y0 with
  | nil => simp [StackAlphabet.render, emptyConfig] at lit
  | cons s rest ih =>
    simp only [StackAlphabet.render, joinRows] at lit
    split at lit
    · have hin := panel_living_inside s (sub p (0, y0)) lit
      change (0 : Int) ≤ (sub p (0, y0)).1 ∧ (sub p (0, y0)).1 < 0 + 3 ∧ _ at hin
      simp only [sub] at hin; omega
    · have hex0 : (panel s).exit = 0 := (by decide +kernel : ∀ t : Label, (panel t).exit = 0) s
      have hadd : add (0, y0) (grammar.alphabet.stride s) = (0, y0 + (panel s).height) := by
        apply Prod.ext <;> simp [add, grammar_stride, OpenPanel.stride, hex0]
      rw [hadd] at lit
      exact ih (y0 + (panel s).height) lit

/-- Every member of the HighLife `W = 3` family stays strictly inside columns `0 ≤ x < 3` at both phases! -/
theorem highLifeW3_inWidth3 (n : Nat) (p : Point) :
    (familyConfig n (0, 0) p = true → 0 ≤ p.1 ∧ p.1 < 3) ∧
    (step highLife (familyConfig n (0, 0)) p = true → 0 ≤ p.1 ∧ p.1 < 3) := by
  refine ⟨fun h => render_in_width3 (familyWord n) 0 p h, fun h => ?_⟩
  have hstep : step highLife (grammar.alphabet.render (0, 0) (preL :: loopTail n)) =
      grammar.alphabet.render (add (0, 0) (grammar.delta preL))
        (grammar.advance preL :: (loopTail n).map grammar.advance) :=
    grammar.word_step preL (loopTail n) (familyWord_legal n) (0, 0)
  have h0 : add (0, 0) (grammar.delta preL) = (0, 0) := by apply Prod.ext <;> decide
  rw [familyConfig, familyWord, hstep, h0] at h
  exact render_in_width3 _ 0 p h

private def panelSites (s : Label) : List Point :=
  (List.finRange (panel s).height).flatMap fun y => (List.finRange 3).map fun x => rectPoint (0, 0) x y

private def wordCells (origin : Point) : List Label → List Point
  | [] => []
  | a :: xs => ((panelSites a).filter (grammar.alphabet.draw a)).map (add origin) ++
      wordCells (add origin (grammar.alphabet.stride a)) xs

private theorem finite_wordCells (word : List Label) (origin : Point) :
    finitePattern (wordCells origin word) = grammar.alphabet.render origin word := by
  funext p
  apply Bool.eq_iff_iff.mpr
  rw [finitePattern, List.contains_iff_mem]
  induction word generalizing origin with
  | nil => simp [wordCells, StackAlphabet.render, emptyConfig]
  | cons a xs ih =>
    have pull (q : Point) (h : add origin q = p) : q = sub p origin := by
      subst p; apply Prod.ext <;> simp [add, sub] <;> omega
    have push : add origin (sub p origin) = p := by apply Prod.ext <;> simp [add, sub] <;> omega
    have hcov : ∀ q, grammar.alphabet.draw a q = true → q ∈ panelSites a := by
      intro q hq
      obtain ⟨x, y, rfl⟩ := represented_in_rect (panel_living_inside a q hq)
      exact List.mem_flatMap.mpr ⟨y, mem_finRange y, List.mem_map.mpr ⟨x, mem_finRange x, rfl⟩⟩
    have here : p ∈ ((panelSites a).filter (grammar.alphabet.draw a)).map (add origin) ↔
        grammar.alphabet.draw a (sub p origin) = true := by
      rw [List.mem_map]
      constructor
      · rintro ⟨q, mem, h⟩; simpa [pull q h] using (List.mem_filter.mp mem).2
      · intro lit; exact ⟨_, List.mem_filter.mpr ⟨hcov _ lit, lit⟩, push⟩
    simp only [wordCells, StackAlphabet.render, joinRows, List.mem_append, here, ih, shift]
    split
    next row =>
      have dark : ∀ (ys : List Label) (o : Point), p.2 < o.2 → grammar.alphabet.render o ys p = false := by
        intro ys o above
        cases ys with
        | nil => rfl
        | cons y ys =>
          have pos := grammar.alphabet.positive y
          simp only [StackAlphabet.render, joinRows,
            if_pos (show p.2 < o.2 + (grammar.alphabet.stride y).2 by omega), shift]
          exact grammar.alphabet.supported y _ (Or.inl (by dsimp [sub]; omega))
      rw [dark xs _ (by simp only [add, grammar_stride] at row ⊢; omega)]; simp
    next row =>
      have dark := grammar.alphabet.supported a (sub p origin) (Or.inr (by simp only [sub, grammar_stride] at row ⊢; omega))
      simp [dark]

/-- Every member of `HighLifeW3` is genuinely period 2 (NOT a still life or period-1 ship!). -/
theorem highLifeW3_least_period (n : Nat) (origin : Point) :
    ¬ ∃ d, returns highLife 1 d (familyConfig n origin) := by
  have hfin := finite_wordCells (familyWord n) origin
  have hne : wordCells origin (familyWord n) ≠ [] := by
    intro he
    have hlit : familyConfig n origin (add origin (0, 1)) = true := by
      have h := grammar.alphabet.render_inside_head origin preL (loopTail n) (0, 1) (by decide)
      rw [familyConfig, familyWord, h]; decide
    unfold familyConfig at hlit
    rw [← hfin, he] at hlit; contradiction
  have hosc : step highLife (familyConfig n origin) ≠ familyConfig n origin := by
    intro hsame
    have h0 : familyConfig n origin (add origin (1, 0)) = false := by
      have h := grammar.alphabet.render_inside_head origin preL (loopTail n) (1, 0) (by decide)
      rw [familyConfig, familyWord, h]; decide
    have h1 : step highLife (familyConfig n origin) (add origin (1, 0)) = true := by
      have hstep : step highLife (grammar.alphabet.render origin (preL :: loopTail n)) =
          grammar.alphabet.render (add origin (grammar.delta preL))
            (grammar.advance preL :: (loopTail n).map grammar.advance) :=
        grammar.word_step preL (loopTail n) (familyWord_legal n) origin
      have hdx0 : add origin (grammar.delta preL) = origin := by
        apply Prod.ext <;> simp [add, OpenGrammar.delta, grammar, stepDx]
      rw [familyConfig, familyWord, hstep, hdx0]
      have h := grammar.alphabet.render_inside_head origin (grammar.advance preL)
        ((loopTail n).map grammar.advance) (1, 0) (by decide)
      rw [h]; decide
    rw [hsame, h0] at h1; contradiction
  have hret := highLifeW3_returns n origin
  unfold familyConfig at hret hosc ⊢
  rw [← hfin] at hret hosc ⊢
  exact no_shorter_period_two hne hret hosc

theorem highLifeW3_height (n : Nat) :
    stackHeight grammar.alphabet.stride (familyWord n) = 7 + 5 * (n : Int) := by
  have htail : stackHeight grammar.alphabet.stride (loopTail n) = 3 + 5 * (n : Int) := by
    induction n with
    | zero => decide
    | succ k ih =>
      simp only [loopTail, stackHeight, List.map_cons, List.sum_cons, grammar_stride, OpenPanel.stride] at ih ⊢
      have h5 : (panel loopL).height = 5 := rfl
      omega
  simp only [familyWord, stackHeight, List.map_cons, List.sum_cons, grammar_stride, OpenPanel.stride]
  change ((panel preL).height : Int) + stackHeight grammar.alphabet.stride (loopTail n) = _
  rw [htail]
  have h4 : (panel preL).height = 4 := rfl
  omega

/-- Upper 4-row collar inside `[p, c]` at local cut `r ∈ [1, h(c)]` (note `exit = 0` for all panels!). -/
def pairUpperCollar (p c : Label) (r : Nat) : List Nat :=
  let hp : Int := (panel p).height
  (List.range 4).map fun (k : Nat) =>
    let y : Int := (r : Int) - 4 + (k : Int)
    if y < 0 then (panel p).bits pad (y + hp) else (panel c).bits pad y

/-- Lower 4-row collar inside `[preL, nxt]` at local cut `r ∈ [2, 3]`. -/
def preLowerCollar (nxt : Label) (r : Nat) : List Nat :=
  (List.range 4).map fun (k : Nat) =>
    let y : Int := (r : Int) + (k : Int)
    if y < 4 then (panel preL).bits pad y else (panel nxt).bits pad (y - 4)

private theorem hl_pre4_upper_ok : checkUpperCollar .highLife 2 0 (pairUpperCollar preL preL 4) = true := by
  decide +kernel

private theorem hl_pre_lower_ok :
    ([loopL, sufL].all fun nxt =>
      ([2, 3].all fun r => checkLowerCollar .highLife 2 0 (preLowerCollar nxt r))) = true := by
  decide +kernel

def maxCutIn (c : Label) : Nat := if c == sufL then 2 else (panel c).height

private theorem hl_pair_upper_ok :
    ([preL, loopL].all fun p =>
      ([loopL, sufL].all fun c =>
        ((List.range (maxCutIn c)).map (· + 1)).all fun r =>
          checkUpperCollar .highLife 2 0 (pairUpperCollar p c r))) = true := by
  decide +kernel

private theorem render_above_dead (o : Point) (ws : List Label) (p : Point) (above : p.2 < o.2) :
    grammar.alphabet.render o ws p = false := by
  cases ws with
  | nil => rfl
  | cons s rest =>
    have pos := grammar.alphabet.positive s
    simp only [StackAlphabet.render, joinRows,
      if_pos (show p.2 < o.2 + (grammar.alphabet.stride s).2 by omega), shift]
    exact grammar.alphabet.supported s _ (Or.inl (by simp [sub]; omega))

private theorem afterWord_snoc (o : Point) (xs : List Label) (p : Label) :
    add (grammar.alphabet.afterWord o xs) (grammar.alphabet.stride p) =
      grammar.alphabet.afterWord o (xs ++ [p]) := by
  induction xs generalizing o with
  | nil => rfl
  | cons x rest ih => exact ih (add o (grammar.alphabet.stride x))

private theorem afterWord_fst_zero (xs : List Label) :
    (grammar.alphabet.afterWord (0, 0) xs).1 = 0 := by
  have h : ∀ (o : Point), o.1 = 0 → (grammar.alphabet.afterWord o xs).1 = 0 := by
    induction xs with
    | nil => intro o ho; exact ho
    | cons x rest ih =>
      intro o ho
      apply ih
      have hex0 : (panel x).exit = 0 := (by decide +kernel : ∀ t : Label, (panel t).exit = 0) x
      simp [add, grammar_stride, OpenPanel.stride, hex0, ho]
  exact h (0, 0) rfl

private theorem locate_cut_hl (prev : Label) (hp : prev = preL ∨ prev = loopL)
    (n : Nat) (off cut : Int) (hlow : off < cut)
    (hhigh : cut < off + stackHeight grammar.alphabet.stride (loopTail n)) :
    ∃ (init : List Label) (p c : Label) (suf : List Label) (r : Nat),
      prev :: loopTail n = (init ++ [p, c]) ++ suf ∧
      (p = preL ∨ p = loopL) ∧ (c = loopL ∨ c = sufL) ∧
      1 ≤ r ∧ r ≤ maxCutIn c ∧ r ≤ (panel c).height ∧
      cut = off + stackHeight grammar.alphabet.stride (init ++ [p]) - (panel prev).height + (r : Int) := by
  induction n generalizing prev off with
  | zero =>
    have hc : cut < off + 3 := by simpa [loopTail, stackHeight, grammar_stride, OpenPanel.stride] using hhigh
    refine ⟨[], prev, sufL, [], (cut - off).toNat, by simp [loopTail], hp, Or.inr rfl, by omega, by change _ ≤ 2; omega, by change _ ≤ 3; omega, ?_⟩
    simp only [List.nil_append, stackHeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.add_zero, grammar_stride, OpenPanel.stride]
    omega
  | succ k ih =>
    by_cases hhere : cut ≤ off + 5
    · refine ⟨[], prev, loopL, loopTail k, (cut - off).toNat, by simp [loopTail], hp, Or.inl rfl,
        by omega, by change _ ≤ 5; omega, by change _ ≤ 5; omega, ?_⟩
      simp only [List.nil_append, stackHeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Int.add_zero, grammar_stride, OpenPanel.stride]
      omega
    · have hhigh' : cut < (off + 5) + stackHeight grammar.alphabet.stride (loopTail k) := by
        simp only [loopTail, stackHeight, List.map_cons, List.sum_cons, grammar_stride, OpenPanel.stride] at hhigh ⊢
        have h5 : (panel loopL).height = 5 := rfl; omega
      obtain ⟨init, p, c, suf, r, hsp, hpp, hcc, hr1, hrM, hr2, hcut⟩ := ih loopL (Or.inr rfl) (off + 5) (by omega) hhigh'
      refine ⟨prev :: init, p, c, suf, r, ?_, hpp, hcc, hr1, hrM, hr2, ?_⟩
      · simpa [List.cons_append, loopTail] using congrArg (prev :: ·) hsp
      · simp only [List.cons_append, stackHeight, List.map_cons, List.sum_cons, grammar_stride, OpenPanel.stride] at hcut ⊢
        have h5 : (panel loopL).height = 5 := rfl; omega

/-- **Global ALL-ROWS Vertical Indivisibility for `HighLifeW3`**:
    For EVERY `n : Nat` and EVERY integer horizontal cut `cut` strictly between the first live
    phase-0 row (`y = 1`) and the last row (`y = 7 + 5n`), splitting at `cut` breaks `T² = id`! -/
theorem highLifeW3_all_rows_indivisible (n : Nat) (cut : Int)
    (hlow : 1 < cut) (hhigh : cut < 7 + 5 * (n : Int)) :
    VerticallyIndivisibleAt highLife 2 0 (familyConfig n (0, 0)) cut := by
  intro ⟨hUpper, hLower⟩
  by_cases hpre : cut ≤ 4
  · by_cases h4 : cut = 4
    · subst h4
      have hcol : upperCollar 2 4 (familyConfig n (0, 0)) = bandConfig pad 0 (pairUpperCollar preL preL 4) := by
        funext q
        unfold upperCollar bandConfig
        by_cases hb : 0 ≤ q.2 ∧ q.2 < 4
        · have hlt : (q.2 - 0).toNat < 4 := by omega
          unfold bandRow
          rw [if_pos (by omega), if_pos (by omega)]
          simp only [pairUpperCollar, List.getElem?_map, List.getElem?_range hlt]
          dsimp only [Option.map]; rw [Option.getD_some]
          have hy : ((4 : Nat) : Int) - 4 + ((q.2 - 0).toNat : Int) = q.2 := by omega
          rw [hy, if_neg (by omega)]
          have hrend := grammar.alphabet.render_inside_head (0, 0) preL (loopTail n) q (by change q.2 < 4; omega)
          have hadd : add (0, 0) q = q := by apply Prod.ext <;> simp [add]
          rw [hadd] at hrend; rw [familyConfig, familyWord, hrend]; rfl
        · rw [if_neg (by omega),
            bandRow_outside (pairUpperCollar preL preL 4) 0 q.2 (by simp [pairUpperCollar]; omega)]
          simp [readBits]
      have hmar : ∀ r ∈ pairUpperCollar preL preL 4, ∀ j ≤ 2, r.testBit j = false := by
        intro r hr j hj
        simp only [pairUpperCollar, List.mem_map, List.mem_range] at hr
        rcases hr with ⟨k, _, rfl⟩; split <;> exact (panel preL).bits_padding pad _ j (by unfold pad; omega)
      exact checkUpperCollar_sound .highLife pad 2 0 (familyConfig n (0, 0)) 4 (pairUpperCollar preL preL 4)
        hcol hmar (fun _ _ _ h => by omega) hl_pre4_upper_ok hUpper
    · -- `cut ∈ {2, 3}`: use lower 4-row collar `[cut, cut + 4)` inside `[preL, nxt]`!
      let r : Nat := cut.toNat
      have hr : r = 2 ∨ r = 3 := by omega
      let nxt : Label := match n with | 0 => sufL | _ + 1 => loopL
      let restTail : List Label := match n with | 0 => [] | k + 1 => loopTail k
      have hword : familyWord n = preL :: nxt :: restTail := by cases n <;> rfl
      have hnxt_mem : nxt ∈ [loopL, sufL] := by cases n <;> simp [nxt]
      have hr_mem : r ∈ [2, 3] := by rcases hr with h | h <;> simp [h]
      have hchk : checkLowerCollar .highLife 2 0 (preLowerCollar nxt r) = true :=
        List.all_eq_true.mp (List.all_eq_true.mp hl_pre_lower_ok nxt hnxt_mem) r hr_mem
      have hcol : lowerCollar 2 cut (familyConfig n (0, 0)) = bandConfig pad cut (preLowerCollar nxt r) := by
        funext q
        unfold lowerCollar bandConfig
        by_cases hb : cut ≤ q.2 ∧ q.2 < cut + 4
        · have hlt : (q.2 - cut).toNat < 4 := by omega
          unfold bandRow
          rw [if_pos (by omega), if_pos (by omega)]
          simp only [preLowerCollar, List.getElem?_map, List.getElem?_range hlt]
          dsimp only [Option.map]; rw [Option.getD_some]
          have hy : (r : Int) + ((q.2 - cut).toNat : Int) = q.2 := by omega
          rw [hy]
          rw [familyConfig, hword]
          by_cases hlt4 : q.2 < 4
          · rw [if_pos hlt4]
            have hrend := grammar.alphabet.render_inside_head (0, 0) preL (nxt :: restTail) q (by change q.2 < 4; omega)
            have hadd : add (0, 0) q = q := by apply Prod.ext <;> simp [add]
            rw [hadd] at hrend; rw [hrend]; rfl
          · rw [if_neg hlt4]
            have hstep := grammar.alphabet.render_after_prefix (0, 0) [preL] (nxt :: restTail) q
              (by simp [StackAlphabet.afterWord, add, grammar_stride, OpenPanel.stride, panel, OpenPanel.height, OpenPanel.rows]; omega)
            change grammar.alphabet.render (0, 0) ([preL] ++ nxt :: restTail) q = _
            rw [hstep]
            have h04 : grammar.alphabet.afterWord (0, 0) [preL] = (0, 4) := rfl
            rw [h04]
            have hnxt3 : 3 ≤ (panel nxt).height := (by decide +kernel : ∀ s : Label, 3 ≤ (panel s).height) nxt
            have hrend := grammar.alphabet.render_inside_head (0, 4) nxt restTail (q.1, q.2 - 4) (by simp [grammar_stride, OpenPanel.stride]; omega)
            have hadd : add (0, 4) (q.1, q.2 - 4) = q := by apply Prod.ext <;> simp [add] <;> omega
            rw [hadd] at hrend; rw [hrend]; rfl
        · rw [if_neg (by omega),
            bandRow_outside (preLowerCollar nxt r) cut q.2 (by simp [preLowerCollar]; omega)]
          simp [readBits]
      have hmar : ∀ row ∈ preLowerCollar nxt r, ∀ j ≤ 2, row.testBit j = false := by
        intro row hrow j hj
        simp only [preLowerCollar, List.mem_map, List.mem_range] at hrow
        rcases hrow with ⟨k, _, rfl⟩; split
        · exact (panel preL).bits_padding pad _ j (by unfold pad; omega)
        · exact (panel nxt).bits_padding pad _ j (by unfold pad; omega)
      exact checkLowerCollar_sound .highLife pad 2 0 (familyConfig n (0, 0)) cut (preLowerCollar nxt r)
        hcol hmar (fun _ _ _ h => by omega) hchk hLower
  · -- `cut > 4`: lies inside a pair `(p, c)` with `p ∈ {preL, loopL}`, `c ∈ {loopL, sufL}`!
    have hht : stackHeight grammar.alphabet.stride (loopTail n) = 3 + 5 * (n : Int) := by
      have hh := highLifeW3_height n
      simp only [familyWord, stackHeight, List.map_cons, List.sum_cons, grammar_stride, OpenPanel.stride] at hh
      change (4 : Int) + stackHeight grammar.alphabet.stride (loopTail n) = 7 + 5 * (n : Int) at hh
      omega
    obtain ⟨init, p, c, suf, r, hsp, hp, hc, hr1, hrM, hr2, hcut⟩ :=
      locate_cut_hl preL (Or.inl rfl) n 4 cut (by omega) (by omega)
    have hchk : checkUpperCollar .highLife 2 0 (pairUpperCollar p c r) = true := by
      have hp_m : p ∈ [preL, loopL] := by rcases hp with rfl | rfl <;> simp
      have hc_m : c ∈ [loopL, sufL] := by rcases hc with rfl | rfl <;> simp
      have hr_m : r ∈ (List.range (maxCutIn c)).map (· + 1) := by
        simp only [List.mem_map, List.mem_range]; exact ⟨r - 1, by omega, by omega⟩
      exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hl_pair_upper_ok p hp_m) c hc_m) r hr_m
    let anchor := grammar.alphabet.afterWord (0, 0) (init ++ [p])
    have hanch2 : anchor.2 = stackHeight grammar.alphabet.stride (init ++ [p]) := by
      simpa using grammar.alphabet.afterWord_row (0, 0) (init ++ [p])
    have hanch1 : anchor.1 = 0 := afterWord_fst_zero (init ++ [p])
    have hcutA : cut = anchor.2 + (r : Int) := by have h4 : (panel preL).height = 4 := rfl; omega
    have hpreEq : familyWord n = init ++ (p :: c :: suf) := by unfold familyWord; rw [hsp]; simp [List.append_assoc]
    have hanchP : add (grammar.alphabet.afterWord (0, 0) init) (grammar.alphabet.stride p) = anchor :=
      afterWord_snoc (0, 0) init p
    have hanchP1 : (grammar.alphabet.afterWord (0, 0) init).1 = 0 := afterWord_fst_zero init
    have hanchP2 : (grammar.alphabet.afterWord (0, 0) init).2 + (panel p).height = anchor.2 := by
      have := congrArg Prod.snd hanchP; simpa [add, grammar_stride, OpenPanel.stride] using this
    have hp4 : 4 ≤ (panel p).height := by rcases hp with rfl | rfl <;> decide
    have hcol : upperCollar 2 cut (familyConfig n (0, 0)) = bandConfig pad (cut - 4) (pairUpperCollar p c r) := by
      funext q
      unfold upperCollar bandConfig
      by_cases hb : cut - 4 ≤ q.2 ∧ q.2 < cut
      · rw [if_pos (by omega)]
        have hlt : (q.2 - (cut - 4)).toNat < 4 := by omega
        have hbr : bandRow (pairUpperCollar p c r) (cut - 4) q.2 =
            if q.2 < anchor.2 then (panel p).bits pad (q.2 - anchor.2 + (panel p).height)
            else (panel c).bits pad (q.2 - anchor.2) := by
          unfold bandRow; rw [if_pos (by omega)]
          simp only [pairUpperCollar, List.getElem?_map, List.getElem?_range hlt]
          dsimp only [Option.map]; rw [Option.getD_some]
          have hy : (r : Int) - 4 + ((q.2 - (cut - 4)).toNat : Int) = q.2 - anchor.2 := by omega
          rw [hy]
          have hcond : q.2 - anchor.2 < 0 ↔ q.2 < anchor.2 := by omega
          simp only [hcond]
        rw [hbr, familyConfig, hpreEq]
        have hlowP : (grammar.alphabet.afterWord (0, 0) init).2 ≤ q.2 := by omega
        rw [grammar.alphabet.render_after_prefix (0, 0) init (p :: c :: suf) q hlowP]
        by_cases hneg : q.2 < anchor.2
        · rw [if_pos hneg]
          have hin : q.2 - (grammar.alphabet.afterWord (0, 0) init).2 < (grammar.alphabet.stride p).2 := by
            simp [grammar_stride, OpenPanel.stride]; omega
          have hrend := grammar.alphabet.render_inside_head (grammar.alphabet.afterWord (0, 0) init) p (c :: suf)
            (q.1, q.2 - (grammar.alphabet.afterWord (0, 0) init).2) hin
          have hadd : add (grammar.alphabet.afterWord (0, 0) init) (q.1, q.2 - (grammar.alphabet.afterWord (0, 0) init).2) = q := by
            apply Prod.ext <;> simp [add, hanchP1] <;> omega
          rw [hadd] at hrend; rw [hrend]
          have hy : q.2 - (grammar.alphabet.afterWord (0, 0) init).2 = q.2 - anchor.2 + (panel p).height := by omega
          rw [hy]; rfl
        · rw [if_neg hneg]
          have hstep := grammar.alphabet.render_after_prefix (grammar.alphabet.afterWord (0, 0) init) [p] (c :: suf) q
            (by rw [StackAlphabet.afterWord, StackAlphabet.afterWord, hanchP]; omega)
          change grammar.alphabet.render (grammar.alphabet.afterWord (0, 0) init) ([p] ++ c :: suf) q = _
          rw [hstep]
          have hpa : grammar.alphabet.afterWord (grammar.alphabet.afterWord (0, 0) init) [p] = anchor := hanchP
          rw [hpa]
          have hin : q.2 - anchor.2 < (grammar.alphabet.stride c).2 := by simp [grammar_stride, OpenPanel.stride]; omega
          have hrend := grammar.alphabet.render_inside_head anchor c suf (q.1, q.2 - anchor.2) hin
          have hadd : add anchor (q.1, q.2 - anchor.2) = q := by apply Prod.ext <;> simp [add, hanch1] <;> omega
          rw [hadd] at hrend; rw [hrend]; rfl
      · rw [if_neg (by omega),
          bandRow_outside (pairUpperCollar p c r) (cut - 4) q.2 (by simp [pairUpperCollar]; omega)]
        simp [readBits]
    have hmar : ∀ row ∈ pairUpperCollar p c r, ∀ j ≤ 2, row.testBit j = false := by
      intro row hrow j hj
      simp only [pairUpperCollar, List.mem_map, List.mem_range] at hrow
      rcases hrow with ⟨k, _, rfl⟩; split
      · exact (panel p).bits_padding pad _ j (by unfold pad; omega)
      · exact (panel c).bits_padding pad _ j (by unfold pad; omega)
    exact checkUpperCollar_sound .highLife pad 2 0 (familyConfig n (0, 0)) cut (pairUpperCollar p c r)
      hcol hmar (fun _ _ _ h => by omega) hchk hUpper

end HighLifeW3

/-! ## Part 2: Conway's Life `W = 4, P = 2` Exponentially-Branching Indivisible Oscillator Family -/

namespace LifeW4

abbrev Label := Fin 8

def pad : Nat := 4

def panel : Label → OpenPanel
  | ⟨0, _⟩ => ⟨0, 3, [3, 0, 15, 9, 4, 1, 14, 1, 4]⟩   -- Pre phase 0 (h=10)
  | ⟨1, _⟩ => ⟨0, 3, [3, 0, 15, 9, 2, 8, 7, 8, 2]⟩    -- Pre phase 1
  | ⟨2, _⟩ => ⟨0, 1, [14, 1, 4]⟩                       -- A   phase 0 (h=4)
  | ⟨3, _⟩ => ⟨0, 8, [7, 8, 2]⟩                        -- A   phase 1
  | ⟨4, _⟩ => ⟨0, 4, [1, 14, 1, 4]⟩                    -- B   phase 0 (h=5)
  | ⟨5, _⟩ => ⟨0, 2, [8, 7, 8, 2]⟩                     -- B   phase 1
  | ⟨6, _⟩ => ⟨0, 9, [15, 0, 12, 12]⟩                  -- Suf phase 0 (h=5)
  | ⟨7, _⟩ => ⟨0, 9, [15, 0, 12, 12]⟩                  -- Suf phase 1

def advance (s : Label) : Label := ⟨(s.val / 2) * 2 + (s.val + 1) % 2, by omega⟩
def stepDx (_ : Label) : Int := 0
def starts (s : Label) : Bool := s.val < 2
def finishes (s : Label) : Bool := 6 ≤ s.val
def edgeBool (a b : Label) : Bool := (a.val < 6) && (2 ≤ b.val) && (a.val % 2 == b.val % 2)
def edge (a b : Label) : Prop := edgeBool a b = true
instance (a b : Label) : Decidable (edge a b) := inferInstanceAs (Decidable (edgeBool a b = true))

private def beforeOpts (s : Label) : List (Option Label) :=
  (if starts s then [none] else []) ++ ((List.finRange 8).filter fun a => edgeBool a s).map some

private def afterOpts (s : Label) : List (Option Label) :=
  (if finishes s then [none] else []) ++ ((List.finRange 8).filter fun b => edgeBool s b).map some

private def allWindows : List (Label × Option Label × Option Label) :=
  (List.finRange 8).flatMap fun s =>
    (beforeOpts s).flatMap fun a => (afterOpts s).map fun b => (s, a, b)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem check_all_windows :
    allWindows.all (fun (s, a, b) => OpenPanel.checkBand .life pad panel advance stepDx a s b) = true := by
  decide +kernel

def grammar : OpenGrammar Label where
  br := .life
  pad := pad
  padPos := by decide
  period := 2
  totalDx := 0
  panel := panel
  exitRange := by decide +kernel
  advance := advance
  stepDx := stepDx
  dxRange := by decide +kernel
  starts := starts
  finishes := finishes
  edge := edge
  sameHeight := by decide +kernel
  advance_edge := by decide +kernel
  seam_shift := by decide +kernel
  caps_advance := by decide +kernel
  phase_cycle := by decide +kernel
  start_totalDx := by decide +kernel
  window_sound := by
    intro head before after hBefore hAfter
    apply OpenPanel.checkBand_sound .life pad (by decide) panel (by decide +kernel) advance stepDx (by decide +kernel)
    apply List.all_eq_true.mp check_all_windows (head, before, after)
    apply List.mem_flatMap.mpr
    refine ⟨head, mem_finRange head, ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨before, ?_, List.mem_map.mpr ⟨after, ?_, rfl⟩⟩
    · cases before with
      | none => simp [beforeOpts, hBefore]
      | some prev => simp [beforeOpts, mem_finRange prev, show edgeBool prev head = true from hBefore]
    · cases after with
      | none => simp [afterOpts, hAfter]
      | some next => simp [afterOpts, mem_finRange next, show edgeBool head next = true from hAfter]

@[simp] theorem grammar_stride (s : Label) : grammar.alphabet.stride s = (panel s).stride := rfl
@[simp] theorem grammar_draw (s : Label) : grammar.alphabet.draw s = (panel s).draw pad := rfl

abbrev preL : Label := ⟨0, by decide⟩
abbrev aL   : Label := ⟨2, by decide⟩
abbrev bL   : Label := ⟨4, by decide⟩
abbrev sufL : Label := ⟨6, by decide⟩

def loopTail : List Bool → List Label
  | [] => [sufL]
  | false :: rest => aL :: loopTail rest
  | true  :: rest => bL :: loopTail rest

def wordOfBits (w : List Bool) : List Label := preL :: loopTail w
def lifeW4Config (w : List Bool) (origin : Point) : Config := grammar.alphabet.render origin (wordOfBits w)

theorem loopTail_legal (prev : Label) (hp : prev = preL ∨ prev = aL ∨ prev = bL) (w : List Bool) :
    grammar.TailLegal prev (loopTail w) := by
  induction w generalizing prev with
  | nil =>
    change edge prev sufL ∧ finishes sufL = true
    rcases hp with rfl | rfl | rfl <;> decide
  | cons b rest ih =>
    cases b with
    | false =>
      have he : edge prev aL := by rcases hp with rfl | rfl | rfl <;> decide
      exact ⟨he, ih aL (Or.inr (Or.inl rfl))⟩
    | true =>
      have he : edge prev bL := by rcases hp with rfl | rfl | rfl <;> decide
      exact ⟨he, ih bL (Or.inr (Or.inr rfl))⟩

theorem lifeW4_returns (w : List Bool) (origin : Point) :
    returns life 2 (0, 0) (lifeW4Config w origin) :=
  grammar.word_returns preL (loopTail w) ⟨by decide, loopTail_legal preL (Or.inl rfl) w⟩ origin

private theorem panel_living_inside (s : Label) (p : Point) (lit : (panel s).draw pad p = true) :
    inRect (0, 0) 4 (panel s).height p := by
  have hrb : ∀ s : Label, ((panel s).rows.all fun n => decide (n < 16)) = true := by decide +kernel
  have hbits : (panel s).bits pad p.2 < 2 ^ 8 := by
    unfold OpenPanel.bits
    split
    · cases h : (panel s).rows[p.2.toNat]? with
      | none => simp
      | some raw =>
        have hb : raw < 16 := of_decide_eq_true (List.all_eq_true.mp (hrb s) raw (List.mem_of_getElem? h))
        simp only [Option.getD_some, Nat.shiftLeft_eq, pad]
        change raw * 16 < 256; omega
    · decide
  change (0 : Int) ≤ p.1 ∧ p.1 < 0 + 4 ∧ 0 ≤ p.2 ∧ p.2 < 0 + ((panel s).height : Int)
  by_cases lower : 0 ≤ p.1 + pad
  · have actual : ((panel s).bits pad p.2).testBit (p.1 + pad).toNat = true := by
      simpa only [OpenPanel.draw, readBits, if_pos lower] using lit
    have left : 0 ≤ p.1 := by
      apply Classical.byContradiction; intro bad
      rw [(panel s).bits_padding pad p.2 (p.1 + pad).toNat (by unfold pad; omega)] at actual; contradiction
    have right : p.1 < 4 := by
      apply Classical.byContradiction; intro bad
      have hpow : 2 ^ 8 ≤ 2 ^ (p.1 + pad).toNat := Nat.pow_le_pow_right (by decide) (by unfold pad; omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hbits hpow)] at actual; contradiction
    have vert : 0 ≤ p.2 ∧ p.2 < (panel s).height := by
      apply Classical.byContradiction; intro bad
      rw [(panel s).bits_outside pad p.2 (by omega), Nat.zero_testBit] at actual; contradiction
    exact ⟨left, right, vert.1, by simpa only [Int.zero_add] using vert.2⟩
  · simp [OpenPanel.draw, readBits, lower] at lit

private def panelSites (s : Label) : List Point :=
  (List.finRange (panel s).height).flatMap fun y => (List.finRange 4).map fun x => rectPoint (0, 0) x y

private def wordCells (origin : Point) : List Label → List Point
  | [] => []
  | a :: xs => ((panelSites a).filter (grammar.alphabet.draw a)).map (add origin) ++
      wordCells (add origin (grammar.alphabet.stride a)) xs

private theorem finite_wordCells (word : List Label) (origin : Point) :
    finitePattern (wordCells origin word) = grammar.alphabet.render origin word := by
  funext p
  apply Bool.eq_iff_iff.mpr
  rw [finitePattern, List.contains_iff_mem]
  induction word generalizing origin with
  | nil => simp [wordCells, StackAlphabet.render, emptyConfig]
  | cons a xs ih =>
    have pull (q : Point) (h : add origin q = p) : q = sub p origin := by
      subst p; apply Prod.ext <;> simp [add, sub] <;> omega
    have push : add origin (sub p origin) = p := by apply Prod.ext <;> simp [add, sub] <;> omega
    have hcov : ∀ q, grammar.alphabet.draw a q = true → q ∈ panelSites a := by
      intro q hq
      obtain ⟨x, y, rfl⟩ := represented_in_rect (panel_living_inside a q hq)
      exact List.mem_flatMap.mpr ⟨y, mem_finRange y, List.mem_map.mpr ⟨x, mem_finRange x, rfl⟩⟩
    have here : p ∈ ((panelSites a).filter (grammar.alphabet.draw a)).map (add origin) ↔
        grammar.alphabet.draw a (sub p origin) = true := by
      rw [List.mem_map]
      constructor
      · rintro ⟨q, mem, h⟩; simpa [pull q h] using (List.mem_filter.mp mem).2
      · intro lit; exact ⟨_, List.mem_filter.mpr ⟨hcov _ lit, lit⟩, push⟩
    simp only [wordCells, StackAlphabet.render, joinRows, List.mem_append, here, ih, shift]
    split
    next row =>
      have dark : ∀ (ys : List Label) (o : Point), p.2 < o.2 → grammar.alphabet.render o ys p = false := by
        intro ys o above
        cases ys with
        | nil => rfl
        | cons y ys =>
          have pos := grammar.alphabet.positive y
          simp only [StackAlphabet.render, joinRows,
            if_pos (show p.2 < o.2 + (grammar.alphabet.stride y).2 by omega), shift]
          exact grammar.alphabet.supported y _ (Or.inl (by dsimp [sub]; omega))
      rw [dark xs _ (by simp only [add, grammar_stride] at row ⊢; omega)]; simp
    next row =>
      have dark := grammar.alphabet.supported a (sub p origin) (Or.inr (by simp only [sub, grammar_stride] at row ⊢; omega))
      simp [dark]

theorem lifeW4_least_period (w : List Bool) (origin : Point) :
    ¬ ∃ d, returns life 1 d (lifeW4Config w origin) := by
  have hfin := finite_wordCells (wordOfBits w) origin
  have hne : wordCells origin (wordOfBits w) ≠ [] := by
    intro he
    have hlit : lifeW4Config w origin (add origin (0, 0)) = true := by
      have h := grammar.alphabet.render_inside_head origin preL (loopTail w) (0, 0) (by decide)
      rw [lifeW4Config, wordOfBits, h]; decide
    unfold lifeW4Config at hlit; rw [← hfin, he] at hlit; contradiction
  have hosc : step life (lifeW4Config w origin) ≠ lifeW4Config w origin := by
    intro hsame
    have h0 : lifeW4Config w origin (add origin (2, 5)) = true := by
      have h := grammar.alphabet.render_inside_head origin preL (loopTail w) (2, 5) (by decide)
      rw [lifeW4Config, wordOfBits, h]; decide
    have h1 : step life (lifeW4Config w origin) (add origin (2, 5)) = false := by
      have hstep : step life (grammar.alphabet.render origin (preL :: loopTail w)) =
          grammar.alphabet.render (add origin (grammar.delta preL))
            (grammar.advance preL :: (loopTail w).map grammar.advance) :=
        grammar.word_step preL (loopTail w) ⟨by decide, loopTail_legal preL (Or.inl rfl) w⟩ origin
      have hdx0 : add origin (grammar.delta preL) = origin := by
        apply Prod.ext <;> simp [add, OpenGrammar.delta, grammar, stepDx]
      rw [lifeW4Config, wordOfBits, hstep, hdx0]
      have h := grammar.alphabet.render_inside_head origin (grammar.advance preL)
        ((loopTail w).map grammar.advance) (2, 5) (by decide)
      rw [h]; decide
    rw [hsame, h0] at h1; contradiction
  have hret := lifeW4_returns w origin
  unfold lifeW4Config at hret hosc ⊢
  rw [← hfin] at hret hosc ⊢
  exact no_shorter_period_two hne hret hosc

private theorem render_above_dead (o : Point) (ws : List Label) (p : Point) (above : p.2 < o.2) :
    grammar.alphabet.render o ws p = false := by
  cases ws with
  | nil => rfl
  | cons s rest =>
    have pos := grammar.alphabet.positive s
    simp only [StackAlphabet.render, joinRows,
      if_pos (show p.2 < o.2 + (grammar.alphabet.stride s).2 by omega), shift]
    exact grammar.alphabet.supported s _ (Or.inl (by simp [sub]; omega))

/-- Prefix-free injectivity of `{A, B}^*` (`A[0]=1`, `B[0]=4`, `Suf[0]=9` differ at local row 0!). -/
theorem lifeW4_injective (w₁ w₂ : List Bool)
    (heq : lifeW4Config w₁ (0, 0) = lifeW4Config w₂ (0, 0)) : w₁ = w₂ := by
  have htail : ∀ (anchor : Point) (u v : List Bool),
      grammar.alphabet.render anchor (loopTail u) = grammar.alphabet.render anchor (loopTail v) → u = v := by
    intro anchor u
    induction u generalizing anchor with
    | nil =>
      intro v hv
      cases v with
      | nil => rfl
      | cons b rest =>
        -- `Suf[0] = 9` (bit 3 = true), whereas `A[0] = 1` and `B[0] = 4` both have bit 3 = false!
        have hS : grammar.alphabet.render anchor (loopTail []) (add anchor (3, 0)) = true := by
          have h := grammar.alphabet.render_inside_head anchor sufL [] (3, 0) (by decide)
          rw [loopTail, h]; decide
        have hAB : grammar.alphabet.render anchor (loopTail (b :: rest)) (add anchor (3, 0)) = false := by
          cases b
          · have h := grammar.alphabet.render_inside_head anchor aL (loopTail rest) (3, 0) (by decide)
            rw [loopTail, h]; decide
          · have h := grammar.alphabet.render_inside_head anchor bL (loopTail rest) (3, 0) (by decide)
            rw [loopTail, h]; decide
        rw [hv, hAB] at hS; contradiction
    | cons b₁ r₁ ih =>
      intro v hv
      cases v with
      | nil =>
        have hS : grammar.alphabet.render anchor (loopTail []) (add anchor (3, 0)) = true := by
          have h := grammar.alphabet.render_inside_head anchor sufL [] (3, 0) (by decide)
          rw [loopTail, h]; decide
        have hAB : grammar.alphabet.render anchor (loopTail (b₁ :: r₁)) (add anchor (3, 0)) = false := by
          cases b₁
          · have h := grammar.alphabet.render_inside_head anchor aL (loopTail r₁) (3, 0) (by decide)
            rw [loopTail, h]; decide
          · have h := grammar.alphabet.render_inside_head anchor bL (loopTail r₁) (3, 0) (by decide)
            rw [loopTail, h]; decide
        rw [hv, hS] at hAB; contradiction
      | cons b₂ r₂ =>
        cases b₁ <;> cases b₂
        · congr 1
          apply ih (add anchor (grammar.alphabet.stride aL))
          funext q
          by_cases hlow : (add anchor (grammar.alphabet.stride aL)).2 ≤ q.2
          · have h1 := grammar.alphabet.render_after_prefix anchor [aL] (loopTail r₁) q (by simpa [StackAlphabet.afterWord] using hlow)
            have h2 := grammar.alphabet.render_after_prefix anchor [aL] (loopTail r₂) q (by simpa [StackAlphabet.afterWord] using hlow)
            have hq := congrFun hv q
            change grammar.alphabet.render anchor ([aL] ++ loopTail r₁) q =
                   grammar.alphabet.render anchor ([aL] ++ loopTail r₂) q at hq
            rw [h1, h2] at hq; simpa [StackAlphabet.afterWord] using hq
          · rw [render_above_dead _ _ q (by omega), render_above_dead _ _ q (by omega)]
        · have hA : grammar.alphabet.render anchor (loopTail (false :: r₁)) (add anchor (0, 0)) = true := by
            have h := grammar.alphabet.render_inside_head anchor aL (loopTail r₁) (0, 0) (by decide)
            rw [loopTail, h]; decide
          have hB : grammar.alphabet.render anchor (loopTail (true :: r₂)) (add anchor (0, 0)) = false := by
            have h := grammar.alphabet.render_inside_head anchor bL (loopTail r₂) (0, 0) (by decide)
            rw [loopTail, h]; decide
          rw [hv, hB] at hA; contradiction
        · have hB : grammar.alphabet.render anchor (loopTail (true :: r₁)) (add anchor (0, 0)) = false := by
            have h := grammar.alphabet.render_inside_head anchor bL (loopTail r₁) (0, 0) (by decide)
            rw [loopTail, h]; decide
          have hA : grammar.alphabet.render anchor (loopTail (false :: r₂)) (add anchor (0, 0)) = true := by
            have h := grammar.alphabet.render_inside_head anchor aL (loopTail r₂) (0, 0) (by decide)
            rw [loopTail, h]; decide
          rw [hv, hA] at hB; contradiction
        · congr 1
          apply ih (add anchor (grammar.alphabet.stride bL))
          funext q
          by_cases hlow : (add anchor (grammar.alphabet.stride bL)).2 ≤ q.2
          · have h1 := grammar.alphabet.render_after_prefix anchor [bL] (loopTail r₁) q (by simpa [StackAlphabet.afterWord] using hlow)
            have h2 := grammar.alphabet.render_after_prefix anchor [bL] (loopTail r₂) q (by simpa [StackAlphabet.afterWord] using hlow)
            have hq := congrFun hv q
            change grammar.alphabet.render anchor ([bL] ++ loopTail r₁) q =
                   grammar.alphabet.render anchor ([bL] ++ loopTail r₂) q at hq
            rw [h1, h2] at hq; simpa [StackAlphabet.afterWord] using hq
          · rw [render_above_dead _ _ q (by omega), render_above_dead _ _ q (by omega)]
  apply htail (grammar.alphabet.stride preL) w₁ w₂
  funext q
  by_cases hlow : (grammar.alphabet.stride preL).2 ≤ q.2
  · have h1 := grammar.alphabet.render_after_prefix (0, 0) [preL] (loopTail w₁) q (by simpa [StackAlphabet.afterWord, add] using hlow)
    have h2 := grammar.alphabet.render_after_prefix (0, 0) [preL] (loopTail w₂) q (by simpa [StackAlphabet.afterWord, add] using hlow)
    have hq := congrFun heq q
    change grammar.alphabet.render (0, 0) ([preL] ++ loopTail w₁) q =
           grammar.alphabet.render (0, 0) ([preL] ++ loopTail w₂) q at hq
    rw [h1, h2] at hq; simpa [StackAlphabet.afterWord, add] using hq
  · rw [render_above_dead _ _ q (by omega), render_above_dead _ _ q (by omega)]

/-- Upper/lower 4-row collars for `LifeW4` (every interior row cut covered!). -/
def preUpperCollar (r : Nat) : List Nat :=
  (List.range 4).map fun (k : Nat) => (panel preL).bits pad ((r : Int) - 4 + (k : Int))

def preLowerCollar (r : Nat) : List Nat :=
  (List.range 4).map fun (k : Nat) => (panel preL).bits pad ((r : Int) + (k : Int))

def pairUpperCollar (p c : Label) (r : Nat) : List Nat :=
  let hp : Int := (panel p).height
  (List.range 4).map fun (k : Nat) =>
    let y : Int := (r : Int) - 4 + (k : Int)
    if y < 0 then (panel p).bits pad (y + hp) else (panel c).bits pad y

private theorem l4_pre_upper_ok :
    ([1, 4, 6, 7, 8, 9, 10].all fun r => checkUpperCollar .life 2 0 (preUpperCollar r)) = true := by
  decide +kernel

private theorem l4_pre_lower_ok :
    ([2, 3, 5].all fun r => checkLowerCollar .life 2 0 (preLowerCollar r)) = true := by
  decide +kernel

def maxCutIn (c : Label) : Nat := if c == sufL then 4 else (panel c).height

private theorem l4_pair_upper_ok :
    ([preL, aL, bL].all fun p =>
      ([aL, bL, sufL].all fun c =>
        ((List.range (maxCutIn c)).map (· + 1)).all fun r =>
          checkUpperCollar .life 2 0 (pairUpperCollar p c r))) = true := by
  decide +kernel

private theorem afterWord_snoc (o : Point) (xs : List Label) (p : Label) :
    add (grammar.alphabet.afterWord o xs) (grammar.alphabet.stride p) =
      grammar.alphabet.afterWord o (xs ++ [p]) := by
  induction xs generalizing o with
  | nil => rfl
  | cons x rest ih => exact ih (add o (grammar.alphabet.stride x))

private theorem afterWord_fst_zero (xs : List Label) :
    (grammar.alphabet.afterWord (0, 0) xs).1 = 0 := by
  have h : ∀ (o : Point), o.1 = 0 → (grammar.alphabet.afterWord o xs).1 = 0 := by
    induction xs with
    | nil => intro o ho; exact ho
    | cons x rest ih =>
      intro o ho; apply ih
      have hex0 : (panel x).exit = 0 := (by decide +kernel : ∀ t : Label, (panel t).exit = 0) x
      simp [add, grammar_stride, OpenPanel.stride, hex0, ho]
  exact h (0, 0) rfl

private theorem locate_cut_l4 (prev : Label) (hp : prev ∈ [preL, aL, bL])
    (w : List Bool) (off cut : Int) (hlow : off < cut)
    (hhigh : cut < off + stackHeight grammar.alphabet.stride (loopTail w)) :
    ∃ (init : List Label) (p c : Label) (suf : List Label) (r : Nat),
      prev :: loopTail w = (init ++ [p, c]) ++ suf ∧
      p ∈ [preL, aL, bL] ∧ c ∈ [aL, bL, sufL] ∧
      1 ≤ r ∧ r ≤ maxCutIn c ∧ r ≤ (panel c).height ∧
      cut = off + stackHeight grammar.alphabet.stride (init ++ [p]) - (panel prev).height + (r : Int) := by
  induction w generalizing prev off with
  | nil =>
    have hc : cut < off + 5 := by
      simpa [loopTail, stackHeight, grammar_stride, OpenPanel.stride, panel, OpenPanel.height, OpenPanel.rows] using hhigh
    refine ⟨[], prev, sufL, [], (cut - off).toNat, by simp [loopTail], hp, by decide, by omega, by change _ ≤ 4; omega, by change _ ≤ 5; omega, ?_⟩
    simp only [List.nil_append, stackHeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.add_zero, grammar_stride, OpenPanel.stride]
    omega
  | cons b rest ih =>
    let cur := if b then bL else aL
    have hc_m : cur ∈ [aL, bL, sufL] := by cases b <;> decide
    have hc_p : cur ∈ [preL, aL, bL] := by cases b <;> decide
    have hmax_cur : maxCutIn cur = (panel cur).height := by cases b <;> decide
    have hlt_eq : loopTail (b :: rest) = cur :: loopTail rest := by cases b <;> rfl
    rw [hlt_eq] at hhigh ⊢
    by_cases hhere : cut ≤ off + (panel cur).height
    · refine ⟨[], prev, cur, loopTail rest, (cut - off).toNat, by simp, hp, hc_m, by omega, by rw [hmax_cur]; omega, by omega, ?_⟩
      simp only [List.nil_append, stackHeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Int.add_zero, grammar_stride, OpenPanel.stride]
      omega
    · have hhigh' : cut < (off + (panel cur).height) + stackHeight grammar.alphabet.stride (loopTail rest) := by
        simp only [stackHeight, List.map_cons, List.sum_cons, grammar_stride, OpenPanel.stride] at hhigh ⊢; omega
      obtain ⟨init, p, c, suf, r, hsp, hpp, hcc, hr1, hrM, hr2, hcut⟩ :=
        ih cur hc_p (off + (panel cur).height) (by omega) hhigh'
      refine ⟨prev :: init, p, c, suf, r, ?_, hpp, hcc, hr1, hrM, hr2, ?_⟩
      · simpa [List.cons_append] using congrArg (prev :: ·) hsp
      · simp only [List.cons_append, stackHeight, List.map_cons, List.sum_cons, grammar_stride, OpenPanel.stride] at hcut ⊢
        omega

/-- **Global ALL-ROWS Vertical Indivisibility for `LifeW4`**:
    For EVERY binary word `w : List Bool` and EVERY interior horizontal cut `cut`,
    splitting `lifeW4Config w (0, 0)` at `cut` ALWAYS refutes `T² = id`! -/
theorem lifeW4_all_rows_indivisible (w : List Bool) (cut : Int)
    (hlow : 0 < cut) (hhigh : cut < stackHeight grammar.alphabet.stride (wordOfBits w)) :
    VerticallyIndivisibleAt life 2 0 (lifeW4Config w (0, 0)) cut := by
  intro ⟨hUpper, hLower⟩
  by_cases hpre : cut ≤ 10
  · let r : Nat := cut.toNat
    have hr_bound : 1 ≤ r ∧ r ≤ 10 := by omega
    by_cases hlowCut : r = 2 ∨ r = 3 ∨ r = 5
    · -- Lower 4-row collar `[r, r+4)` lies strictly inside `Pre` (height 10 ≥ 5 + 4)!
      have hr_m : r ∈ [2, 3, 5] := by rcases hlowCut with h | h | h <;> simp [h]
      have hchk : checkLowerCollar .life 2 0 (preLowerCollar r) = true :=
        List.all_eq_true.mp l4_pre_lower_ok r hr_m
      have hcol : lowerCollar 2 cut (lifeW4Config w (0, 0)) = bandConfig pad cut (preLowerCollar r) := by
        funext q; unfold lowerCollar bandConfig
        by_cases hb : cut ≤ q.2 ∧ q.2 < cut + 4
        · have hlt : (q.2 - cut).toNat < 4 := by omega
          unfold bandRow
          rw [if_pos (by omega), if_pos (by omega)]
          simp only [preLowerCollar, List.getElem?_map, List.getElem?_range hlt]
          dsimp only [Option.map]; rw [Option.getD_some]
          have hy : (r : Int) + ((q.2 - cut).toNat : Int) = q.2 := by omega
          rw [hy]
          have hq10 : q.2 < (grammar.alphabet.stride preL).2 := by
            change q.2 < 10; rcases hlowCut with h | h | h <;> omega
          have hrend := grammar.alphabet.render_inside_head (0, 0) preL (loopTail w) q hq10
          have hadd : add (0, 0) q = q := by apply Prod.ext <;> simp [add]
          rw [hadd] at hrend; rw [lifeW4Config, wordOfBits, hrend]; rfl
        · rw [if_neg (by omega),
            bandRow_outside (preLowerCollar r) cut q.2 (by simp [preLowerCollar]; omega)]
          simp [readBits]
      have hmar : ∀ row ∈ preLowerCollar r, ∀ j ≤ 2, row.testBit j = false := by
        intro row hrow j hj
        simp only [preLowerCollar, List.mem_map, List.mem_range] at hrow
        rcases hrow with ⟨k, _, rfl⟩; exact (panel preL).bits_padding pad _ j (by unfold pad; omega)
      exact checkLowerCollar_sound .life pad 2 0 (lifeW4Config w (0, 0)) cut (preLowerCollar r)
        hcol hmar (fun _ _ _ h => by omega) hchk hLower
    · -- Upper 4-row collar inside `Pre`!
      have hr_m : r ∈ [1, 4, 6, 7, 8, 9, 10] := by
        have : r = 1 ∨ r = 4 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 := by omega
        rcases this with h | h | h | h | h | h | h <;> simp [h]
      have hchk : checkUpperCollar .life 2 0 (preUpperCollar r) = true :=
        List.all_eq_true.mp l4_pre_upper_ok r hr_m
      have hcol : upperCollar 2 cut (lifeW4Config w (0, 0)) = bandConfig pad (cut - 4) (preUpperCollar r) := by
        funext q; unfold upperCollar bandConfig
        by_cases hb : cut - 4 ≤ q.2 ∧ q.2 < cut
        · have hlt : (q.2 - (cut - 4)).toNat < 4 := by omega
          unfold bandRow
          rw [if_pos (by omega), if_pos (by omega)]
          simp only [preUpperCollar, List.getElem?_map, List.getElem?_range hlt]
          dsimp only [Option.map]; rw [Option.getD_some]
          have hy : (r : Int) - 4 + ((q.2 - (cut - 4)).toNat : Int) = q.2 := by omega
          rw [hy]
          by_cases hneg : q.2 < 0
          · rw [lifeW4Config, render_above_dead (0, 0) (wordOfBits w) q hneg,
                (panel preL).bits_outside pad q.2 (Or.inl hneg)]
            simp [readBits]
          · have hq10 : q.2 < (grammar.alphabet.stride preL).2 := by change q.2 < 10; omega
            have hrend := grammar.alphabet.render_inside_head (0, 0) preL (loopTail w) q hq10
            have hadd : add (0, 0) q = q := by apply Prod.ext <;> simp [add]
            rw [hadd] at hrend; rw [lifeW4Config, wordOfBits, hrend]; rfl
        · rw [if_neg (by omega),
            bandRow_outside (preUpperCollar r) (cut - 4) q.2 (by simp [preUpperCollar]; omega)]
          simp [readBits]
      have hmar : ∀ row ∈ preUpperCollar r, ∀ j ≤ 2, row.testBit j = false := by
        intro row hrow j hj
        simp only [preUpperCollar, List.mem_map, List.mem_range] at hrow
        rcases hrow with ⟨k, _, rfl⟩; exact (panel preL).bits_padding pad _ j (by unfold pad; omega)
      exact checkUpperCollar_sound .life pad 2 0 (lifeW4Config w (0, 0)) cut (preUpperCollar r)
        hcol hmar (fun _ _ _ h => by omega) hchk hUpper
  · have hhighTail : cut < 10 + stackHeight grammar.alphabet.stride (loopTail w) := by
      have h10 : stackHeight grammar.alphabet.stride (wordOfBits w) =
          10 + stackHeight grammar.alphabet.stride (loopTail w) := by
        simp only [wordOfBits, stackHeight, List.map_cons, List.sum_cons, grammar_stride, OpenPanel.stride]; rfl
      omega
    obtain ⟨init, p, c, suf, r, hsp, hp, hc, hr1, hrM, hr2, hcut⟩ :=
      locate_cut_l4 preL (by decide) w 10 cut (by omega) hhighTail
    have hchk : checkUpperCollar .life 2 0 (pairUpperCollar p c r) = true := by
      have hr_m : r ∈ (List.range (maxCutIn c)).map (· + 1) := by
        simp only [List.mem_map, List.mem_range]; exact ⟨r - 1, by omega, by omega⟩
      exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp l4_pair_upper_ok p hp) c hc) r hr_m
    let anchor := grammar.alphabet.afterWord (0, 0) (init ++ [p])
    have hanch2 : anchor.2 = stackHeight grammar.alphabet.stride (init ++ [p]) := by
      simpa using grammar.alphabet.afterWord_row (0, 0) (init ++ [p])
    have hanch1 : anchor.1 = 0 := afterWord_fst_zero (init ++ [p])
    have hcutA : cut = anchor.2 + (r : Int) := by have h10 : (panel preL).height = 10 := rfl; omega
    have hpreEq : wordOfBits w = init ++ (p :: c :: suf) := by unfold wordOfBits; rw [hsp]; simp [List.append_assoc]
    have hanchP : add (grammar.alphabet.afterWord (0, 0) init) (grammar.alphabet.stride p) = anchor :=
      afterWord_snoc (0, 0) init p
    have hanchP1 : (grammar.alphabet.afterWord (0, 0) init).1 = 0 := afterWord_fst_zero init
    have hanchP2 : (grammar.alphabet.afterWord (0, 0) init).2 + (panel p).height = anchor.2 := by
      have := congrArg Prod.snd hanchP; simpa [add, grammar_stride, OpenPanel.stride] using this
    have hp4 : 4 ≤ (panel p).height := (by decide +kernel : ∀ s : Label, 4 ≤ (panel s).height) p
    have hcol : upperCollar 2 cut (lifeW4Config w (0, 0)) = bandConfig pad (cut - 4) (pairUpperCollar p c r) := by
      funext q; unfold upperCollar bandConfig
      by_cases hb : cut - 4 ≤ q.2 ∧ q.2 < cut
      · rw [if_pos (by omega)]
        have hlt : (q.2 - (cut - 4)).toNat < 4 := by omega
        have hbr : bandRow (pairUpperCollar p c r) (cut - 4) q.2 =
            if q.2 < anchor.2 then (panel p).bits pad (q.2 - anchor.2 + (panel p).height)
            else (panel c).bits pad (q.2 - anchor.2) := by
          unfold bandRow; rw [if_pos (by omega)]
          simp only [pairUpperCollar, List.getElem?_map, List.getElem?_range hlt]
          dsimp only [Option.map]; rw [Option.getD_some]
          have hy : (r : Int) - 4 + ((q.2 - (cut - 4)).toNat : Int) = q.2 - anchor.2 := by omega
          rw [hy]
          have hcond : q.2 - anchor.2 < 0 ↔ q.2 < anchor.2 := by omega
          simp only [hcond]
        rw [hbr, lifeW4Config, hpreEq]
        have hlowP : (grammar.alphabet.afterWord (0, 0) init).2 ≤ q.2 := by omega
        rw [grammar.alphabet.render_after_prefix (0, 0) init (p :: c :: suf) q hlowP]
        by_cases hneg : q.2 < anchor.2
        · rw [if_pos hneg]
          have hin : q.2 - (grammar.alphabet.afterWord (0, 0) init).2 < (grammar.alphabet.stride p).2 := by
            simp [grammar_stride, OpenPanel.stride]; omega
          have hrend := grammar.alphabet.render_inside_head (grammar.alphabet.afterWord (0, 0) init) p (c :: suf)
            (q.1, q.2 - (grammar.alphabet.afterWord (0, 0) init).2) hin
          have hadd : add (grammar.alphabet.afterWord (0, 0) init) (q.1, q.2 - (grammar.alphabet.afterWord (0, 0) init).2) = q := by
            apply Prod.ext <;> simp [add, hanchP1] <;> omega
          rw [hadd] at hrend; rw [hrend]
          have hy : q.2 - (grammar.alphabet.afterWord (0, 0) init).2 = q.2 - anchor.2 + (panel p).height := by omega
          rw [hy]; rfl
        · rw [if_neg hneg]
          have hstep := grammar.alphabet.render_after_prefix (grammar.alphabet.afterWord (0, 0) init) [p] (c :: suf) q
            (by rw [StackAlphabet.afterWord, StackAlphabet.afterWord, hanchP]; omega)
          change grammar.alphabet.render (grammar.alphabet.afterWord (0, 0) init) ([p] ++ c :: suf) q = _
          rw [hstep]
          have hpa : grammar.alphabet.afterWord (grammar.alphabet.afterWord (0, 0) init) [p] = anchor := hanchP
          rw [hpa]
          have hin : q.2 - anchor.2 < (grammar.alphabet.stride c).2 := by simp [grammar_stride, OpenPanel.stride]; omega
          have hrend := grammar.alphabet.render_inside_head anchor c suf (q.1, q.2 - anchor.2) hin
          have hadd : add anchor (q.1, q.2 - anchor.2) = q := by apply Prod.ext <;> simp [add, hanch1] <;> omega
          rw [hadd] at hrend; rw [hrend]; rfl
      · rw [if_neg (by omega),
          bandRow_outside (pairUpperCollar p c r) (cut - 4) q.2 (by simp [pairUpperCollar]; omega)]
        simp [readBits]
    have hmar : ∀ row ∈ pairUpperCollar p c r, ∀ j ≤ 2, row.testBit j = false := by
      intro row hrow j hj
      simp only [pairUpperCollar, List.mem_map, List.mem_range] at hrow
      rcases hrow with ⟨k, _, rfl⟩; split
      · exact (panel p).bits_padding pad _ j (by unfold pad; omega)
      · exact (panel c).bits_padding pad _ j (by unfold pad; omega)
    exact checkUpperCollar_sound .life pad 2 0 (lifeW4Config w (0, 0)) cut (pairUpperCollar p c r)
      hcol hmar (fun _ _ _ h => by omega) hchk hUpper

end LifeW4

/-! ## Part 3: Formal Width-3 Conway's Life Obstruction / Impossibility Theorem -/

namespace LifeW3Obstruction

/-- A configuration supported in the width-3 vertical strip `[0, 3) × [0, H)`. -/
def InStrip3 (X : Config) (H : Nat) : Prop :=
  ∀ p, X p = true → 0 ≤ p.1 ∧ p.1 < 3 ∧ 0 ≤ p.2 ∧ p.2 < (H : Int)

/-- Compact encoding of a 2-phase width-3 row pair `(r0, r1) ∈ Fin 8 × Fin 8` as `r0 * 8 + r1`. -/
abbrev RowPair := Fin 64

def rp0 (r : RowPair) : Nat := r.val / 8
def rp1 (r : RowPair) : Nat := r.val % 8
def isOsc (r : RowPair) : Bool := rp0 r != rp1 r

/-- Exact 1-row Conway's Life transition check for width-3 strips (dead exterior cols `<0` and `≥3`). -/
def w3Step (p c n : RowPair) : Bool :=
  (updateRowBits (rp0 p <<< 2) (rp0 c <<< 2) (rp0 n <<< 2) == (rp1 c <<< 2)) &&
  (updateRowBits (rp1 p <<< 2) (rp1 c <<< 2) (rp1 n <<< 2) == (rp0 c <<< 2))

def upperCloses (p c : RowPair) : Bool := w3Step p c ⟨0, by decide⟩ && w3Step c ⟨0, by decide⟩ ⟨0, by decide⟩
def lowerCloses (c n : RowPair) : Bool := w3Step ⟨0, by decide⟩ c n && w3Step ⟨0, by decide⟩ ⟨0, by decide⟩ c

/-- Exact 236-state forward-reachable bitset as 64 row masks (`fwdRows[p]` bit `c`). -/
private def fwdRows : Array Nat := #[35887507618889599, 0, 1657325487506098305, 0, 0, 0, 0, 0, 0, 14033823455876792832, 549764235360, 1073741824, 0, 281474976710656, 0, 0, 1373598436145791105, 1585549643322753024, 18612636316877313, 268435456, 1585268168362819584, 0, 562949953421312, 1099511693312, 0, 2251799813685248, 34359738368, 50668505083671, 0, 0, 0, 0, 0, 0, 549764235304, 0, 10979882100031096320, 16777216, 2251799813685248, 0, 0, 64, 0, 0, 8, 17076783736613113344, 0, 0, 0, 0, 16384, 0, 1073741824, 0, 32779143166232343, 0, 0, 0, 36, 0, 0, 0, 0, 0]

def isFwd (p c : RowPair) : Bool := ((fwdRows[p.val]?.getD 0) / (2 ^ c.val)) % 2 == 1
def isBwd (p c : RowPair) : Bool := ((fwdRows[c.val]?.getD 0) / (2 ^ p.val)) % 2 == 1
def isLive (p c : RowPair) : Bool := isFwd p c && isBwd p c

/-- The COMPLETE 6-triple oscillating component (the two phases of the Blinker) ranked in `{0, 1, 2}`! -/
def oscRank (a b c : RowPair) : Option Nat :=
  match a.val, b.val, c.val with
  | 0,  2,  58 => some 0
  | 0,  16, 23 => some 0
  | 2,  58, 2  => some 1
  | 16, 23, 16 => some 1
  | 23, 16, 0  => some 2
  | 58, 2,  0  => some 2
  | _,  _,  _  => none

private def fwdList : List (RowPair × RowPair) :=
  (List.finRange 64).flatMap fun p => ((List.finRange 64).filter fun c => isFwd p c).map fun c => (p, c)

private def liveList : List (RowPair × RowPair) :=
  (List.finRange 64).flatMap fun p => ((List.finRange 64).filter fun c => isLive p c).map fun c => (p, c)

private def fastOut3 (a b c : Nat) : Nat :=
  let a0 := a % 2; let a1 := (a / 2) % 2; let a2 := a / 4
  let b0 := b % 2; let b1 := (b / 2) % 2; let b2 := b / 4
  let c0 := c % 2; let c1 := (c / 2) % 2; let c2 := c / 4
  let sm1 := a0 + b0 + c0
  let s0  := a0 + a1 + b1 + c0 + c1
  let s1  := a0 + a1 + a2 + b0 + b2 + c0 + c1 + c2
  let s2  := a1 + a2 + b1 + c1 + c2
  let s3  := a2 + b2 + c2
  (if sm1 == 3 then 2 else 0) +
  (if s0 == 3 || (b0 == 1 && s0 == 2) then 4 else 0) +
  (if s1 == 3 || (b1 == 1 && s1 == 2) then 8 else 0) +
  (if s2 == 3 || (b2 == 1 && s2 == 2) then 16 else 0) +
  (if s3 == 3 then 32 else 0)

private def fastW3Step (p c n : RowPair) : Bool :=
  (fastOut3 (rp0 p) (rp0 c) (rp0 n) == rp1 c * 4) &&
  (fastOut3 (rp1 p) (rp1 c) (rp1 n) == rp0 c * 4)

private def fastUpperCloses (p c : RowPair) : Bool :=
  fastW3Step p c ⟨0, by decide⟩ && fastW3Step c ⟨0, by decide⟩ ⟨0, by decide⟩

private def fastLowerCloses (c n : RowPair) : Bool :=
  fastW3Step ⟨0, by decide⟩ c n && fastW3Step ⟨0, by decide⟩ ⟨0, by decide⟩ c

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem updateRowBits_eq_fastOut3 :
    ∀ a b c : Fin 8, updateRowBits (a.val <<< 2) (b.val <<< 2) (c.val <<< 2) = fastOut3 a.val b.val c.val := by
  decide +kernel

private theorem w3Step_eq_fast (p c n : RowPair) : w3Step p c n = fastW3Step p c n := by
  have hp0 : rp0 p < 8 := by unfold rp0; omega
  have hc0 : rp0 c < 8 := by unfold rp0; omega
  have hn0 : rp0 n < 8 := by unfold rp0; omega
  have hp1 : rp1 p < 8 := by unfold rp1; omega
  have hc1 : rp1 c < 8 := by unfold rp1; omega
  have hn1 : rp1 n < 8 := by unfold rp1; omega
  unfold w3Step fastW3Step
  rw [updateRowBits_eq_fastOut3 ⟨rp0 p, hp0⟩ ⟨rp0 c, hc0⟩ ⟨rp0 n, hn0⟩,
      updateRowBits_eq_fastOut3 ⟨rp1 p, hp1⟩ ⟨rp1 c, hc1⟩ ⟨rp1 n, hn1⟩]
  simp only [Nat.shiftLeft_eq]

private theorem upperCloses_eq_fast (p c : RowPair) : upperCloses p c = fastUpperCloses p c := by
  simp only [upperCloses, fastUpperCloses, w3Step_eq_fast]

private theorem lowerCloses_eq_fast (c n : RowPair) : lowerCloses c n = fastLowerCloses c n := by
  simp only [lowerCloses, fastLowerCloses, w3Step_eq_fast]

private theorem fastOut3_symm (a b c : Nat) : fastOut3 a b c = fastOut3 c b a := by
  unfold fastOut3
  have h1 : a % 2 + b % 2 + c % 2 = c % 2 + b % 2 + a % 2 := by omega
  have h2 : a % 2 + a / 2 % 2 + b / 2 % 2 + c % 2 + c / 2 % 2 =
            c % 2 + c / 2 % 2 + b / 2 % 2 + a % 2 + a / 2 % 2 := by omega
  have h3 : a % 2 + a / 2 % 2 + a / 4 + b % 2 + b / 4 + c % 2 + c / 2 % 2 + c / 4 =
            c % 2 + c / 2 % 2 + c / 4 + b % 2 + b / 4 + a % 2 + a / 2 % 2 + a / 4 := by omega
  have h4 : a / 2 % 2 + a / 4 + b / 2 % 2 + c / 2 % 2 + c / 4 =
            c / 2 % 2 + c / 4 + b / 2 % 2 + a / 2 % 2 + a / 4 := by omega
  have h5 : a / 4 + b / 4 + c / 4 = c / 4 + b / 4 + a / 4 := by omega
  simp only [h1, h2, h3, h4, h5]

private theorem w3Step_symm (p c n : RowPair) : w3Step p c n = w3Step n c p := by
  rw [w3Step_eq_fast, w3Step_eq_fast]
  unfold fastW3Step
  rw [fastOut3_symm (rp0 p), fastOut3_symm (rp1 p)]

private theorem isFwd_zero : isFwd ⟨0, by decide⟩ ⟨0, by decide⟩ = true := by decide

set_option maxRecDepth 120000 in
set_option maxHeartbeats 12000000 in
private theorem isFwd_closed_list :
    fwdList.all (fun (p, c) => (List.finRange 64).all fun n => !fastW3Step p c n || isFwd c n) = true := by
  decide +kernel

private theorem isFwd_closed (p c n : RowPair) (hf : isFwd p c = true) (hs : w3Step p c n = true) :
    isFwd c n = true := by
  have hmem : (p, c) ∈ fwdList := by
    simp only [fwdList, List.mem_flatMap, List.mem_map, List.mem_filter, mem_finRange, true_and]
    exact ⟨p, c, hf, rfl⟩
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp isFwd_closed_list (p, c) hmem) n (mem_finRange n)
  rw [w3Step_eq_fast] at hs
  simpa [hs] using h1

private theorem isBwd_closed (p c n : RowPair) (hb : isBwd c n = true) (hs : w3Step p c n = true) :
    isBwd p c = true := by
  rw [w3Step_symm] at hs
  exact isFwd_closed n c p hb hs

set_option maxRecDepth 120000 in
set_option maxHeartbeats 12000000 in
private theorem osc_seed_list :
    liveList.all (fun (a, b) => (List.finRange 64).all fun c =>
      !(isLive b c && isOsc b && fastW3Step a b c) || (oscRank a b c).isSome) = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 12000000 in
private theorem osc_step_list :
    liveList.all (fun (a, b) => (List.finRange 64).all fun c =>
      if !(isLive b c && fastW3Step a b c) then true
      else (List.finRange 64).all fun d =>
        if !(isLive c d && fastW3Step b c d && !(fastUpperCloses a b && fastLowerCloses c d)) then true
        else
          let okFwd := match oscRank a b c with
            | none => true
            | some r => match oscRank b c d with | some r' => decide (r < r') | none => false
          let okBwd := match oscRank b c d with
            | none => true
            | some r' => match oscRank a b c with | some r => decide (r < r') | none => false
          okFwd && okBwd) = true := by
  decide +kernel

private theorem oscRank_le_two (a b c : RowPair) (r : Nat) (hr : oscRank a b c = some r) : r ≤ 2 := by
  unfold oscRank at hr
  split at hr <;> cases hr <;> omega

private theorem osc_seed (a b c : RowPair)
    (h1 : isLive a b = true) (h2 : isLive b c = true)
    (hs : w3Step a b c = true) (ho : isOsc b = true) :
    ∃ r, oscRank a b c = some r := by
  have hmem : (a, b) ∈ liveList := by
    simp only [liveList, List.mem_flatMap, List.mem_map, List.mem_filter, mem_finRange, true_and]
    exact ⟨a, b, h1, rfl⟩
  have hres := List.all_eq_true.mp (List.all_eq_true.mp osc_seed_list (a, b) hmem) c (mem_finRange c)
  rw [w3Step_eq_fast] at hs
  have his : (oscRank a b c).isSome = true := by simpa [h2, hs, ho] using hres
  cases h : oscRank a b c with
  | none => simp [h] at his
  | some r => exact ⟨r, rfl⟩

private theorem osc_step_fwd (a b c d : RowPair) (r : Nat)
    (h1 : isLive a b = true) (h2 : isLive b c = true) (h3 : isLive c d = true)
    (hs1 : w3Step a b c = true) (hs2 : w3Step b c d = true)
    (hnd : ¬ (upperCloses a b = true ∧ lowerCloses c d = true))
    (hr : oscRank a b c = some r) :
    ∃ r', oscRank b c d = some r' ∧ r < r' := by
  have hmem : (a, b) ∈ liveList := by
    simp only [liveList, List.mem_flatMap, List.mem_map, List.mem_filter, mem_finRange, true_and]
    exact ⟨a, b, h1, rfl⟩
  rw [w3Step_eq_fast] at hs1 hs2
  rw [upperCloses_eq_fast, lowerCloses_eq_fast] at hnd
  have hres := List.all_eq_true.mp (List.all_eq_true.mp osc_step_list (a, b) hmem) c (mem_finRange c)
  rw [if_neg (by simp [h2, hs1])] at hres
  have hres2 := List.all_eq_true.mp hres d (mem_finRange d)
  have hndB : (fastUpperCloses a b && fastLowerCloses c d) = false := by
    cases hu : fastUpperCloses a b <;> cases hl : fastLowerCloses c d <;> simp_all
  rw [if_neg (by simp [h3, hs2, hndB])] at hres2
  have hboth := (Bool.and_eq_true _ _).mp hres2 |>.1
  rw [hr] at hboth
  cases hnext : oscRank b c d with
  | none => simp [hnext] at hboth
  | some r' => simp [hnext] at hboth; exact ⟨r', rfl, hboth⟩

private theorem osc_step_bwd (a b c d : RowPair) (r' : Nat)
    (h1 : isLive a b = true) (h2 : isLive b c = true) (h3 : isLive c d = true)
    (hs1 : w3Step a b c = true) (hs2 : w3Step b c d = true)
    (hnd : ¬ (upperCloses a b = true ∧ lowerCloses c d = true))
    (hr' : oscRank b c d = some r') :
    ∃ r, oscRank a b c = some r ∧ r < r' := by
  have hmem : (a, b) ∈ liveList := by
    simp only [liveList, List.mem_flatMap, List.mem_map, List.mem_filter, mem_finRange, true_and]
    exact ⟨a, b, h1, rfl⟩
  rw [w3Step_eq_fast] at hs1 hs2
  rw [upperCloses_eq_fast, lowerCloses_eq_fast] at hnd
  have hres := List.all_eq_true.mp (List.all_eq_true.mp osc_step_list (a, b) hmem) c (mem_finRange c)
  rw [if_neg (by simp [h2, hs1])] at hres
  have hres2 := List.all_eq_true.mp hres d (mem_finRange d)
  have hndB : (fastUpperCloses a b && fastLowerCloses c d) = false := by
    cases hu : fastUpperCloses a b <;> cases hl : fastLowerCloses c d <;> simp_all
  rw [if_neg (by simp [h3, hs2, hndB])] at hres2
  have hboth := (Bool.and_eq_true _ _).mp hres2 |>.2
  rw [hr'] at hboth
  cases hprev : oscRank a b c with
  | none => simp [hprev] at hboth
  | some r => simp [hprev] at hboth; exact ⟨r, rfl, hboth⟩

/-! ### Connecting a 2D Configuration `X` to its `RowPair` Sequence -/

private def packRow3 (X : Config) (y : Int) : Nat :=
  (if X (0, y) then 1 else 0) + (if X (1, y) then 2 else 0) + (if X (2, y) then 4 else 0)

private theorem packRow3_lt (X : Config) (y : Int) : packRow3 X y < 8 := by
  unfold packRow3; split <;> split <;> split <;> omega

private theorem readBits_packRow3 (X : Config) (H : Nat) (hS : InStrip3 X H) (p : Point) :
    X p = readBits (packRow3 X p.2 <<< 2) (p.1 + 2) := by
  by_cases h0 : p.1 = 0
  · have hp : p = (0, p.2) := Prod.ext h0 rfl
    rw [hp]; unfold packRow3 readBits; simp only [show (0 : Int) + 2 = 2 by decide, Int.le_refl, if_true]
    cases X (0, p.2) <;> cases X (1, p.2) <;> cases X (2, p.2) <;> decide
  · by_cases h1 : p.1 = 1
    · have hp : p = (1, p.2) := Prod.ext h1 rfl
      rw [hp]; unfold packRow3 readBits; simp only [show (1 : Int) + 2 = 3 by decide, show (0 : Int) ≤ 3 by decide, if_true]
      cases X (0, p.2) <;> cases X (1, p.2) <;> cases X (2, p.2) <;> decide
    · by_cases h2 : p.1 = 2
      · have hp : p = (2, p.2) := Prod.ext h2 rfl
        rw [hp]; unfold packRow3 readBits; simp only [show (2 : Int) + 2 = 4 by decide, show (0 : Int) ≤ 4 by decide, if_true]
        cases X (0, p.2) <;> cases X (1, p.2) <;> cases X (2, p.2) <;> decide
      · have hXfalse : X p = false := by
          cases hx : X p with
          | false => rfl
          | true => have := hS p hx; omega
        rw [hXfalse]
        by_cases hneg : 0 ≤ p.1 + 2
        · unfold readBits; rw [if_pos hneg]
          by_cases hlt2 : (p.1 + 2).toNat < 2
          · simp [Nat.testBit_shiftLeft, show ¬ 2 ≤ (p.1 + 2).toNat by omega]
          · have hge5 : 5 ≤ (p.1 + 2).toNat := by omega
            have hlt32 : packRow3 X p.2 <<< 2 < 2 ^ 5 := by
              have := packRow3_lt X p.2; simp [Nat.shiftLeft_eq]; omega
            have hpow : 2 ^ 5 ≤ 2 ^ (p.1 + 2).toNat := Nat.pow_le_pow_right (by decide) hge5
            exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt32 hpow)).symm
        · simp [readBits, hneg]

private def rowPairOf (X : Config) (y : Int) : RowPair :=
  ⟨packRow3 X y * 8 + packRow3 (step life X) y, by
    have h0 := packRow3_lt X y; have h1 := packRow3_lt (step life X) y; omega⟩

private theorem rp0_rowPairOf (X : Config) (y : Int) : rp0 (rowPairOf X y) = packRow3 X y := by
  unfold rp0 rowPairOf; dsimp only; have h1 := packRow3_lt (step life X) y; omega

private theorem rp1_rowPairOf (X : Config) (y : Int) : rp1 (rowPairOf X y) = packRow3 (step life X) y := by
  unfold rp1 rowPairOf; dsimp only; have h1 := packRow3_lt (step life X) y; omega

private theorem rowPairOf_zero_out (X : Config) (H : Nat)
    (hS0 : InStrip3 X H) (hS1 : InStrip3 (step life X) H) (y : Int) (hout : y < 0 ∨ (H : Int) ≤ y) :
    rowPairOf X y = ⟨0, by decide⟩ := by
  have hz (C : Config) (hS : InStrip3 C H) : packRow3 C y = 0 := by
    have hdead (x : Int) : C (x, y) = false := by
      cases h : C (x, y) with
      | false => rfl
      | true => have := hS (x, y) h; omega
    simp [packRow3, hdead 0, hdead 1, hdead 2]
  apply Fin.ext
  simp [rowPairOf, hz X hS0, hz (step life X) hS1]

private theorem filter_count_map_w3 (f : α → Bool) (xs : List α) :
    (xs.filter f).length = ((xs.map f).filter id).length := by
  induction xs with | nil => rfl | cons a rest ih => cases b : f a <;> simp [b, ih]

private theorem step_row_bits_eq (A B : Config) (H : Nat) (hSA : InStrip3 A H) (hSB : InStrip3 B H)
    (hstep : step life A = B) (y : Int) :
    updateRowBits (packRow3 A (y - 1) <<< 2) (packRow3 A y <<< 2) (packRow3 A (y + 1) <<< 2) =
      (packRow3 B y <<< 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have haz : (packRow3 A (y - 1) <<< 2).testBit 0 = false := by simp [Nat.testBit_shiftLeft]
  have hbz : (packRow3 A y <<< 2).testBit 0 = false := by simp [Nat.testBit_shiftLeft]
  have hcz : (packRow3 A (y + 1) <<< 2).testBit 0 = false := by simp [Nat.testBit_shiftLeft]
  rw [← readBits_nat, readBits_update _ _ _ _ haz hbz hcz]
  have hpt : B ((i : Int) - 2, y) = readBits (packRow3 B y <<< 2) i := by
    have := readBits_packRow3 B H hSB ((i : Int) - 2, y)
    have hidx : (i : Int) - 2 + 2 = i := by omega
    simpa [hidx] using this
  rw [← readBits_nat, ← hpt, ← hstep]
  unfold step neighborCount
  rw [filter_count_map_w3 (fun d => A (add ((i : Int) - 2, y) d)) moore]
  have hr (dx dy : Int) : A ((i : Int) - 2 + dx, y + dy) = readBits (packRow3 A (y + dy) <<< 2) ((i : Int) + dx) := by
    have := readBits_packRow3 A H hSA ((i : Int) - 2 + dx, y + dy)
    have hidx : (i : Int) - 2 + dx + 2 = (i : Int) + dx := by omega
    simpa [hidx] using this
  have hcenter := hr 0 0
  simp only [Int.add_zero] at hcenter
  simp only [moore, List.map_cons, List.map_nil, add, hcenter]
  have h1 := hr (-1) (-1); have h2 := hr 0 (-1); have h3 := hr 1 (-1)
  have h4 := hr (-1) 0;    have h5 := hr 1 0
  have h6 := hr (-1) 1;    have h7 := hr 0 1;    have h8 := hr 1 1
  simp only [Int.add_zero, Int.sub_eq_add_neg] at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
  rw [h1, h2, h3, h4, h5, h6, h7, h8]

private theorem rowPairOf_step (X : Config) (H : Nat)
    (hRet : returns life 2 (0, 0) X) (hS0 : InStrip3 X H) (hS1 : InStrip3 (step life X) H) (y : Int) :
    w3Step (rowPairOf X (y - 1)) (rowPairOf X y) (rowPairOf X (y + 1)) = true := by
  have h2 : step life (step life X) = X := by
    have hsh : shift (0, 0) X = X := by funext p; cases p; simp [shift, sub]
    simpa [returns, evolve, hsh] using hRet
  unfold w3Step
  simp only [rp0_rowPairOf, rp1_rowPairOf]
  rw [step_row_bits_eq X (step life X) H hS0 hS1 rfl y,
      step_row_bits_eq (step life X) X H hS1 hS0 h2 y]
  simp

private theorem cut_step_eq (A B : Config) (H : Nat) (hSA : InStrip3 A H) (hSB : InStrip3 B H)
    (hstep : step life A = B) (cut : Int)
    (h1 : updateRowBits (packRow3 A (cut - 2) <<< 2) (packRow3 A (cut - 1) <<< 2) 0 = (packRow3 B (cut - 1) <<< 2))
    (h2 : updateRowBits (packRow3 A (cut - 1) <<< 2) 0 0 = 0) :
    step life (cutUpper cut A) = cutUpper cut B := by
  funext p
  by_cases hbelow : p.2 < cut - 1
  · have hag : agreeWithin 1 p (cutUpper cut A) A := by
      intro q hq; unfold cutUpper; rw [if_pos (by omega)]
    rw [step_local life hag, hstep]; unfold cutUpper; rw [if_pos (by omega)]
  · by_cases hgt : cut < p.2
    · have hag : agreeWithin 1 p (cutUpper cut A) emptyConfig := by
        intro q hq; unfold cutUpper emptyConfig; rw [if_neg (by omega)]
      rw [step_local life hag, step_empty life (by decide)]; unfold cutUpper emptyConfig; rw [if_neg (by omega)]
    · -- `p.2 = cut - 1` or `p.2 = cut`!
      have hrowRead (r : Int) (x : Int) :
          cutUpper cut A (x, r) = readBits (if r < cut then packRow3 A r <<< 2 else 0) (x + 2) := by
        unfold cutUpper
        by_cases hlt : r < cut
        · rw [if_pos hlt, if_pos hlt]; exact readBits_packRow3 A H hSA (x, r)
        · rw [if_neg hlt, if_neg hlt, readBits_zero]
      have hzeroBit (r : Int) : (if r < cut then packRow3 A r <<< 2 else 0).testBit 0 = false := by
        split <;> simp [Nat.testBit_shiftLeft]
      have heval : step life (cutUpper cut A) p =
          readBits (updateRowBits
            (if p.2 - 1 < cut then packRow3 A (p.2 - 1) <<< 2 else 0)
            (if p.2 < cut then packRow3 A p.2 <<< 2 else 0)
            (if p.2 + 1 < cut then packRow3 A (p.2 + 1) <<< 2 else 0)) (p.1 + 2) := by
        rw [readBits_update _ _ _ _ (hzeroBit _) (hzeroBit _) (hzeroBit _)]
        unfold step neighborCount
        rw [filter_count_map_w3]
        simp only [moore, List.map_cons, List.map_nil, add, hrowRead,
          Int.add_zero, Int.zero_add, Int.sub_eq_add_neg, Int.add_assoc, Int.add_comm, Int.add_left_comm]
      rw [heval]
      have hcases : p.2 = cut - 1 ∨ p.2 = cut := by omega
      rcases hcases with heq | heq
      · have hp : p = (p.1, cut - 1) := Prod.ext rfl heq
        rw [heq, if_pos (by omega), if_pos (by omega), if_neg (by omega), show cut - 1 - 1 = cut - 2 by omega, h1]
        unfold cutUpper; rw [if_pos (by omega)]
        simpa [← hp] using (readBits_packRow3 B H hSB (p.1, cut - 1)).symm
      · rw [heq, if_pos (by omega), if_neg (by omega), if_neg (by omega), h2, readBits_zero]
        unfold cutUpper; rw [if_neg (by omega)]

private theorem cutLower_step_eq (A B : Config) (H : Nat) (hSA : InStrip3 A H) (hSB : InStrip3 B H)
    (hstep : step life A = B) (cut : Int)
    (h1 : updateRowBits 0 (packRow3 A cut <<< 2) (packRow3 A (cut + 1) <<< 2) = (packRow3 B cut <<< 2))
    (h2 : updateRowBits 0 0 (packRow3 A cut <<< 2) = 0) :
    step life (cutLower cut A) = cutLower cut B := by
  funext p
  by_cases habove : cut + 1 ≤ p.2
  · have hag : agreeWithin 1 p (cutLower cut A) A := by
      intro q hq; unfold cutLower; rw [if_pos (by omega)]
    rw [step_local life hag, hstep]; unfold cutLower; rw [if_pos (by omega)]
  · by_cases hlt : p.2 < cut - 1
    · have hag : agreeWithin 1 p (cutLower cut A) emptyConfig := by
        intro q hq; unfold cutLower emptyConfig; rw [if_neg (by omega)]
      rw [step_local life hag, step_empty life (by decide)]; unfold cutLower emptyConfig; rw [if_neg (by omega)]
    · have hrowRead (r : Int) (x : Int) :
          cutLower cut A (x, r) = readBits (if cut ≤ r then packRow3 A r <<< 2 else 0) (x + 2) := by
        unfold cutLower
        by_cases hge : cut ≤ r
        · rw [if_pos hge, if_pos hge]; exact readBits_packRow3 A H hSA (x, r)
        · rw [if_neg hge, if_neg hge, readBits_zero]
      have hzeroBit (r : Int) : (if cut ≤ r then packRow3 A r <<< 2 else 0).testBit 0 = false := by
        split <;> simp [Nat.testBit_shiftLeft]
      have heval : step life (cutLower cut A) p =
          readBits (updateRowBits
            (if cut ≤ p.2 - 1 then packRow3 A (p.2 - 1) <<< 2 else 0)
            (if cut ≤ p.2 then packRow3 A p.2 <<< 2 else 0)
            (if cut ≤ p.2 + 1 then packRow3 A (p.2 + 1) <<< 2 else 0)) (p.1 + 2) := by
        rw [readBits_update _ _ _ _ (hzeroBit _) (hzeroBit _) (hzeroBit _)]
        unfold step neighborCount
        rw [filter_count_map_w3]
        simp only [moore, List.map_cons, List.map_nil, add, hrowRead,
          Int.add_zero, Int.zero_add, Int.sub_eq_add_neg, Int.add_assoc, Int.add_comm, Int.add_left_comm]
      rw [heval]
      have hcases : p.2 = cut - 1 ∨ p.2 = cut := by omega
      rcases hcases with heq | heq
      · rw [heq, if_neg (by omega), if_neg (by omega), if_pos (by omega), show cut - 1 + 1 = cut by omega, h2, readBits_zero]
        unfold cutLower; rw [if_neg (by omega)]
      · have hp : p = (p.1, cut) := Prod.ext rfl heq
        rw [heq, if_neg (by omega), if_pos (by omega), if_pos (by omega), h1]
        unfold cutLower; rw [if_pos (by omega)]
        simpa [← hp] using (readBits_packRow3 B H hSB (p.1, cut)).symm

private theorem upperCloses_sound (X : Config) (H : Nat)
    (hRet : returns life 2 (0, 0) X) (hS0 : InStrip3 X H) (hS1 : InStrip3 (step life X) H) (cut : Int)
    (hu : upperCloses (rowPairOf X (cut - 2)) (rowPairOf X (cut - 1)) = true) :
    returns life 2 (0, 0) (cutUpper cut X) := by
  have h2 : step life (step life X) = X := by
    have hsh : shift (0, 0) X = X := by funext p; cases p; simp [shift, sub]
    simpa [returns, evolve, hsh] using hRet
  simp only [upperCloses, w3Step, Bool.and_eq_true, beq_iff_eq] at hu
  simp only [rp0_rowPairOf, rp1_rowPairOf] at hu
  have hz0 : rp0 ⟨0, by decide⟩ = 0 := rfl
  have hz1 : rp1 ⟨0, by decide⟩ = 0 := rfl
  simp only [hz0, hz1, Nat.zero_shiftLeft] at hu
  rcases hu with ⟨⟨h10, h11⟩, ⟨h20, h21⟩⟩
  have hs1 := cut_step_eq X (step life X) H hS0 hS1 rfl cut h10 h20
  have hs2 := cut_step_eq (step life X) X H hS1 hS0 h2 cut h11 h21
  change step life (step life (cutUpper cut X)) = shift (0, 0) (cutUpper cut X)
  rw [hs1, hs2]
  funext p; cases p; simp [shift, sub]

private theorem lowerCloses_sound (X : Config) (H : Nat)
    (hRet : returns life 2 (0, 0) X) (hS0 : InStrip3 X H) (hS1 : InStrip3 (step life X) H) (cut : Int)
    (hl : lowerCloses (rowPairOf X cut) (rowPairOf X (cut + 1)) = true) :
    returns life 2 (0, 0) (cutLower cut X) := by
  have h2 : step life (step life X) = X := by
    have hsh : shift (0, 0) X = X := by funext p; cases p; simp [shift, sub]
    simpa [returns, evolve, hsh] using hRet
  simp only [lowerCloses, w3Step, Bool.and_eq_true, beq_iff_eq] at hl
  simp only [rp0_rowPairOf, rp1_rowPairOf] at hl
  have hz0 : rp0 ⟨0, by decide⟩ = 0 := rfl
  have hz1 : rp1 ⟨0, by decide⟩ = 0 := rfl
  simp only [hz0, hz1, Nat.zero_shiftLeft] at hl
  rcases hl with ⟨⟨h10, h11⟩, ⟨h20, h21⟩⟩
  have hs1 := cutLower_step_eq X (step life X) H hS0 hS1 rfl cut h10 h20
  have hs2 := cutLower_step_eq (step life X) X H hS1 hS0 h2 cut h11 h21
  change step life (step life (cutLower cut X)) = shift (0, 0) (cutLower cut X)
  rw [hs1, hs2]
  funext p; cases p; simp [shift, sub]

set_option maxHeartbeats 800000 in
/-- **Formal Width-3 Conway's Life Obstruction / Impossibility Theorem**:
    EVERY finite, vertically-indivisible, genuinely period-2 (`T²(X) = X ∧ T(X) ≠ X`)
    oscillator supported in a width-3 vertical strip (`0 ≤ x < 3`) of Conway's Life has
    **bounded height `H ≤ 3`** (NO infinite family exists—in sharp contrast to HighLife at
    the exact same width `W = 3` and Conway's Life at width `W = 4`!). -/
theorem life_width3_oscillator_height_bound (X : Config) (H : Nat)
    (hRet : returns life 2 (0, 0) X)
    (hOsc : step life X ≠ X)
    (hS0 : InStrip3 X H)
    (hS1 : InStrip3 (step life X) H)
    (hIndiv : ∀ cut : Int, 0 < cut → cut < (H : Int) → VerticallyIndivisibleAt life 2 0 X cut) :
    H ≤ 3 := by
  let R (y : Int) : RowPair := rowPairOf X y
  have hstep : ∀ y : Int, w3Step (R (y - 1)) (R y) (R (y + 1)) = true := rowPairOf_step X H hRet hS0 hS1
  have hzero : ∀ y : Int, y < 0 ∨ (H : Int) ≤ y → R y = ⟨0, by decide⟩ := rowPairOf_zero_out X H hS0 hS1
  -- 1. Forward induction from `y = -1`: `isFwd (R (y-1)) (R y) = true` for all `y ≥ -1`
  have hfwd : ∀ k : Nat, isFwd (R ((k : Int) - 2)) (R ((k : Int) - 1)) = true := by
    intro k
    induction k with
    | zero =>
      have h02 : ((0 : Nat) : Int) - 2 = -2 := by decide
      have h01 : ((0 : Nat) : Int) - 1 = -1 := by decide
      rw [h02, h01, hzero (-2) (Or.inl (by omega)), hzero (-1) (Or.inl (by omega))]
      exact isFwd_zero
    | succ k ih =>
      have hs := hstep ((k : Int) - 1)
      have heq1 : ((k + 1 : Nat) : Int) - 2 = (k : Int) - 1 := by omega
      have heq2 : ((k + 1 : Nat) : Int) - 1 = (k : Int) - 1 + 1 := by omega
      have heq3 : (k : Int) - 1 - 1 = (k : Int) - 2 := by omega
      rw [heq1, heq2]; rw [heq3] at hs
      exact isFwd_closed _ _ _ ih hs
  -- 2. Backward induction from `y = H + 1`: `isBwd (R (H - k)) (R (H + 1 - k)) = true` for all `k`
  have hbwd : ∀ k : Nat, isBwd (R ((H : Int) - (k : Int))) (R ((H : Int) + 1 - (k : Int))) = true := by
    intro k
    induction k with
    | zero =>
      have h1 : (H : Int) - ((0 : Nat) : Int) = (H : Int) := by omega
      have h2 : (H : Int) + 1 - ((0 : Nat) : Int) = (H : Int) + 1 := by omega
      rw [h1, h2, hzero (H : Int) (Or.inr (by omega)), hzero ((H : Int) + 1) (Or.inr (by omega))]
      exact (by decide : isBwd ⟨0, by decide⟩ ⟨0, by decide⟩ = true)
    | succ k ih =>
      have hs := hstep ((H : Int) - (k : Int))
      have heq1 : (H : Int) - ((k + 1 : Nat) : Int) = (H : Int) - (k : Int) - 1 := by omega
      have heq2 : (H : Int) + 1 - ((k + 1 : Nat) : Int) = (H : Int) - (k : Int) := by omega
      have heq3 : (H : Int) - (k : Int) + 1 = (H : Int) + 1 - (k : Int) := by omega
      rw [heq1, heq2]; rw [heq3] at hs
      exact isBwd_closed _ _ _ ih hs
  have hlive (y : Int) (hy1 : 0 ≤ y) (hy2 : y ≤ (H : Int)) : isLive (R (y - 1)) (R y) = true := by
    unfold isLive
    have hf := hfwd (y + 1).toNat
    have h1 : ((y + 1).toNat : Int) - 2 = y - 1 := by omega
    have h2 : ((y + 1).toNat : Int) - 1 = y := by omega
    rw [h1, h2] at hf
    have hb := hbwd ((H : Int) + 1 - y).toNat
    have h3 : (H : Int) - (((H : Int) + 1 - y).toNat : Int) = y - 1 := by omega
    have h4 : (H : Int) + 1 - (((H : Int) + 1 - y).toNat : Int) = y := by omega
    rw [h3, h4] at hb
    simp [hf, hb]
  -- 3. Non-decoupledness for every interior cut `0 < cut < H`
  have hnd (cut : Int) (h1 : 0 < cut) (h2 : cut < (H : Int)) :
      ¬ (upperCloses (R (cut - 2)) (R (cut - 1)) = true ∧ lowerCloses (R cut) (R (cut + 1)) = true) := by
    rintro ⟨hu, hl⟩
    exact hIndiv cut h1 h2 ⟨upperCloses_sound X H hRet hS0 hS1 cut hu, lowerCloses_sound X H hRet hS0 hS1 cut hl⟩
  -- 4. Find an oscillating row `y0 ∈ [0, H)` from `step life X ≠ X`!
  have hoscRow : ∃ y0 : Nat, y0 < H ∧ isOsc (R (y0 : Int)) = true := by
    apply Classical.byContradiction
    intro hall
    apply hOsc
    funext p
    by_cases hin : 0 ≤ p.2 ∧ p.2 < (H : Int)
    · have hnotOsc : isOsc (R p.2) = false := by
        cases ho : isOsc (R p.2) with
        | false => rfl
        | true =>
          have : p.2 = ((p.2.toNat : Nat) : Int) := by omega
          exact absurd ⟨p.2.toNat, by omega, by rwa [← this]⟩ hall
      have hpeq : packRow3 (step life X) p.2 = packRow3 X p.2 := by
        unfold isOsc at hnotOsc
        have := (bne_eq_false_iff_eq.mp hnotOsc).symm
        simpa [R, rp0_rowPairOf, rp1_rowPairOf] using this
      rw [readBits_packRow3 (step life X) H hS1 p, readBits_packRow3 X H hS0 p, hpeq]
    · have h0 : X p = false := by
        cases h : X p with | false => rfl | true => have := hS0 p h; omega
      have h1 : step life X p = false := by
        cases h : step life X p with | false => rfl | true => have := hS1 p h; omega
      rw [h0, h1]
  rcases hoscRow with ⟨y0, hy0, hosc0⟩
  -- 5. Seed triple at `y0` has `oscRank`, and stepping forward/backward covers ALL `y ∈ [0, H)` strictly!
  have hlive_next (z : Int) (hz1 : 0 ≤ z + 1) (hz2 : z + 1 ≤ (H : Int)) :
      isLive (R z) (R (z + 1)) = true := by
    have := hlive (z + 1) hz1 hz2
    rwa [show z + 1 - 1 = z by omega] at this
  obtain ⟨r0, hr0⟩ := osc_seed (R ((y0 : Int) - 1)) (R (y0 : Int)) (R ((y0 : Int) + 1))
    (hlive (y0 : Int) (by omega) (by omega)) (hlive_next (y0 : Int) (by omega) (by omega))
    (hstep (y0 : Int)) hosc0
  have hfwdRank : ∀ d : Nat, y0 + d < H →
      ∃ r, oscRank (R (((y0 + d : Nat) : Int) - 1)) (R ((y0 + d : Nat) : Int)) (R (((y0 + d : Nat) : Int) + 1)) = some r ∧
           r0 + d ≤ r := by
    intro d
    induction d with
    | zero => intro _; exact ⟨r0, by simpa using hr0, by omega⟩
    | succ d ih =>
      intro hd
      obtain ⟨r, hr, hle⟩ := ih (by omega)
      let y : Int := ((y0 + d : Nat) : Int)
      have hs_next : w3Step (R y) (R (y + 1)) (R (y + 2)) = true := by
        have := hstep (y + 1)
        rwa [show y + 1 - 1 = y by omega, show y + 1 + 1 = y + 2 by omega] at this
      have hnd_next : ¬ (upperCloses (R (y - 1)) (R y) = true ∧ lowerCloses (R (y + 1)) (R (y + 2)) = true) := by
        have := hnd (y + 1) (by omega) (by omega)
        rwa [show y + 1 - 2 = y - 1 by omega, show y + 1 - 1 = y by omega, show y + 1 + 1 = y + 2 by omega] at this
      have hl2 : isLive (R (y + 1)) (R (y + 2)) = true := by
        have := hlive_next (y + 1) (by omega) (by omega)
        rwa [show y + 1 + 1 = y + 2 by omega] at this
      have hstep1 := osc_step_fwd (R (y - 1)) (R y) (R (y + 1)) (R (y + 2)) r
        (hlive y (by omega) (by omega)) (hlive_next y (by omega) (by omega)) hl2
        (hstep y) hs_next hnd_next hr
      obtain ⟨r', hr', hlt⟩ := hstep1
      have hy1 : ((y0 + (d + 1) : Nat) : Int) - 1 = y := by dsimp [y]; omega
      have hy2 : ((y0 + (d + 1) : Nat) : Int) = y + 1 := by dsimp [y]; omega
      have hy3 : ((y0 + (d + 1) : Nat) : Int) + 1 = y + 2 := by dsimp [y]; omega
      rw [hy1, hy3, hy2]
      exact ⟨r', hr', by omega⟩
  have hbwdRank : ∀ d : Nat, d ≤ y0 →
      ∃ r, oscRank (R (((y0 - d : Nat) : Int) - 1)) (R ((y0 - d : Nat) : Int)) (R (((y0 - d : Nat) : Int) + 1)) = some r ∧
           r + d ≤ r0 := by
    intro d
    induction d with
    | zero => intro _; exact ⟨r0, by simpa using hr0, by omega⟩
    | succ d ih =>
      intro hd
      obtain ⟨r', hr', hle⟩ := ih (by omega)
      let y : Int := ((y0 - (d + 1) : Nat) : Int)
      have hy1 : ((y0 - d : Nat) : Int) - 1 = y := by dsimp [y]; omega
      have hy2 : ((y0 - d : Nat) : Int) = y + 1 := by dsimp [y]; omega
      have hy3 : ((y0 - d : Nat) : Int) + 1 = y + 2 := by dsimp [y]; omega
      rw [hy1, hy3, hy2] at hr'
      have hs_next : w3Step (R y) (R (y + 1)) (R (y + 2)) = true := by
        have := hstep (y + 1)
        rwa [show y + 1 - 1 = y by omega, show y + 1 + 1 = y + 2 by omega] at this
      have hnd_next : ¬ (upperCloses (R (y - 1)) (R y) = true ∧ lowerCloses (R (y + 1)) (R (y + 2)) = true) := by
        have := hnd (y + 1) (by omega) (by omega)
        rwa [show y + 1 - 2 = y - 1 by omega, show y + 1 - 1 = y by omega, show y + 1 + 1 = y + 2 by omega] at this
      have hl2 : isLive (R (y + 1)) (R (y + 2)) = true := by
        have := hlive_next (y + 1) (by omega) (by omega)
        rwa [show y + 1 + 1 = y + 2 by omega] at this
      have hstep1 := osc_step_bwd (R (y - 1)) (R y) (R (y + 1)) (R (y + 2)) r'
        (hlive y (by omega) (by omega)) (hlive_next y (by omega) (by omega)) hl2
        (hstep y) hs_next hnd_next hr'
      obtain ⟨r, hr, hlt⟩ := hstep1
      exact ⟨r, hr, by omega⟩
  -- Combine `d = y0` backward (`r_top + y0 ≤ r0`) and `d = H - 1 - y0` forward (`r0 + (H - 1 - y0) ≤ r_bot ≤ 2`)!
  obtain ⟨rTop, _, hTop⟩ := hbwdRank y0 (Nat.le_refl y0)
  obtain ⟨rBot, hrBot, hBot⟩ := hfwdRank (H - 1 - y0) (by omega)
  have hle2 := oscRank_le_two _ _ _ rBot hrBot
  omega

end LifeW3Obstruction

end CVLab.SynthRuleSepP2
