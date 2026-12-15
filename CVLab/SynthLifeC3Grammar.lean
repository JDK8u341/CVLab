import CVLab.OpenSlabGrammar

namespace CVLab.SynthLifeC3

/-! # L3: Zero-Prior Inverse-Synthesized Exponentially-Branching Conway's Life c/3 Grammar

Discovered FROM SCRATCH using ONLY Conway's Life (`B3/S23`), target `T³(X) = S_{(-1,0)}(X)`,
and local 2-row 3-phase window bound `W_2row = 5` (ZERO Hickerson components or known ships!).

The synthesized open-slab grammar consists of 4 open slabs (12 phase-indexed `OpenPanel`s):
  - `Pre` (`0,1,2`): height 14, `exit = -2` (top cap)
  - `L0`  (`3,4,5`): height  6, `exit = +2` (short pumping loop — 3× shorter than Hickerson's min 19!)
  - `L1`  (`6,7,8`): height 12, `exit = -2` (counter-drifting pumping loop; `L0 · L1` has ZERO net drift!)
  - `Suf` (`9,10,11`): height 8, `exit = +3` (bottom cap)

Strictly outside Bell Part 3's 63-component `hickerson_p3.json` grammar.
For EVERY binary word `w : List Bool` (interpreting `false ↦ L0`, `true ↦ L1`), we certify in Lean 4:
  1. Exact global evolution `T³(X_w) = S_{(-1,0)}(X_w)` (`synthC3_returns`),
  2. Finite nonempty support & minimal period 3 (`synthC3_spaceship`, `synthC3_least_period`),
  3. Unbounded structural growth (`synthC3_height`) & zero-drift fixed-width subfamily `(L0·L1)^n`
     (`synthC3_alt_zero_drift`),
  4. Exact translation-invariant exponential injectivity (`synthC3_injective`: `2^k` distinct ships!),
  5. Global ALL-ROWS vertical indivisibility (`synthC3_all_rows_indivisible`: EVERY integer row cut
     strictly inside `X_w` refutes `returns life 3 (-1, 0)` on the upper half via the radius-3 collar!),
  6. Nested open-frame substitution (`synthC3_nested_frame`).
-/

abbrev Label := Fin 12

def panel : Label → OpenPanel
  | ⟨0, _⟩  => ⟨-2, 16,  [40, 40, 8, 12, 20, 0, 14, 14, 0, 112, 112, 0, 24]⟩           -- Pre phase 0 (h=14)
  | ⟨1, _⟩  => ⟨-2, 16,  [40, 12, 8, 20, 4, 2, 10, 10, 60, 80, 80, 8, 40]⟩             -- Pre phase 1
  | ⟨2, _⟩  => ⟨-2, 16,  [12, 12, 16, 4, 14, 2, 3, 2, 36, 64, 24, 40, 12]⟩             -- Pre phase 2
  | ⟨3, _⟩  => ⟨2,  224, [0, 1792, 1792, 0, 384]⟩                                       -- L0  phase 0 (h=6)
  | ⟨4, _⟩  => ⟨2,  160, [960, 1280, 1280, 128, 640]⟩                                   -- L0  phase 1
  | ⟨5, _⟩  => ⟨2,  32,  [576, 1024, 384, 640, 192]⟩                                    -- L0  phase 2
  | ⟨6, _⟩  => ⟨-2, 224, [16, 12, 20, 0, 14, 14, 0, 112, 112, 0, 24]⟩                   -- L1  phase 0 (h=12)
  | ⟨7, _⟩  => ⟨-2, 144, [120, 20, 4, 2, 10, 10, 60, 80, 80, 8, 40]⟩                    -- L1  phase 1
  | ⟨8, _⟩  => ⟨-2, 136, [64, 20, 14, 2, 3, 2, 36, 64, 24, 40, 12]⟩                     -- L1  phase 2
  | ⟨9, _⟩  => ⟨3,  224, [0, 1792, 1792, 0, 384, 384, 512]⟩                             -- Suf phase 0 (h=8)
  | ⟨10, _⟩ => ⟨3,  160, [960, 1280, 1280, 128, 384, 640, 256]⟩                         -- Suf phase 1
  | ⟨11, _⟩ => ⟨3,  32,  [576, 1024, 384, 640, 192, 640, 256]⟩                          -- Suf phase 2

def pad : Nat := 8

def advance (s : Label) : Label :=
  ⟨(s.val / 3) * 3 + (s.val % 3 + 1) % 3, by omega⟩

def stepDx (s : Label) : Int := if s.val % 3 == 2 then -1 else 0

def starts (s : Label) : Bool := s.val < 3
def finishes (s : Label) : Bool := 9 ≤ s.val

def edgeBool (a b : Label) : Bool :=
  (a.val < 9) && (3 ≤ b.val) && (a.val % 3 == b.val % 3)

def edge (a b : Label) : Prop := edgeBool a b = true
instance (a b : Label) : Decidable (edge a b) := inferInstanceAs (Decidable (edgeBool a b = true))

private def beforeOpts (s : Label) : List (Option Label) :=
  (if starts s then [none] else []) ++ ((List.finRange 12).filter fun a => edgeBool a s).map some

private def afterOpts (s : Label) : List (Option Label) :=
  (if finishes s then [none] else []) ++ ((List.finRange 12).filter fun b => edgeBool s b).map some

private def allWindows : List (Label × Option Label × Option Label) :=
  (List.finRange 12).flatMap fun s =>
    (beforeOpts s).flatMap fun a => (afterOpts s).map fun b => (s, a, b)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem check_all_windows :
    allWindows.all (fun (s, a, b) => OpenPanel.checkBand .life pad panel advance stepDx a s b) = true := by
  decide +kernel

private theorem exit_range_ok : ∀ s : Label, 1 - (pad : Int) ≤ (panel s).exit ∧ (panel s).exit ≤ (pad : Int) - 1 := by
  decide +kernel

private theorem dx_range_ok : ∀ s : Label, -(pad : Int) ≤ stepDx s := by
  decide +kernel

private theorem same_height_ok : ∀ s : Label, (panel (advance s)).height = (panel s).height := by
  decide +kernel

private theorem advance_edge_ok : ∀ a b : Label, edge a b → edge (advance a) (advance b) := by
  decide +kernel

private theorem seam_shift_ok : ∀ a b : Label, edge a b →
    stepDx a + (panel (advance a)).exit = (panel a).exit + stepDx b := by
  decide +kernel

private theorem caps_advance_ok : ∀ s : Label,
    (starts s = true → starts (advance s) = true) ∧ (finishes s = true → finishes (advance s) = true) := by
  decide +kernel

private theorem phase_cycle_ok : ∀ s : Label, iterFn advance 3 s = s := by
  decide +kernel

private theorem start_totalDx_ok : ∀ s : Label, starts s = true →
    ((List.range 3).map (fun k => stepDx (iterFn advance k s))).sum = -1 := by
  decide +kernel

private theorem mem_beforeOpts (head : Label) (before : Option Label)
    (h : match before with | none => starts head = true | some prev => edge prev head) :
    before ∈ beforeOpts head := by
  cases before with
  | none => simp [beforeOpts, h]
  | some prev => simp [beforeOpts, mem_finRange prev, show edgeBool prev head = true from h]

private theorem mem_afterOpts (head : Label) (after : Option Label)
    (h : match after with | none => finishes head = true | some next => edge head next) :
    after ∈ afterOpts head := by
  cases after with
  | none => simp [afterOpts, h]
  | some next => simp [afterOpts, mem_finRange next, show edgeBool head next = true from h]

/-- Certified `OpenGrammar` for the zero-prior Conway's Life `c/3` branching family `{L0, L1}^*`. -/
def grammar : OpenGrammar Label where
  br := .life
  pad := pad
  padPos := by decide
  period := 3
  totalDx := -1
  panel := panel
  exitRange := exit_range_ok
  advance := advance
  stepDx := stepDx
  dxRange := dx_range_ok
  starts := starts
  finishes := finishes
  edge := edge
  sameHeight := same_height_ok
  advance_edge := advance_edge_ok
  seam_shift := seam_shift_ok
  caps_advance := caps_advance_ok
  phase_cycle := phase_cycle_ok
  start_totalDx := start_totalDx_ok
  window_sound := by
    intro head before after hBefore hAfter
    apply OpenPanel.checkBand_sound .life pad (by decide) panel exit_range_ok advance stepDx dx_range_ok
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
@[simp] theorem grammar_edge (a b : Label) : grammar.edge a b = edge a b := rfl

abbrev preLabel : Label := ⟨0, by decide⟩
abbrev l0Label  : Label := ⟨3, by decide⟩
abbrev l1Label  : Label := ⟨6, by decide⟩
abbrev sufLabel : Label := ⟨9, by decide⟩

/-- Convert a binary choice sequence `w : List Bool` (`false ↦ L0`, `true ↦ L1`) into the loop tail. -/
def loopTail : List Bool → List Label
  | [] => [sufLabel]
  | false :: rest => l0Label :: loopTail rest
  | true  :: rest => l1Label :: loopTail rest

def wordOfBits (w : List Bool) : List Label := preLabel :: loopTail w

def synthC3Config (w : List Bool) (origin : Point) : Config :=
  grammar.alphabet.render origin (wordOfBits w)

theorem loopTail_legal (prev : Label) (hprev : prev = preLabel ∨ prev = l0Label ∨ prev = l1Label)
    (w : List Bool) : grammar.TailLegal prev (loopTail w) := by
  induction w generalizing prev with
  | nil =>
    change edge prev sufLabel ∧ finishes sufLabel = true
    rcases hprev with rfl | rfl | rfl <;> decide
  | cons b rest ih =>
    cases b with
    | false =>
      have he : edge prev l0Label := by rcases hprev with rfl | rfl | rfl <;> decide
      exact ⟨he, ih l0Label (Or.inr (Or.inl rfl))⟩
    | true =>
      have he : edge prev l1Label := by rcases hprev with rfl | rfl | rfl <;> decide
      exact ⟨he, ih l1Label (Or.inr (Or.inr rfl))⟩

theorem wordOfBits_legal (w : List Bool) : grammar.Legal preLabel (loopTail w) :=
  ⟨by decide, loopTail_legal preLabel (Or.inl rfl) w⟩

/-- Every binary word `w ∈ {L0, L1}^*` decodes to a valid Conway's Life `c/3` spaceship! -/
theorem synthC3_returns (w : List Bool) (origin : Point) :
    returns life 3 (-1, 0) (synthC3Config w origin) :=
  grammar.word_returns preLabel (loopTail w) (wordOfBits_legal w) origin

/-! ### Finite Nonempty Support & Minimal Period 3 -/

private theorem row_bound (s : Label) : ((panel s).rows.all fun n => decide (n < 2048)) = true :=
  (by decide +kernel : ∀ s : Label, ((panel s).rows.all fun n => decide (n < 2048)) = true) s

private theorem panel_bits_bound (s : Label) (y : Int) : (panel s).bits pad y < 2 ^ 19 := by
  unfold OpenPanel.bits
  split
  · cases entry : (panel s).rows[y.toNat]? with
    | none => simp
    | some raw =>
      have member := List.mem_of_getElem? entry
      have bound : raw < 2048 := of_decide_eq_true (List.all_eq_true.mp (row_bound s) raw member)
      simp only [Option.getD_some, Nat.shiftLeft_eq, pad]
      change raw * 256 < 524288
      omega
  · decide

theorem panel_living_inside (s : Label) (p : Point) (lit : (panel s).draw pad p = true) :
    inRect (0, 0) 11 (panel s).height p := by
  change (0 : Int) ≤ p.1 ∧ p.1 < 0 + 11 ∧ 0 ≤ p.2 ∧ p.2 < 0 + ((panel s).height : Int)
  by_cases lower : 0 ≤ p.1 + pad
  · have actual : ((panel s).bits pad p.2).testBit (p.1 + pad).toNat = true := by
      simpa only [OpenPanel.draw, readBits, if_pos lower] using lit
    have left : 0 ≤ p.1 := by
      apply Classical.byContradiction
      intro bad
      have zero := (panel s).bits_padding pad p.2 (p.1 + pad).toNat (by unfold pad; omega)
      rw [zero] at actual
      contradiction
    have right : p.1 < 11 := by
      apply Classical.byContradiction
      intro bad
      have power : 2 ^ 19 ≤ 2 ^ (p.1 + pad).toNat := Nat.pow_le_pow_right (by decide) (by unfold pad; omega)
      have bounded := Nat.lt_of_lt_of_le (panel_bits_bound s p.2) power
      rw [Nat.testBit_lt_two_pow bounded] at actual
      contradiction
    have vertical : 0 ≤ p.2 ∧ p.2 < (panel s).height := by
      apply Classical.byContradiction
      intro bad
      rw [(panel s).bits_outside pad p.2 (by omega), Nat.zero_testBit] at actual
      contradiction
    exact ⟨left, right, vertical.1, by simpa only [Int.zero_add] using vertical.2⟩
  · simp [OpenPanel.draw, readBits, lower] at lit

private def panelSites (s : Label) : List Point :=
  (List.finRange (panel s).height).flatMap fun y => (List.finRange 11).map fun x => rectPoint (0, 0) x y

private theorem panelSites_cover (s : Label) (p : Point) (lit : grammar.alphabet.draw s p = true) :
    p ∈ panelSites s := by
  obtain ⟨x, y, rfl⟩ := represented_in_rect (panel_living_inside s p lit)
  exact List.mem_flatMap.mpr ⟨y, mem_finRange y, List.mem_map.mpr ⟨x, mem_finRange x, rfl⟩⟩

def wordCells (origin : Point) : List Label → List Point
  | [] => []
  | a :: xs => ((panelSites a).filter (grammar.alphabet.draw a)).map (add origin) ++
      wordCells (add origin (grammar.alphabet.stride a)) xs

theorem finite_wordCells (word : List Label) (origin : Point) :
    finitePattern (wordCells origin word) = grammar.alphabet.render origin word := by
  funext p
  apply Bool.eq_iff_iff.mpr
  rw [finitePattern, List.contains_iff_mem]
  induction word generalizing origin with
  | nil => simp [wordCells, StackAlphabet.render, emptyConfig]
  | cons a xs ih =>
    have pull (q : Point) (h : add origin q = p) : q = sub p origin := by
      subst p; apply Prod.ext <;> simp [add, sub] <;> omega
    have push : add origin (sub p origin) = p := by
      apply Prod.ext <;> simp [add, sub] <;> omega
    have here : p ∈ ((panelSites a).filter (grammar.alphabet.draw a)).map (add origin) ↔
        grammar.alphabet.draw a (sub p origin) = true := by
      rw [List.mem_map]
      constructor
      · rintro ⟨q, mem, h⟩; simpa [pull q h] using (List.mem_filter.mp mem).2
      · intro lit; exact ⟨_, List.mem_filter.mpr ⟨panelSites_cover a _ lit, lit⟩, push⟩
    simp only [wordCells, StackAlphabet.render, joinRows, List.mem_append, here, ih, shift]
    split
    next row =>
      have dark : ∀ (ys : List Label) (o : Point), p.2 < o.2 → grammar.alphabet.render o ys p = false := by
        intro ys o above
        cases ys with
        | nil => rfl
        | cons y ys =>
          have pos := grammar.alphabet.positive y
          simp only [StackAlphabet.render, joinRows, if_pos (show p.2 < o.2 + (grammar.alphabet.stride y).2 by omega), shift]
          exact grammar.alphabet.supported y _ (Or.inl (by dsimp [sub]; omega))
      rw [dark xs _ (by simp only [add, grammar_stride] at row ⊢; omega)]
      simp
    next row =>
      have dark := grammar.alphabet.supported a (sub p origin) (Or.inr (by simp only [sub, grammar_stride] at row ⊢; omega))
      simp [dark]

theorem synthC3_top_cell_live (w : List Bool) (origin : Point) :
    synthC3Config w origin (add origin (4, 0)) = true := by
  have h := grammar.alphabet.render_inside_head origin preLabel (loopTail w) (4, 0) (by decide)
  rw [synthC3Config, wordOfBits, h]
  decide

theorem synthC3_spaceship (w : List Bool) (origin : Point) :
    ∃ cells : List Point, cells ≠ [] ∧ finitePattern cells = synthC3Config w origin ∧
      returns life 3 (-1, 0) (finitePattern cells) := by
  refine ⟨wordCells origin (wordOfBits w), ?_, finite_wordCells (wordOfBits w) origin, ?_⟩
  · intro hempty
    have hlit := synthC3_top_cell_live w origin
    unfold synthC3Config at hlit
    rw [← finite_wordCells (wordOfBits w) origin, hempty] at hlit
    contradiction
  · rw [finite_wordCells]
    exact synthC3_returns w origin

/-- Minimal period 3 for EVERY spaceship in the `{L0, L1}^*` family. -/
theorem synthC3_least_period (w : List Bool) (origin : Point) {p : Nat}
    (hpos : 0 < p) (hsmall : p < 3) :
    ¬ ∃ d, returns life p d (synthC3Config w origin) := by
  obtain ⟨cells, hne, hpic, hret⟩ := synthC3_spaceship w origin
  rw [← hpic]
  exact no_shorter_unit_period_three hne hret hpos hsmall

/-! ### Exact Structural Growth & Zero-Drift Fixed-Width Subfamily -/

def loopHeight : List Bool → Int
  | [] => 8
  | false :: rest => 6 + loopHeight rest
  | true  :: rest => 12 + loopHeight rest

theorem loopTail_height (w : List Bool) :
    stackHeight grammar.alphabet.stride (loopTail w) = loopHeight w := by
  induction w with
  | nil => decide
  | cons b rest ih =>
    cases b with
    | false =>
      change (panel l0Label).height + stackHeight grammar.alphabet.stride (loopTail rest) = 6 + loopHeight rest
      rw [ih]; rfl
    | true =>
      change (panel l1Label).height + stackHeight grammar.alphabet.stride (loopTail rest) = 12 + loopHeight rest
      rw [ih]; rfl

theorem synthC3_height (w : List Bool) :
    stackHeight grammar.alphabet.stride (wordOfBits w) = 14 + loopHeight w := by
  simp only [wordOfBits, stackHeight, List.map_cons, List.sum_cons]
  rw [show ((loopTail w).map fun s => (grammar.alphabet.stride s).2).sum =
      stackHeight grammar.alphabet.stride (loopTail w) from rfl, loopTail_height]
  rfl

/-- Alternating zero-drift word `(L0 · L1)^n` with net horizontal drift 0 and height `22 + 18n`. -/
def altBits : Nat → List Bool
  | 0 => []
  | n + 1 => false :: true :: altBits n

def totalDrift : List Bool → Int
  | [] => 0
  | false :: rest => 2 + totalDrift rest
  | true  :: rest => -2 + totalDrift rest

theorem synthC3_alt_zero_drift (n : Nat) : totalDrift (altBits n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [altBits, totalDrift, ih]

theorem synthC3_alt_height (n : Nat) :
    stackHeight grammar.alphabet.stride (wordOfBits (altBits n)) = 22 + 18 * (n : Int) := by
  rw [synthC3_height]
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [altBits, loopHeight] at ih ⊢
    omega

/-! ### Exact Translation-Invariant Exponential Injectivity (`2^k` Distinct Ships!) -/

private theorem render_above_dead (o : Point) (ws : List Label) (p : Point) (above : p.2 < o.2) :
    grammar.alphabet.render o ws p = false := by
  cases ws with
  | nil => rfl
  | cons s rest =>
    have pos := grammar.alphabet.positive s
    simp only [StackAlphabet.render, joinRows,
      if_pos (show p.2 < o.2 + (grammar.alphabet.stride s).2 by omega), shift]
    exact grammar.alphabet.supported s _ (Or.inl (by simp [sub]; omega))

private theorem pre_row0_unique (x : Int) (hx : (panel preLabel).draw pad (x, 0) = true) :
    x = 4 := by
  have hin := panel_living_inside preLabel (x, 0) hx
  change (0 : Int) ≤ x ∧ x < 0 + 11 ∧ _ at hin
  have hnat : x.toNat < 11 := by omega
  have hcast : ((x.toNat : Nat) : Int) = x := by omega
  rw [← hcast] at hx
  have hdec : ∀ k : Fin 11, (panel preLabel).draw pad ((k.val : Int), 0) = true → k.val = 4 := by
    decide +kernel
  have heq : x.toNat = 4 := hdec ⟨x.toNat, hnat⟩ hx
  omega

private theorem synthC3_top_unique (w : List Bool) (p : Point)
    (hlit : synthC3Config w (0, 0) p = true) :
    0 ≤ p.2 ∧ (p.2 = 0 → p.1 = 4) := by
  have hge : 0 ≤ p.2 := by
    apply Classical.byContradiction
    intro hlt
    have hd := render_above_dead (0, 0) (wordOfBits w) p (by omega)
    rw [synthC3Config, hd] at hlit
    contradiction
  refine ⟨hge, fun hy => ?_⟩
  have hin : p.2 < (grammar.alphabet.stride preLabel).2 := by
    rw [hy]; decide
  have hr := grammar.alphabet.render_inside_head (0, 0) preLabel (loopTail w) p hin
  have hadd : add (0, 0) p = p := by apply Prod.ext <;> simp [add]
  rw [hadd] at hr
  rw [synthC3Config, wordOfBits, hr] at hlit
  have hp : p = (p.1, 0) := by
    apply Prod.ext
    · rfl
    · exact hy
  rw [hp] at hlit
  exact pre_row0_unique p.1 hlit

private theorem render_loopTail_first_row_bit9 (w : List Bool) (anchor : Point) :
    grammar.alphabet.render anchor (loopTail w) (add anchor (7, 0)) = true := by
  cases w with
  | nil =>
    have h := grammar.alphabet.render_inside_head anchor sufLabel [] (7, 0) (by decide)
    rw [loopTail, h]; decide
  | cons b rest =>
    cases b with
    | false =>
      have h := grammar.alphabet.render_inside_head anchor l0Label (loopTail rest) (7, 0) (by decide)
      rw [loopTail, h]; decide
    | true =>
      have h := grammar.alphabet.render_inside_head anchor l1Label (loopTail rest) (7, 0) (by decide)
      rw [loopTail, h]; decide

private theorem loopTail_render_inj (anchor : Point) (w₁ w₂ : List Bool)
    (heq : grammar.alphabet.render anchor (loopTail w₁) = grammar.alphabet.render anchor (loopTail w₂)) :
    w₁ = w₂ := by
  induction w₁ generalizing w₂ anchor with
  | nil =>
    cases w₂ with
    | nil => rfl
    | cons b₂ rest₂ =>
      cases b₂ with
      | false =>
        have hSuf : grammar.alphabet.render anchor (loopTail []) (add anchor (9, 6)) = false := by
          have h := grammar.alphabet.render_inside_head anchor sufLabel [] (9, 6) (by decide)
          rw [loopTail, h]; decide
        have hL0 : grammar.alphabet.render anchor (loopTail (false :: rest₂)) (add anchor (9, 6)) = true := by
          have hstep := grammar.alphabet.render_after_prefix anchor [l0Label] (loopTail rest₂) (add anchor (9, 6))
            (by simp [StackAlphabet.afterWord, add, grammar_stride, OpenPanel.stride, panel, OpenPanel.height, OpenPanel.rows])
          change grammar.alphabet.render anchor ([l0Label] ++ loopTail rest₂) (add anchor (9, 6)) = true
          rw [hstep]
          have hpt : add anchor (9, 6) = add (grammar.alphabet.afterWord anchor [l0Label]) (7, 0) := by
            apply Prod.ext <;>
              simp [StackAlphabet.afterWord, add, grammar_stride, OpenPanel.stride, panel, OpenPanel.height, OpenPanel.rows] <;>
              omega
          rw [hpt]
          exact render_loopTail_first_row_bit9 rest₂ _
        rw [heq] at hSuf
        rw [hL0] at hSuf
        contradiction
      | true =>
        have hSuf : grammar.alphabet.render anchor (loopTail []) (add anchor (4, 1)) = false := by
          have h := grammar.alphabet.render_inside_head anchor sufLabel [] (4, 1) (by decide)
          rw [loopTail, h]; decide
        have hL1 : grammar.alphabet.render anchor (loopTail (true :: rest₂)) (add anchor (4, 1)) = true := by
          have h := grammar.alphabet.render_inside_head anchor l1Label (loopTail rest₂) (4, 1) (by decide)
          rw [loopTail, h]; decide
        rw [heq] at hSuf
        rw [hL1] at hSuf
        contradiction
  | cons b₁ rest₁ ih =>
    cases w₂ with
    | nil =>
      exact (loopTail_render_inj_symm anchor b₁ rest₁ heq.symm)
    | cons b₂ rest₂ =>
      cases b₁ <;> cases b₂
      · congr 1
        apply ih (add anchor (grammar.alphabet.stride l0Label))
        funext q
        by_cases hlow : (add anchor (grammar.alphabet.stride l0Label)).2 ≤ q.2
        · have h1 := grammar.alphabet.render_after_prefix anchor [l0Label] (loopTail rest₁) q
            (by simpa [StackAlphabet.afterWord] using hlow)
          have h2 := grammar.alphabet.render_after_prefix anchor [l0Label] (loopTail rest₂) q
            (by simpa [StackAlphabet.afterWord] using hlow)
          have hq := congrFun heq q
          change grammar.alphabet.render anchor ([l0Label] ++ loopTail rest₁) q =
                 grammar.alphabet.render anchor ([l0Label] ++ loopTail rest₂) q at hq
          rw [h1, h2] at hq
          simpa [StackAlphabet.afterWord] using hq
        · rw [render_above_dead _ _ q (by omega), render_above_dead _ _ q (by omega)]
      · have h0 : grammar.alphabet.render anchor (loopTail (false :: rest₁)) (add anchor (4, 1)) = false := by
          have h := grammar.alphabet.render_inside_head anchor l0Label (loopTail rest₁) (4, 1) (by decide)
          rw [loopTail, h]; decide
        have h1 : grammar.alphabet.render anchor (loopTail (true :: rest₂)) (add anchor (4, 1)) = true := by
          have h := grammar.alphabet.render_inside_head anchor l1Label (loopTail rest₂) (4, 1) (by decide)
          rw [loopTail, h]; decide
        rw [heq] at h0; rw [h1] at h0; contradiction
      · have h0 : grammar.alphabet.render anchor (loopTail (false :: rest₂)) (add anchor (4, 1)) = false := by
          have h := grammar.alphabet.render_inside_head anchor l0Label (loopTail rest₂) (4, 1) (by decide)
          rw [loopTail, h]; decide
        have h1 : grammar.alphabet.render anchor (loopTail (true :: rest₁)) (add anchor (4, 1)) = true := by
          have h := grammar.alphabet.render_inside_head anchor l1Label (loopTail rest₁) (4, 1) (by decide)
          rw [loopTail, h]; decide
        rw [heq] at h1; rw [h0] at h1; contradiction
      · congr 1
        apply ih (add anchor (grammar.alphabet.stride l1Label))
        funext q
        by_cases hlow : (add anchor (grammar.alphabet.stride l1Label)).2 ≤ q.2
        · have h1 := grammar.alphabet.render_after_prefix anchor [l1Label] (loopTail rest₁) q
            (by simpa [StackAlphabet.afterWord] using hlow)
          have h2 := grammar.alphabet.render_after_prefix anchor [l1Label] (loopTail rest₂) q
            (by simpa [StackAlphabet.afterWord] using hlow)
          have hq := congrFun heq q
          change grammar.alphabet.render anchor ([l1Label] ++ loopTail rest₁) q =
                 grammar.alphabet.render anchor ([l1Label] ++ loopTail rest₂) q at hq
          rw [h1, h2] at hq
          simpa [StackAlphabet.afterWord] using hq
        · rw [render_above_dead _ _ q (by omega), render_above_dead _ _ q (by omega)]
where
  loopTail_render_inj_symm (anchor : Point) (b : Bool) (rest : List Bool)
      (heq : grammar.alphabet.render anchor (loopTail []) = grammar.alphabet.render anchor (loopTail (b :: rest))) :
      b :: rest = [] := by
    cases b with
    | false =>
      have hSuf : grammar.alphabet.render anchor (loopTail []) (add anchor (9, 6)) = false := by
        have h := grammar.alphabet.render_inside_head anchor sufLabel [] (9, 6) (by decide)
        rw [loopTail, h]; decide
      have hL0 : grammar.alphabet.render anchor (loopTail (false :: rest)) (add anchor (9, 6)) = true := by
        have hstep := grammar.alphabet.render_after_prefix anchor [l0Label] (loopTail rest) (add anchor (9, 6))
          (by simp [StackAlphabet.afterWord, add, grammar_stride, OpenPanel.stride, panel, OpenPanel.height, OpenPanel.rows])
        change grammar.alphabet.render anchor ([l0Label] ++ loopTail rest) (add anchor (9, 6)) = true
        rw [hstep]
        have hpt : add anchor (9, 6) = add (grammar.alphabet.afterWord anchor [l0Label]) (7, 0) := by
          apply Prod.ext <;>
            simp [StackAlphabet.afterWord, add, grammar_stride, OpenPanel.stride, panel, OpenPanel.height, OpenPanel.rows] <;>
            omega
        rw [hpt]
        exact render_loopTail_first_row_bit9 rest _
      rw [heq] at hSuf; rw [hL0] at hSuf; contradiction
    | true =>
      have hSuf : grammar.alphabet.render anchor (loopTail []) (add anchor (4, 1)) = false := by
        have h := grammar.alphabet.render_inside_head anchor sufLabel [] (4, 1) (by decide)
        rw [loopTail, h]; decide
      have hL1 : grammar.alphabet.render anchor (loopTail (true :: rest)) (add anchor (4, 1)) = true := by
        have h := grammar.alphabet.render_inside_head anchor l1Label (loopTail rest) (4, 1) (by decide)
        rw [loopTail, h]; decide
      rw [heq] at hSuf; rw [hL1] at hSuf; contradiction

/-- **Exact Translation-Invariant Exponential Injectivity**:
    Distinct binary words `w₁ ≠ w₂` ALWAYS decode to non-translate-equivalent Conway's Life `c/3`
    spaceships (in particular, `L0·L1` and `L1·L0` are provably distinct non-commutative ships,
    and there are `2^k` genuinely distinct ships at every depth `k`). -/
theorem synthC3_injective (w₁ w₂ : List Bool) (d : Point)
    (heq : synthC3Config w₁ (0, 0) = shift d (synthC3Config w₂ (0, 0))) :
    w₁ = w₂ ∧ d = (0, 0) := by
  have hlit1 : synthC3Config w₁ (0, 0) (4, 0) = true := by
    simpa [add] using synthC3_top_cell_live w₁ (0, 0)
  rw [heq] at hlit1
  have h1 := synthC3_top_unique w₂ (sub (4, 0) d) hlit1
  have hlit2 : shift d (synthC3Config w₂ (0, 0)) (add (4, 0) d) = true := by
    have hsub : sub (add (4, 0) d) d = (4, 0) := by apply Prod.ext <;> simp [add, sub] <;> omega
    rw [shift, hsub]
    simpa [add] using synthC3_top_cell_live w₂ (0, 0)
  rw [← heq] at hlit2
  have h2 := synthC3_top_unique w₁ (add (4, 0) d) hlit2
  have hdy : d.2 = 0 := by simp [add, sub] at h1 h2; omega
  have hdx : d.1 = 0 := by
    have hx := h2.2 (by simp [add, hdy])
    simp [add] at hx
    omega
  have hd : d = (0, 0) := Prod.ext hdx hdy
  subst hd
  have hsh0 : shift (0, 0) (synthC3Config w₂ (0, 0)) = synthC3Config w₂ (0, 0) := by
    funext q; simp [shift, sub]
  rw [hsh0] at heq
  refine ⟨?_, rfl⟩
  apply loopTail_render_inj (grammar.alphabet.stride preLabel) w₁ w₂
  funext q
  by_cases hlow : (grammar.alphabet.stride preLabel).2 ≤ q.2
  · have ha := grammar.alphabet.render_after_prefix (0, 0) [preLabel] (loopTail w₁) q
      (by simpa [StackAlphabet.afterWord, add] using hlow)
    have hb := grammar.alphabet.render_after_prefix (0, 0) [preLabel] (loopTail w₂) q
      (by simpa [StackAlphabet.afterWord, add] using hlow)
    have hq := congrFun heq q
    change grammar.alphabet.render (0, 0) ([preLabel] ++ loopTail w₁) q =
           grammar.alphabet.render (0, 0) ([preLabel] ++ loopTail w₂) q at hq
    rw [ha, hb] at hq
    simpa [StackAlphabet.afterWord, add] using hq
  · rw [render_above_dead _ _ q (by omega), render_above_dead _ _ q (by omega)]

/-! ### Global ALL-ROWS Vertical Indivisibility for EVERY `w : List Bool` -/

/-- 6-row bit-packed upper collar inside `Pre` above local cut `r ∈ [1, 14]` (vacuum above row 0). -/
def preCollarRows (r : Nat) : List Nat :=
  (List.range 6).map fun (k : Nat) =>
    (panel preLabel).bits pad ((r : Int) - 6 + (k : Int))

/-- 6-row bit-packed upper collar inside `[prev, cur]` above local cut `r` inside `cur`. -/
def pairCollarRows (prev cur : Label) (r : Nat) : List Nat :=
  let hp : Int := (panel prev).height
  (List.range 6).map fun (k : Nat) =>
    let y : Int := (r : Int) - 6 + (k : Int)
    if y < 0 then shiftBits (-(panel prev).exit) ((panel prev).bits pad (y + hp))
    else (panel cur).bits pad y

private def preCutChecks : List Nat := (List.range 14).map (· + 1)
private def prevChoices : List Label := [preLabel, l0Label, l1Label]
private def curChoices  : List Label := [l0Label, l1Label, sufLabel]

private def maxCutIn (c : Label) : Nat :=
  if c == sufLabel then (panel c).height - 1 else (panel c).height

private def pairCutChecks : List (Label × Label × Nat) :=
  prevChoices.flatMap fun p =>
    curChoices.flatMap fun c =>
      ((List.range (maxCutIn c)).map (· + 1)).map fun r => (p, c, r)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 12000000 in
private theorem check_all_pre_collars :
    preCutChecks.all (fun r => checkUpperCollar .life 3 (-1) (preCollarRows r)) = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 12000000 in
private theorem check_all_pair_collars :
    pairCutChecks.all (fun (p, c, r) => checkUpperCollar .life 3 (-1) (pairCollarRows p c r)) = true := by
  decide +kernel

private theorem min_panel_height : ∀ s : Label, 6 ≤ (panel s).height := by
  decide +kernel

private theorem preCollar_margin (r : Nat) :
    ∀ row ∈ preCollarRows r, ∀ j ≤ 3, row.testBit j = false := by
  intro row hr j hj
  simp only [preCollarRows, List.mem_map, List.mem_range] at hr
  rcases hr with ⟨k, _, rfl⟩
  exact (panel preLabel).bits_padding pad _ j (by unfold pad; omega)

private theorem pairCollar_margin (p c : Label) (r : Nat) :
    ∀ row ∈ pairCollarRows p c r, ∀ j ≤ 3, row.testBit j = false := by
  intro row hr j hj
  simp only [pairCollarRows, List.mem_map, List.mem_range] at hr
  rcases hr with ⟨k, _, rfl⟩
  split
  · have hex : -3 ≤ -(panel p).exit ∧ -(panel p).exit ≤ 3 :=
      (by decide +kernel : ∀ s : Label, -3 ≤ -(panel s).exit ∧ -(panel s).exit ≤ 3) p
    have hm : ∀ t < (-(-(panel p).exit)).toNat,
        ((panel p).bits pad ((r : Int) - 6 + (k : Int) + (panel p).height)).testBit t = false :=
      fun t ht => (panel p).bits_padding pad ((r : Int) - 6 + (k : Int) + (panel p).height) t (by unfold pad; omega)
    rw [← readBits_nat, readBits_shift (-(panel p).exit) _ j hm]
    unfold readBits
    split
    · exact (panel p).bits_padding pad _ _ (by unfold pad; omega)
    · rfl
  · exact (panel c).bits_padding pad _ j (by unfold pad; omega)

private theorem render_shift_inv' (r : Rule) (P : Nat) (d anchor : Point) (X : Config) :
    returns r P d (shift anchor X) ↔ returns r P d X := by
  constructor
  · intro h
    unfold returns at h ⊢
    rw [evolve_shift, ← shift_add, show add d anchor = add anchor d by
      apply Prod.ext <;> simp [add, Int.add_comm], shift_add] at h
    funext p
    have hp := congrFun h (add p anchor)
    have hsub : sub (add p anchor) anchor = p := by
      apply Prod.ext <;> simp [add, sub] <;> omega
    simpa [shift, hsub] using hp
  · intro h
    unfold returns at h ⊢
    rw [evolve_shift, h, ← shift_add, show add anchor d = add d anchor by
      apply Prod.ext <;> simp [add, Int.add_comm], shift_add]

private theorem shift_cutUpper' (anchor : Point) (cut : Int) (X : Config) :
    shift anchor (cutUpper cut X) = cutUpper (anchor.2 + cut) (shift anchor X) := by
  funext p
  have hlt : (sub p anchor).2 < cut ↔ p.2 < anchor.2 + cut := by simp [sub]; omega
  simp [shift, cutUpper, hlt]

private theorem afterWord_snoc (o : Point) (xs : List Label) (p : Label) :
    add (grammar.alphabet.afterWord o xs) (grammar.alphabet.stride p) =
      grammar.alphabet.afterWord o (xs ++ [p]) := by
  induction xs generalizing o with
  | nil => rfl
  | cons x rest ih => exact ih (add o (grammar.alphabet.stride x))

private theorem upperCollar_pre_eq (r : Nat) (hr : 1 ≤ r ∧ r ≤ 14) (suf : List Label) :
    upperCollar 3 (r : Int) (grammar.alphabet.render (0, 0) (preLabel :: suf)) =
      bandConfig pad ((r : Int) - 6) (preCollarRows r) := by
  funext q
  unfold upperCollar bandConfig
  by_cases hband : (r : Int) - 6 ≤ q.2 ∧ q.2 < (r : Int)
  · have hlt : (q.2 - ((r : Int) - 6)).toNat < 6 := by omega
    rw [if_pos (by omega)]
    unfold bandRow
    rw [if_pos (by omega)]
    simp only [preCollarRows, List.getElem?_map, List.getElem?_range hlt]
    dsimp only [Option.map]
    rw [Option.getD_some]
    have hy : (r : Int) - 6 + ((q.2 - ((r : Int) - 6)).toNat : Int) = q.2 := by omega
    rw [hy]
    by_cases hneg : q.2 < 0
    · rw [render_above_dead (0, 0) (preLabel :: suf) q hneg, (panel preLabel).bits_outside pad q.2 (Or.inl hneg)]
      simp [readBits]
    · have hin : q.2 < (grammar.alphabet.stride preLabel).2 := by
        change q.2 < ((panel preLabel).height : Int)
        have : (panel preLabel).height = 14 := rfl
        omega
      have hrend := grammar.alphabet.render_inside_head (0, 0) preLabel suf q hin
      have hadd : add (0, 0) q = q := by apply Prod.ext <;> simp [add]
      rw [hadd] at hrend
      rw [hrend]
      rfl
  · rw [if_neg (by omega),
      bandRow_outside (preCollarRows r) ((r : Int) - 6) q.2 (by simp [preCollarRows]; omega)]
    simp [readBits]

private theorem upperCollar_pair_eq (p c : Label) (r : Nat) (hr : 1 ≤ r ∧ r ≤ (panel c).height)
    (suf : List Label) :
    upperCollar 3 (r : Int) (grammar.alphabet.render (sub (0, 0) (panel p).stride) (p :: c :: suf)) =
      bandConfig pad ((r : Int) - 6) (pairCollarRows p c r) := by
  have hp6 := min_panel_height p
  have hpa : add (sub (0, 0) (panel p).stride) (grammar.alphabet.stride p) = (0, 0) := by
    apply Prod.ext <;> simp [add, sub, grammar_stride, OpenPanel.stride] <;> omega
  funext q
  unfold upperCollar bandConfig
  by_cases hband : (r : Int) - 6 ≤ q.2 ∧ q.2 < (r : Int)
  · rw [if_pos (by omega)]
    have hlt : (q.2 - ((r : Int) - 6)).toNat < 6 := by omega
    have hbr : bandRow (pairCollarRows p c r) ((r : Int) - 6) q.2 =
        if q.2 < 0 then shiftBits (-(panel p).exit) ((panel p).bits pad (q.2 + (panel p).height))
        else (panel c).bits pad q.2 := by
      unfold bandRow
      rw [if_pos (by omega)]
      simp only [pairCollarRows, List.getElem?_map, List.getElem?_range hlt]
      dsimp only [Option.map]
      rw [Option.getD_some]
      have hy : (r : Int) - 6 + ((q.2 - ((r : Int) - 6)).toNat : Int) = q.2 := by omega
      rw [hy]
    rw [hbr]
    by_cases hneg : q.2 < 0
    · rw [if_pos hneg]
      unfold StackAlphabet.render joinRows
      have hcut : (sub (0, 0) (panel p).stride).2 + (grammar.alphabet.stride p).2 = 0 := by
        simp [sub, grammar_stride, OpenPanel.stride]; omega
      rw [hcut, if_pos hneg]
      have hex := exit_range_ok p
      have hsh := (panel p).draw_shift pad (sub (0, 0) (panel p).stride) q
        (by simp [sub, OpenPanel.stride]; omega)
      simpa [grammar_draw, OpenPanel.stride, sub, Int.sub_neg] using hsh
    · rw [if_neg hneg]
      unfold StackAlphabet.render joinRows
      have hcut : (sub (0, 0) (panel p).stride).2 + (grammar.alphabet.stride p).2 = 0 := by
        simp [sub, grammar_stride, OpenPanel.stride]; omega
      rw [hcut, if_neg hneg, hpa]
      have hin : q.2 < (grammar.alphabet.stride c).2 := by
        change q.2 < ((panel c).height : Int); omega
      have hrend := grammar.alphabet.render_inside_head (0, 0) c suf q hin
      have hadd : add (0, 0) q = q := by apply Prod.ext <;> simp [add]
      rw [hadd] at hrend
      rw [hrend]
      rfl
  · rw [if_neg (by omega)]
    rw [bandRow_outside (pairCollarRows p c r) ((r : Int) - 6) q.2 (by simp [pairCollarRows]; omega)]
    simp [readBits]

/-- Locate any integer cut `cut` strictly inside `wordOfBits w` inside either `Pre` or a pair `(p, c)`. -/
private theorem locate_cut_in_loopTail (prev : Label) (hprev : prev ∈ prevChoices)
    (w : List Bool) (offset : Int) (cut : Int)
    (hlow : offset < cut) (hhigh : cut < offset + stackHeight grammar.alphabet.stride (loopTail w)) :
    ∃ (init : List Label) (p c : Label) (suf : List Label) (r : Nat),
      prev :: loopTail w = (init ++ [p, c]) ++ suf ∧
      p ∈ prevChoices ∧ c ∈ curChoices ∧
      1 ≤ r ∧ r ≤ maxCutIn c ∧
      cut = offset + stackHeight grammar.alphabet.stride (init ++ [p]) - (panel prev).height + (r : Int) := by
  induction w generalizing prev offset with
  | nil =>
    have hc : cut < offset + (panel sufLabel).height := by
      simpa [loopTail, stackHeight, grammar_stride, OpenPanel.stride] using hhigh
    have hmax : maxCutIn sufLabel = 7 := rfl
    have h8 : (panel sufLabel).height = 8 := rfl
    refine ⟨[], prev, sufLabel, [], (cut - offset).toNat, by simp [loopTail], hprev, by decide,
      by omega, by omega, ?_⟩
    simp only [List.nil_append, stackHeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.add_zero, grammar_stride, OpenPanel.stride]
    omega
  | cons b rest ih =>
    let cur := if b then l1Label else l0Label
    have hcur_mem : cur ∈ curChoices := by cases b <;> decide
    have hcur_prev : cur ∈ prevChoices := by cases b <;> decide
    have hcur_max : maxCutIn cur = (panel cur).height := by cases b <;> rfl
    have hlt_eq : loopTail (b :: rest) = cur :: loopTail rest := by cases b <;> rfl
    rw [hlt_eq] at hhigh ⊢
    by_cases hhere : cut ≤ offset + (panel cur).height
    · refine ⟨[], prev, cur, loopTail rest, (cut - offset).toNat, by simp, hprev, hcur_mem,
        by omega, by omega, ?_⟩
      simp only [List.nil_append, stackHeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Int.add_zero, grammar_stride, OpenPanel.stride]
      omega
    · have hhigh' : cut < (offset + (panel cur).height) + stackHeight grammar.alphabet.stride (loopTail rest) := by
        simp only [stackHeight, List.map_cons, List.sum_cons, grammar_stride, OpenPanel.stride] at hhigh ⊢
        omega
      obtain ⟨init, p, c, suf, r, hsplit, hp, hc, hr1, hr2, hcut⟩ :=
        ih cur hcur_prev (offset + (panel cur).height) (by omega) hhigh'
      refine ⟨prev :: init, p, c, suf, r, ?_, hp, hc, hr1, hr2, ?_⟩
      · simpa [List.cons_append] using congrArg (prev :: ·) hsplit
      · simp only [List.cons_append, stackHeight, List.map_cons, List.sum_cons, grammar_stride,
          OpenPanel.stride] at hcut ⊢
        omega

/-- **Global ALL-ROWS Vertical Indivisibility Theorem**:
    For EVERY binary word `w : List Bool` (arbitrary recursion depth!), EVERY `origin : Point`,
    and EVERY integer horizontal cut `cut` strictly between the top and bottom of `synthC3Config w origin`,
    splitting at `cut` ALWAYS refutes `T³ = S_{(-1,0)}` on the upper sub-pattern! -/
theorem synthC3_all_rows_indivisible (w : List Bool) (origin : Point) (cut : Int)
    (hlow : origin.2 < cut)
    (hhigh : cut < origin.2 + stackHeight grammar.alphabet.stride (wordOfBits w)) :
    VerticallyIndivisibleAt life 3 (-1) (synthC3Config w origin) cut := by
  intro ⟨hUpper, _⟩
  by_cases hinPre : cut ≤ origin.2 + 14
  · let r : Nat := (cut - origin.2).toNat
    have hr : 1 ≤ r ∧ r ≤ 14 := by omega
    have hmem : r ∈ preCutChecks := by
      simp only [preCutChecks, List.mem_map, List.mem_range]
      exact ⟨r - 1, by omega, by omega⟩
    have hchk : checkUpperCollar .life 3 (-1) (preCollarRows r) = true :=
      List.all_eq_true.mp check_all_pre_collars r hmem
    have hrend : synthC3Config w origin = shift origin (grammar.alphabet.render (0, 0) (wordOfBits w)) := by
      unfold synthC3Config; rw [grammar.alphabet.render_shift]; simp [add]
    have hcutEq : cut = origin.2 + (r : Int) := by omega
    rw [hrend, hcutEq, ← shift_cutUpper', render_shift_inv'] at hUpper
    exact checkUpperCollar_sound .life pad 3 (-1) (grammar.alphabet.render (0, 0) (wordOfBits w))
      (r : Int) (preCollarRows r) (upperCollar_pre_eq r hr (loopTail w))
      (preCollar_margin r) (fun row hrow j hj => preCollar_margin r row hrow j (by omega)) hchk hUpper
  · have hhighTail : cut < (origin.2 + 14) + stackHeight grammar.alphabet.stride (loopTail w) := by
      have h14 : stackHeight grammar.alphabet.stride (wordOfBits w) =
          14 + stackHeight grammar.alphabet.stride (loopTail w) := by
        simp only [wordOfBits, stackHeight, List.map_cons, List.sum_cons, grammar_stride, OpenPanel.stride]
        rfl
      omega
    obtain ⟨init, p, c, suf, r, hsplit, hp, hc, hr1, hr2, hcut⟩ :=
      locate_cut_in_loopTail preLabel (by decide) w (origin.2 + 14) cut (by omega) hhighTail
    have hmem : (p, c, r) ∈ pairCutChecks := by
      simp only [pairCutChecks, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨p, hp, c, hc, r, ⟨r - 1, by omega, by omega⟩, rfl⟩
    have hchk : checkUpperCollar .life 3 (-1) (pairCollarRows p c r) = true :=
      List.all_eq_true.mp check_all_pair_collars (p, c, r) hmem
    let anchor := grammar.alphabet.afterWord origin (init ++ [p])
    have hanchor2 : anchor.2 = origin.2 + stackHeight grammar.alphabet.stride (init ++ [p]) :=
      grammar.alphabet.afterWord_row origin (init ++ [p])
    have hcutAnchor : cut = anchor.2 + (r : Int) := by
      have h14 : (panel preLabel).height = 14 := rfl
      rw [h14] at hcut
      omega
    have hpreEq : wordOfBits w = init ++ (p :: c :: suf) := by
      unfold wordOfBits; rw [hsplit]; simp [List.append_assoc]
    have hanchorP : add (grammar.alphabet.afterWord origin init) (grammar.alphabet.stride p) = anchor :=
      afterWord_snoc origin init p
    have hanchorP2 : (grammar.alphabet.afterWord origin init).2 + (panel p).height = anchor.2 := by
      have := congrArg Prod.snd hanchorP
      simpa [add, grammar_stride, OpenPanel.stride] using this
    have hp6 := min_panel_height p
    have hr_le_hc : r ≤ (panel c).height := by
      have : maxCutIn c ≤ (panel c).height := by unfold maxCutIn; split <;> omega
      omega
    let X0 := shift (sub (0, 0) anchor) (synthC3Config w origin)
    have hUpper0 : returns life 3 (-1, 0) (cutUpper (r : Int) X0) := by
      have hshift_back : shift anchor (cutUpper (r : Int) X0) = cutUpper cut (synthC3Config w origin) := by
        rw [shift_cutUpper', ← hcutAnchor]
        congr 1
        dsimp only [X0]
        rw [← shift_add]
        funext pt
        have h0 : add anchor (sub (0, 0) anchor) = (0, 0) := by
          apply Prod.ext <;> simp [add, sub] <;> omega
        rw [h0]; unfold shift sub; cases pt; simp only [Int.sub_zero]
      rw [← render_shift_inv' life 3 (-1, 0) anchor, hshift_back]
      exact hUpper
    have hcol0 : upperCollar 3 (r : Int) X0 = bandConfig pad ((r : Int) - 6) (pairCollarRows p c r) := by
      rw [← upperCollar_pair_eq p c r ⟨hr1, hr_le_hc⟩ suf]
      funext q
      unfold upperCollar X0 shift synthC3Config
      by_cases hband : (r : Int) - 6 ≤ q.2 ∧ q.2 < (r : Int)
      · rw [if_pos (by omega), if_pos (by omega)]
        rw [hpreEq]
        have hsub2 : sub q (sub (0, 0) anchor) = add anchor q := by
          apply Prod.ext <;> simp [add, sub] <;> omega
        rw [hsub2]
        have hlowP : (grammar.alphabet.afterWord origin init).2 ≤ (add anchor q).2 := by
          simp only [add]; omega
        rw [grammar.alphabet.render_after_prefix origin init (p :: c :: suf) (add anchor q) hlowP]
        have hpt : add (sub (0, 0) anchor) (grammar.alphabet.afterWord origin init) =
            sub (0, 0) (panel p).stride := by
          rw [← hanchorP]
          apply Prod.ext <;> simp [add, sub, grammar_stride, OpenPanel.stride] <;> omega
        have hrendShift : grammar.alphabet.render (grammar.alphabet.afterWord origin init) (p :: c :: suf) (add anchor q) =
            shift (sub (0, 0) anchor) (grammar.alphabet.render (grammar.alphabet.afterWord origin init) (p :: c :: suf)) q := by
          rw [shift, hsub2]
        rw [hrendShift, grammar.alphabet.render_shift, hpt]
      · rw [if_neg (by omega), if_neg (by omega)]
    exact checkUpperCollar_sound .life pad 3 (-1) X0 (r : Int) (pairCollarRows p c r)
      hcol0 (pairCollar_margin p c r) (fun row hrow j hj => pairCollar_margin p c r row hrow j (by omega)) hchk hUpper0

/-! ### Open Frames Filling Open Frames (Concrete Recursive Substitution) -/

/-- A single-slot open-frame type for the `(L0, L0)` interior loop interface. -/
inductive LoopSlot : Label × Label → Type where
  | hole : LoopSlot (l0Label, l0Label)

/-- Outer open frame: `Pre · □ · Suf` with a typed hole `(L0, L0)`. -/
def outerFrame : grammar.OpenFrame LoopSlot preLabel sufLabel :=
  .join (.join (.single preLabel) (.slot .hole) (show edge preLabel l0Label by decide))
    (.single sufLabel) (show edge l0Label sufLabel by decide)

/-- Inner recursive open frame: `L0 · □ · L1 · L0` (fills a `(L0, L0)` hole with ANOTHER open frame!). -/
def innerRecursiveFrame : grammar.OpenFrame LoopSlot l0Label l0Label :=
  .join (.join (.join (.single l0Label) (.slot .hole) (show edge l0Label l0Label by decide))
    (.single l1Label) (show edge l0Label l1Label by decide))
    (.single l0Label) (show edge l1Label l0Label by decide)

/-- Substituting an open frame inside an open frame yields a closed `c/3` spaceship for ANY terminal filler
    WITHOUT re-verifying the enclosing `Pre · ... · Suf` structure. -/
theorem synthC3_nested_frame
    (filler : ∀ {u v}, LoopSlot (u, v) → grammar.OpenPath u v) (origin : Point) :
    returns life 3 (-1, 0)
      (((outerFrame.substitute (fun | .hole => innerRecursiveFrame)).eval filler).decode origin) :=
  OpenGrammar.OpenFrame.closed_returns _ (by decide) (by decide) filler origin

end CVLab.SynthLifeC3
