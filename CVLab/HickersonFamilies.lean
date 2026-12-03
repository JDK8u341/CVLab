import CVLab.Hickerson
import CVLab.Periods

namespace CVLab.Hickerson

private theorem row_code_bound (s : Label) : ((panel s).rows.all fun n => decide (n < 1024)) = true :=
  (by decide +kernel : ∀ s : Label, ((panel s).rows.all fun n => decide (n < 1024)) = true) s

private theorem panel_bits_bound (s : Label) (y : Int) : (panel s).bits y < 2 ^ 14 := by
  unfold PackedPanel.bits
  split
  · cases entry : (panel s).rows[y.toNat]? with
    | none => simp
    | some raw =>
      have member := List.mem_of_getElem? entry
      have bound : raw < 1024 := of_decide_eq_true (List.all_eq_true.mp (row_code_bound s) raw member)
      simp only [Option.getD_some, Nat.shiftLeft_eq]
      change raw * 16 < 16384
      omega
  · decide

private theorem panel_living_inside (s : Label) (p : Point) (lit : (panel s).draw p = true) :
    inRect (-4, 0) 10 (panel s).height p := by
  change (-4 : Int) ≤ p.1 ∧ p.1 < -4 + 10 ∧ 0 ≤ p.2 ∧ p.2 < 0 + ((panel s).height : Int)
  by_cases lower : 0 ≤ p.1 + 8
  · have actual : ((panel s).bits p.2).testBit (p.1 + 8).toNat = true := by
      simpa only [PackedPanel.draw, readBits, if_pos lower] using lit
    have left : -4 ≤ p.1 := by
      apply Decidable.byContradiction
      intro bad
      have zero := (panel s).bits_padding p.2 (p.1 + 8).toNat (by omega)
      rw [zero] at actual
      contradiction
    have right : p.1 < 6 := by
      apply Decidable.byContradiction
      intro bad
      have power : 2 ^ 14 ≤ 2 ^ (p.1 + 8).toNat := Nat.pow_le_pow_right (by decide) (by omega)
      have bounded := Nat.lt_of_lt_of_le (panel_bits_bound s p.2) power
      rw [Nat.testBit_lt_two_pow bounded] at actual
      contradiction
    have vertical : 0 ≤ p.2 ∧ p.2 < (panel s).height := by
      apply Decidable.byContradiction
      intro bad
      rw [(panel s).bits_outside p.2 (by omega), Nat.zero_testBit] at actual
      contradiction
    exact ⟨left, right, vertical.1, by simpa only [Int.zero_add] using vertical.2⟩
  · simp [PackedPanel.draw, readBits, lower] at lit

private def panelSites (s : Label) : List Point :=
  (List.finRange (panel s).height).flatMap fun y => (List.finRange 10).map fun x => rectPoint (-4, 0) x y

private theorem panelSites_cover (s : Label) (p : Point) (lit : alphabet.draw s p = true) : p ∈ panelSites s := by
  obtain ⟨x, y, rfl⟩ := represented_in_rect (panel_living_inside s p lit)
  exact List.mem_flatMap.mpr ⟨y, mem_finRange y, List.mem_map.mpr ⟨x, mem_finRange x, rfl⟩⟩

/-- Enumerate the live cells panel by panel, testing candidate cells only in
    the current panel. The point reader does not construct this list. -/
def wordCells (origin : Point) : List Label → List Point
  | [] => []
  | a :: xs => ((panelSites a).filter (alphabet.draw a)).map (add origin) ++
      wordCells (add origin (alphabet.stride a)) xs

theorem finite_wordCells (word : List Label) (origin : Point) :
    finitePattern (wordCells origin word) = alphabet.render origin word := by
  funext p
  apply Bool.eq_iff_iff.mpr
  rw [finitePattern,List.contains_iff_mem]
  induction word generalizing origin with
  | nil => simp [wordCells,StackAlphabet.render,emptyConfig]
  | cons a xs ih =>
    have pull (q : Point) (h : add origin q = p) : q = sub p origin := by
      subst p
      apply Prod.ext <;> simp [add,sub] <;> omega
    have push : add origin (sub p origin) = p := by
      apply Prod.ext <;> simp [add,sub] <;> omega
    have here : p ∈ ((panelSites a).filter (alphabet.draw a)).map (add origin) ↔
        alphabet.draw a (sub p origin) = true := by
      rw [List.mem_map]
      constructor
      · rintro ⟨q,mem,h⟩
        simpa [pull q h] using (List.mem_filter.mp mem).2
      · intro lit
        exact ⟨_,List.mem_filter.mpr ⟨panelSites_cover a _ lit,lit⟩,push⟩
    simp only [wordCells,StackAlphabet.render,joinRows,List.mem_append,here,ih,shift]
    split
    next row =>
      have dark : ∀ (ys : List Label) (o : Point), p.2 < o.2 → alphabet.render o ys p = false := by
        intro ys o above
        cases ys with
        | nil => rfl
        | cons y ys =>
          have pos := alphabet.positive y
          simp only [StackAlphabet.render,joinRows,if_pos (show p.2 < o.2 + (alphabet.stride y).2 by omega),shift]
          exact alphabet.supported y _ (Or.inl (by dsimp [sub]; omega))
      rw [dark xs _ (by dsimp [add]; omega)]
      simp
    next row =>
      have dark := alphabet.supported a (sub p origin) (Or.inr (by dsimp [sub]; omega))
      simp [dark]

theorem word_finite (word : List Label) (origin : Point) :
    ∃ cells : List Point, finitePattern cells = alphabet.render origin word :=
  ⟨wordCells origin word,finite_wordCells word origin⟩

private theorem start_live (s : Label) (cap : starts s = true) :
    alphabet.draw s (0, 1) = true ∧ 1 < (alphabet.stride s).2 :=
  (by decide +kernel : ∀ s : Label, starts s = true →
    alphabet.draw s (0, 1) = true ∧ 1 < (alphabet.stride s).2) s cap

theorem legal_word_living (head : Label) (tail : List Label) (accepted : Legal head tail) (origin : Point) :
    alphabet.render origin (head :: tail) (add origin (0, 1)) = true := by
  have ⟨lit, row⟩ := start_live head accepted.1
  exact (alphabet.render_inside_head origin head tail (0, 1) row).trans lit

theorem legal_word_spaceship (head : Label) (tail : List Label) (accepted : Legal head tail) (origin : Point) :
    ∃ cells : List Point, cells ≠ [] ∧ finitePattern cells = alphabet.render origin (head :: tail) ∧
      returns life 3 (-1, 0) (finitePattern cells) := by
  obtain ⟨cells, picture⟩ := word_finite (head :: tail) origin
  refine ⟨cells, ?_, picture, ?_⟩
  · intro empty
    have lit := legal_word_living head tail accepted origin
    rw [← picture, empty] at lit
    contradiction
  · rw [picture]
    exact every_legal_word_returns head tail accepted origin

theorem legal_word_least_period (head : Label) (tail : List Label) (accepted : Legal head tail)
    (origin : Point) {p : Nat} (positive : 0 < p) (small : p < 3) :
    ¬ ∃ d, returns life p d (alphabet.render origin (head :: tail)) := by
  obtain ⟨cells, nonempty, picture, returnsAtThree⟩ := legal_word_spaceship head tail accepted origin
  rw [← picture]
  exact no_shorter_unit_period_three nonempty returnsAtThree positive small

-- A0 E0 F0 followed by the repeated G0 F2 G2 F1 G1 F0 cycle and G0 B2-.
private def loop : List Label := [36, 34, 40, 32, 38, 30]
private def lastCap : Label := 11

private def extension : Nat → List Label
  | 0 => [36]
  | n + 1 => loop ++ extension n

def familyWord (n : Nat) : List Label := [0, 24, 30] ++ extension n ++ [lastCap]

private theorem extension_legal (n : Nat) : TailLegal 30 (extension n ++ [lastCap]) := by
  induction n with
  | zero =>
    change edge 30 36 ∧ edge 36 11 ∧ finishes 11 = true
    decide +kernel
  | succ n ih =>
    have proof : edge 30 36 ∧ edge 36 34 ∧ edge 34 40 ∧ edge 40 32 ∧ edge 32 38 ∧ edge 38 30 := by decide
    rcases proof with ⟨a,b,c,d,e,f⟩
    change TailLegal 30 ((loop ++ extension n) ++ [lastCap])
    rw [List.append_assoc]
    exact ⟨a,b,c,d,e,f,ih⟩

theorem family_returns (n : Nat) : returns life 3 (-1, 0) (alphabet.render (0, 0) (familyWord n)) := by
  have accepted : Legal 0 (24 :: 30 :: extension n ++ [lastCap]) :=
    ⟨by decide, by decide, by decide, extension_legal n⟩
  exact every_legal_word_returns 0 _ accepted (0, 0)

private theorem height_append (a b : List Label) :
    stackHeight alphabet.stride (a ++ b) = stackHeight alphabet.stride a + stackHeight alphabet.stride b := by
  unfold stackHeight
  rw [List.map_append]
  generalize (a.map fun s => (alphabet.stride s).2) = upper
  induction upper with
  | nil => simp
  | cons x rest ih => simp [ih, Int.add_assoc]

private theorem extension_height (n : Nat) : stackHeight alphabet.stride (extension n) = 4 + 30 * (n : Int) := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [extension, height_append, ih]
    have loopHeight : stackHeight alphabet.stride loop = 30 := by decide
    rw [loopHeight]
    omega

private theorem family_height (n : Nat) : stackHeight alphabet.stride (familyWord n) = 26 + 30 * (n : Int) := by
  unfold familyWord
  rw [height_append, height_append, extension_height]
  have first : stackHeight alphabet.stride [0, 24, 30] = 17 := by decide
  have last : stackHeight alphabet.stride [lastCap] = 5 := by decide
  omega

private theorem family_bottom_living (n : Nat) :
    ∃ p, p.2 = 25 + 30 * (n : Int) ∧ alphabet.render (0,0) (familyWord n) p = true := by
  let earlier := [0, 24, 30] ++ extension n
  let lastAnchor := alphabet.afterWord (0, 0) earlier
  have row : lastAnchor.2 = 21 + 30 * (n : Int) := by
    rw [show lastAnchor = alphabet.afterWord (0,0) earlier from rfl, alphabet.afterWord_row]
    simp only [Int.zero_add, earlier, height_append, extension_height]
    have first : stackHeight alphabet.stride [0, 24, 30] = 17 := by decide
    omega
  let p := add lastAnchor (2, 4)
  refine ⟨p, ?_, ?_⟩
  · change lastAnchor.2 + 4 = 25 + 30 * (n : Int)
    omega
  · change alphabet.render (0, 0) (earlier ++ [lastCap]) p = true
    rw [alphabet.render_after_prefix _ _ _ _ (by change lastAnchor.2 ≤ lastAnchor.2 + 4; omega)]
    exact (alphabet.render_inside_head lastAnchor lastCap [] (2, 4) (by decide)).trans (by decide)

theorem family_distinct {m n : Nat} (growing : m < n) :
    alphabet.render (0, 0) (familyWord m) ≠ alphabet.render (0, 0) (familyWord n) := by
  intro equal
  obtain ⟨p, atBottom, lit⟩ := family_bottom_living n
  have dead := alphabet.render_below (0, 0) (familyWord m) p (by rw [family_height]; simp; omega)
  rw [equal, lit] at dead
  contradiction

end CVLab.Hickerson
