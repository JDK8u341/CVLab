import CVLab.SeamCounts

namespace CVLab

/-- Read the first update on the right of a vertical seam, with a supplied left column. -/
def seamReadout (rule : Rule) (line : Int → Bool) (inside : Config) (y : Int) : Bool :=
  step rule (selectSites (fun p => decide (p.1 < 0)) (fun p => line p.2) inside) (0, y)

private theorem seamReadout_formula (rule : Rule) (line : Int → Bool) (inside : Config) (y : Int) :
    seamReadout rule line inside y = rule (inside (0, y))
      (tripleCount (line (y - 1)) (line y) (line (y + 1)) +
        maskedNeighborCount (fun p => !decide (p.1 < 0)) inside (0, y)) := by
  unfold seamReadout step
  rw [neighborCount_select, seam_count_is_triple]
  rfl

/-- An isolated live target, with an optional live neighbor immediately inside the seam. -/
def seamProbe (y : Int) (extra : Bool) : Config :=
  fun p => decide (p = (0, y)) || (extra && decide (p = (1, y)))

private theorem seamProbe_count (y : Int) (extra : Bool) :
    maskedNeighborCount (fun p => !decide (p.1 < 0)) (seamProbe y extra) (0, y) = bit extra := by
  have before : y + (-1) ≠ y := by omega
  have after : y + 1 ≠ y := by omega
  cases extra <;> simp [maskedNeighborCount, moore, add, ← List.countP_eq_length_filter, List.countP_cons,
    seamProbe, before, after, bit]

private theorem seamProbe_readout (rule : Rule) (line : Int → Bool) (y : Int) (extra : Bool) :
    seamReadout rule line (seamProbe y extra) y =
      rule true (tripleCount (line (y - 1)) (line y) (line (y + 1)) + bit extra) := by
  rw [seamReadout_formula, seamProbe_count]
  simp [seamProbe]

private theorem distinguish_counts (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b : Fin 4) (same : ∀ extra : Bool, rule true (a.val + bit extra) = rule true (b.val + bit extra)) : a = b := by
  rcases supported with rfl | rfl
  · exact (by decide +kernel : ∀ a b : Fin 4,
      (∀ extra : Bool, life true (a.val + bit extra) = life true (b.val + bit extra)) → a = b) a b same
  · exact (by decide +kernel : ∀ a b : Fin 4,
      (∀ extra : Bool, highLife true (a.val + bit extra) = highLife true (b.val + bit extra)) → a = b) a b same

private theorem tripleCount_lt_four (a b c : Bool) : tripleCount a b c < 4 := by
  cases a <;> cases b <;> cases c <;> decide

/-- The two physical probes read the high bit and the xor of the two count bits. -/
theorem seam_probes_gray_code (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (line : Int → Bool) (y : Int) :
    let count := tripleCount (line (y - 1)) (line y) (line (y + 1))
    (seamReadout rule line (seamProbe y false) y, seamReadout rule line (seamProbe y true) y) =
      (count.testBit 1, Bool.xor (count.testBit 0) (count.testBit 1)) := by
  dsimp only
  rw [seamProbe_readout, seamProbe_readout]
  let count : Fin 4 := ⟨_, tripleCount_lt_four (line (y - 1)) (line y) (line (y + 1))⟩
  rcases supported with rfl | rfl
  · exact (by decide +kernel : ∀ c : Fin 4,
      (life true (c.val + bit false), life true (c.val + bit true)) =
        (c.val.testBit 1, Bool.xor (c.val.testBit 0) (c.val.testBit 1))) count
  · exact (by decide +kernel : ∀ c : Fin 4,
      (highLife true (c.val + bit false), highLife true (c.val + bit true)) =
        (c.val.testBit 1, Bool.xor (c.val.testBit 0) (c.val.testBit 1))) count

/-- The integer signature is exactly the one-step contextual observation quotient at the seam. -/
theorem seam_contextual_iff_counts (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b : Int → Bool) (sites : List Int) :
    (∀ inside y, y ∈ sites → seamReadout rule a inside y = seamReadout rule b inside y) ↔
    (∀ y ∈ sites, tripleCount (a (y - 1)) (a y) (a (y + 1)) =
      tripleCount (b (y - 1)) (b y) (b (y + 1))) := by
  constructor
  · intro same y inSites
    let left : Fin 4 := ⟨_, tripleCount_lt_four (a (y - 1)) (a y) (a (y + 1))⟩
    let right : Fin 4 := ⟨_, tripleCount_lt_four (b (y - 1)) (b y) (b (y + 1))⟩
    apply congrArg Fin.val (distinguish_counts rule supported left right ?_)
    intro extra
    simpa only [seamProbe_readout] using same (seamProbe y extra) y inSites
  · intro counts inside y inSites
    rw [seamReadout_formula, seamReadout_formula, counts y inSites]

/-- Every exact code for this observation problem distinguishes all distinct signatures. -/
theorem seam_code_refines_counts {Code : Type} (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (encode : (Int → Bool) → Code) (sites : List Int)
    (valid : ∀ a b, encode a = encode b →
      ∀ inside y, y ∈ sites → seamReadout rule a inside y = seamReadout rule b inside y)
    (a b : Int → Bool) (same : encode a = encode b) (y : Int) (inside : y ∈ sites) :
    tripleCount (a (y - 1)) (a y) (a (y + 1)) = tripleCount (b (y - 1)) (b y) (b (y + 1)) :=
  (seam_contextual_iff_counts rule supported a b sites).mp (valid a b same) y inside

end CVLab
