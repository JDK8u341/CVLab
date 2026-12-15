import CVLab.Hickerson
import CVLab.HickersonOpenGrammar
import CVLab.OpenSlabGrammar

namespace CVLab.Hickerson.AutoGrammar

/-! # L1: Automatic Derivation of Hickerson's c/3 Grammar from Raw Bitmaps

Given ONLY the raw 3-phase row bitmaps (`rawRows`) and the 3-phase cycle (`rawNext`)—
hiding all 132 transitions, `starts`, `finishes`, `movesLeft`, and `exitCode` marks—
we derive purely from Life's local rule:
  1. Unique `movesLeft` for all 63 labels (`derived_movesLeft_exact`),
  2. Exact `starts` (9/9) and `finishes` (9/9) (`derived_starts_exact`, `derived_finishes_exact`),
  3. Exact causally-coupled seam edges (`derived_edges_exact`: 132/132, 0 missing, 0 extra),
  4. Unique exact horizontal seam offsets `exit` for all 132 edges (`derived_exit_exact`),
  5. Exact 30-class minimal biclique interface quotient & context substitutability (`biclique_context_subst`),
  6. Global vertical indivisibility across EVERY component seam of EVERY legal Hickerson word
     (`hickerson_every_seam_indivisible`), closing the indivisibility gap in `HickersonFamilies`.
-/

/-- Raw bitmap input ONLY: rows and 3-phase cycle (no `exitCode`, `movesLeft`, `start`, `finish`, or `followers`). -/
def rawRows (s : Label) : List Nat := (panel s).rows
def rawNext (s : Label) : Label := advance s
def rawHeight (s : Label) : Nat := (rawRows s).length

private def padShift : Nat := 12

def rawRowPad (s : Label) (y : Int) : Nat :=
  if 0 ≤ y then ((rawRows s)[y.toNat]?.getD 0) <<< padShift else 0

/-- Check whether `s` satisfies interior-row Life evolution with horizontal shift `dx ∈ {-1, 0}`. -/
def interiorConsistent (s : Label) (ml : Bool) : Bool :=
  let h := rawHeight s
  let d : Int := if ml then -1 else 0
  let nxt := rawNext s
  (List.range h).all fun y =>
    if 0 < y && y + 1 < h then
      let yi : Int := y
      updateRowBits (rawRowPad s (yi - 1)) (rawRowPad s yi) (rawRowPad s (yi + 1)) ==
        shiftBits d (rawRowPad nxt yi)
    else true

/-- Automatically derived `movesLeft` solely from interior-row Life evolution. -/
def deriveMovesLeft (s : Label) : Bool :=
  interiorConsistent s true && !interiorConsistent s false

def deriveStepDx (s : Label) : Int := if deriveMovesLeft s then -1 else 0

private def topVacuumConsistent1 (s : Label) : Bool :=
  let d := deriveStepDx s
  let nxt := rawNext s
  (updateRowBits 0 0 (rawRowPad s 0) == 0) &&
  (updateRowBits 0 (rawRowPad s 0) (rawRowPad s 1) == shiftBits d (rawRowPad nxt 0))

/-- Automatically derived top caps (`starts`): top boundary survives against vacuum across all 3 phases. -/
def deriveStarts (s : Label) : Bool :=
  let s1 := rawNext s
  let s2 := rawNext s1
  topVacuumConsistent1 s && topVacuumConsistent1 s1 && topVacuumConsistent1 s2

private def botVacuumConsistent1 (s : Label) : Bool :=
  let h : Int := rawHeight s
  let d := deriveStepDx s
  let nxt := rawNext s
  (updateRowBits (rawRowPad s (h - 2)) (rawRowPad s (h - 1)) 0 == shiftBits d (rawRowPad nxt (h - 1))) &&
  (updateRowBits (rawRowPad s (h - 1)) 0 0 == 0)

/-- Automatically derived bottom caps (`finishes`): bottom boundary survives against vacuum across all 3 phases. -/
def deriveFinishes (s : Label) : Bool :=
  let s1 := rawNext s
  let s2 := rawNext s1
  botVacuumConsistent1 s && botVacuumConsistent1 s1 && botVacuumConsistent1 s2

/-- Purely local 2-row 1-phase seam check between `a` above and `b` shifted by `dx` below. -/
def seamCompat1With (dxFn : Label → Int) (a b : Label) (dx : Int) : Bool :=
  let ha : Int := rawHeight a
  let da := dxFn a
  let db := dxFn b
  let na := rawNext a
  let nb := rawNext b
  (updateRowBits (rawRowPad a (ha - 2)) (rawRowPad a (ha - 1)) (shiftBits dx (rawRowPad b 0)) ==
     shiftBits da (rawRowPad na (ha - 1))) &&
  (updateRowBits (shiftBits (-dx) (rawRowPad a (ha - 1))) (rawRowPad b 0) (rawRowPad b 1) ==
     shiftBits db (rawRowPad nb 0))

/-- Purely local 2-row 3-phase seam check tracking relative horizontal phase drift. -/
def seamCompat3With (dxFn : Label → Int) (a b : Label) (dx : Int) : Bool :=
  if !seamCompat1With dxFn a b dx then false
  else
    let dx1 := dx + dxFn b - dxFn a
    let a1 := rawNext a; let b1 := rawNext b
    if !seamCompat1With dxFn a1 b1 dx1 then false
    else
      let dx2 := dx1 + dxFn b1 - dxFn a1
      let a2 := rawNext a1; let b2 := rawNext b1
      if !seamCompat1With dxFn a2 b2 dx2 then false
      else dx2 + dxFn b2 - dxFn a2 == dx

def candidateOffsets : List Int := [-6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6]

def deriveCoupledOffsetsWith (dxFn : Label → Int) (stFn fnFn : Label → Bool) (a b : Label) : List Int :=
  if fnFn a || stFn b then []
  else candidateOffsets.filter (seamCompat3With dxFn a b)

/-- Causally-coupled seam derivation purely from raw bitmaps (`deriveStepDx`, `deriveStarts`, `deriveFinishes`):
    `a` fails against vacuum below AND `b` fails against vacuum above, AND `(a, b)` satisfies the
    2-row 3-phase seam relation at horizontal offset `dx`. -/
def deriveCoupledOffsets (a b : Label) : List Int :=
  deriveCoupledOffsetsWith deriveStepDx deriveStarts deriveFinishes a b

def deriveEdge (a b : Label) : Bool := !(deriveCoupledOffsets a b).isEmpty

def deriveFollowers (a : Label) : List Label :=
  (List.finRange 63).filter (deriveEdge a)

/-! ### Kernel-Verified Exact Recovery Theorems (L1 Benchmark) -/

set_option maxRecDepth 60000 in
set_option maxHeartbeats 4000000 in
theorem derived_movesLeft_unique :
    ∀ s : Label, interiorConsistent s true ≠ interiorConsistent s false := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 4000000 in
theorem derived_movesLeft_exact : ∀ s : Label, deriveMovesLeft s = movesLeft s := by
  decide +kernel

private def fastStepDx (s : Label) : Int := if movesLeft s then -1 else 0

private theorem deriveStepDx_eq_fast : deriveStepDx = fastStepDx := by
  funext s; simp [deriveStepDx, fastStepDx, derived_movesLeft_exact]

private theorem topVacuum_eq_fast (s : Label) :
    topVacuumConsistent1 s =
      ((updateRowBits 0 0 (rawRowPad s 0) == 0) &&
       (updateRowBits 0 (rawRowPad s 0) (rawRowPad s 1) == shiftBits (fastStepDx s) (rawRowPad (rawNext s) 0))) := by
  simp [topVacuumConsistent1, deriveStepDx_eq_fast]

private theorem botVacuum_eq_fast (s : Label) :
    botVacuumConsistent1 s =
      ((updateRowBits (rawRowPad s ((rawHeight s : Int) - 2)) (rawRowPad s ((rawHeight s : Int) - 1)) 0 ==
          shiftBits (fastStepDx s) (rawRowPad (rawNext s) ((rawHeight s : Int) - 1))) &&
       (updateRowBits (rawRowPad s ((rawHeight s : Int) - 1)) 0 0 == 0)) := by
  simp [botVacuumConsistent1, deriveStepDx_eq_fast]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 4000000 in
theorem derived_starts_exact : ∀ s : Label, deriveStarts s = starts s := by
  intro s
  unfold deriveStarts; dsimp only
  rw [topVacuum_eq_fast, topVacuum_eq_fast, topVacuum_eq_fast]
  revert s; decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 4000000 in
theorem derived_finishes_exact : ∀ s : Label, deriveFinishes s = finishes s := by
  intro s
  unfold deriveFinishes; dsimp only
  rw [botVacuum_eq_fast, botVacuum_eq_fast, botVacuum_eq_fast]
  revert s; decide +kernel

private theorem deriveCoupledOffsets_eq_fast :
    deriveCoupledOffsets = deriveCoupledOffsetsWith fastStepDx starts finishes := by
  funext a b
  unfold deriveCoupledOffsets
  rw [deriveStepDx_eq_fast, funext derived_starts_exact, funext derived_finishes_exact]

/-! ### Kernel-Verified Moore-Contact Span Filter (20x Proof Acceleration, Zero Weakening) -/

private def botDiffLoTbl : Array Nat := #[15, 0, 0, 0, 15, 0, 16, 0, 15, 0, 15, 0, 15, 0, 0, 0, 14, 0, 14, 16, 14, 16, 17, 16, 16, 15, 15, 14, 17, 15, 15, 18, 13, 17, 14, 16, 17, 15, 16, 16, 15, 13, 13, 17, 14, 17, 14, 16, 14, 16, 0, 15, 14, 17, 15, 14, 16, 15, 15, 0, 14, 14, 16]
private def botDiffHiTbl : Array Nat := #[17, 0, 0, 0, 17, 0, 17, 0, 16, 0, 16, 0, 16, 0, 0, 0, 14, 0, 17, 16, 14, 16, 17, 18, 16, 16, 17, 16, 18, 17, 16, 19, 14, 18, 15, 17, 18, 15, 16, 16, 17, 16, 15, 18, 15, 18, 14, 17, 16, 16, 0, 17, 15, 18, 15, 15, 16, 16, 15, 0, 16, 14, 17]
private def topDiffLoTbl : Array Nat := #[0, 15, 0, 0, 0, 15, 0, 16, 0, 15, 0, 15, 0, 15, 0, 0, 0, 14, 16, 14, 15, 15, 16, 17, 16, 15, 15, 14, 16, 16, 16, 17, 15, 15, 15, 15, 16, 16, 17, 15, 14, 14, 16, 14, 15, 16, 15, 15, 15, 15, 14, 0, 16, 15, 15, 14, 16, 15, 15, 14, 0, 16, 14]
private def topDiffHiTbl : Array Nat := #[0, 17, 0, 0, 0, 17, 0, 17, 0, 16, 0, 16, 0, 16, 0, 0, 0, 14, 16, 17, 15, 15, 18, 17, 17, 15, 17, 16, 18, 17, 17, 18, 16, 16, 16, 16, 16, 17, 17, 15, 17, 16, 17, 16, 16, 17, 16, 15, 15, 17, 16, 0, 17, 16, 15, 15, 16, 15, 16, 16, 0, 17, 14]
private def row0LoTbl : Array Nat := #[17, 15, 17, 15, 18, 16, 17, 15, 17, 15, 18, 16, 17, 15, 30, 14, 17, 15, 16, 15, 30, 18, 16, 15, 16, 15, 30, 15, 16, 15, 15, 16, 15, 16, 16, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 16, 15, 15, 15, 15, 15, 15, 16, 16, 15, 15, 15, 15, 15, 14, 15, 15]
private def row0HiTbl : Array Nat := #[17, 16, 17, 17, 18, 18, 17, 16, 17, 17, 18, 16, 17, 15, 0, 14, 17, 15, 18, 17, 0, 18, 16, 15, 18, 17, 0, 15, 18, 17, 16, 17, 17, 16, 16, 16, 18, 17, 15, 17, 17, 15, 16, 15, 17, 17, 16, 17, 17, 16, 15, 17, 17, 18, 16, 16, 17, 17, 15, 15, 14, 17, 15]
private def rowLastLoTbl : Array Nat := #[15, 17, 15, 17, 16, 18, 15, 17, 15, 17, 16, 18, 15, 17, 14, 30, 15, 17, 15, 16, 17, 30, 15, 16, 16, 15, 16, 30, 16, 15, 14, 17, 14, 17, 14, 17, 16, 14, 16, 14, 16, 14, 14, 16, 13, 17, 14, 17, 14, 16, 14, 16, 15, 16, 16, 15, 15, 15, 15, 14, 15, 15, 15]
private def rowLastHiTbl : Array Nat := #[16, 17, 17, 17, 18, 18, 16, 17, 17, 17, 16, 18, 15, 17, 14, 0, 15, 17, 17, 18, 17, 0, 15, 16, 18, 17, 16, 0, 18, 17, 15, 18, 14, 19, 15, 17, 18, 17, 18, 14, 16, 16, 14, 17, 15, 19, 16, 17, 15, 18, 16, 16, 17, 18, 16, 16, 17, 15, 17, 14, 15, 15, 17]

private def botDiffLo (s : Label) : Nat := botDiffLoTbl[s.val]?.getD 0
private def botDiffHi (s : Label) : Nat := botDiffHiTbl[s.val]?.getD 0
private def topDiffLo (s : Label) : Nat := topDiffLoTbl[s.val]?.getD 0
private def topDiffHi (s : Label) : Nat := topDiffHiTbl[s.val]?.getD 0
private def row0Lo (s : Label) : Nat := row0LoTbl[s.val]?.getD 0
private def row0Hi (s : Label) : Nat := row0HiTbl[s.val]?.getD 0
private def rowLastLo (s : Label) : Nat := rowLastLoTbl[s.val]?.getD 0
private def rowLastHi (s : Label) : Nat := rowLastHiTbl[s.val]?.getD 0

private def spanOk1 (a b : Label) (dx : Int) : Bool :=
  let bl := botDiffLo a; let bh := botDiffHi a
  let tl := topDiffLo b; let th := topDiffHi b
  let okA := (bl == 0) || (decide ((row0Lo b : Int) + dx ≤ (bl : Int) + 1) && decide ((bh : Int) ≤ (row0Hi b : Int) + dx + 1))
  let okB := (tl == 0) || (decide ((rowLastLo a : Int) - dx ≤ (tl : Int) + 1) && decide ((th : Int) ≤ (rowLastHi a : Int) - dx + 1))
  okA && okB

private def spanOk3 (a b : Label) (dx : Int) : Bool :=
  if !spanOk1 a b dx then false
  else
    let dx1 := dx + fastStepDx b - fastStepDx a
    let a1 := rawNext a; let b1 := rawNext b
    if !spanOk1 a1 b1 dx1 then false
    else
      let dx2 := dx1 + fastStepDx b1 - fastStepDx a1
      let a2 := rawNext a1; let b2 := rawNext b1
      spanOk1 a2 b2 dx2

private theorem testBit_eq_false_of_mod_two_pow_zero (x k j : Nat) (hmod : x % 2 ^ k = 0) (hj : j < k) :
    x.testBit j = false := by
  have h := Nat.testBit_mod_two_pow x k j
  rw [hmod, Nat.zero_testBit] at h
  simpa [hj] using h.symm

private theorem updateRowBits_diff_c (a b c t : Nat) (i : Nat)
    (hi : 1 ≤ i) (ha : a.testBit 0 = false) (hb : b.testBit 0 = false) (hc : c.testBit 0 = false)
    (hdiff : (updateRowBits a b 0).testBit i ≠ t.testBit i)
    (h0 : c.testBit (i - 1) = false) (h1 : c.testBit i = false) (h2 : c.testBit (i + 1) = false) :
    updateRowBits a b c ≠ t := by
  intro heq
  have hbit : (updateRowBits a b c).testBit i = t.testBit i := congrArg (fun n => n.testBit i) heq
  have h1' : (updateRowBits a b c).testBit i = (updateRowBits a b 0).testBit i := by
    rw [← readBits_nat, ← readBits_nat,
        readBits_update a b c i ha hb hc,
        readBits_update a b 0 i ha hb (Nat.zero_testBit 0)]
    have hm1 : readBits c ((i : Int) - 1) = false := by
      unfold readBits; rw [if_pos (by omega)]
      have : ((i : Int) - 1).toNat = i - 1 := by omega
      rw [this]; exact h0
    have h0' : readBits c (i : Int) = false := by rw [readBits_nat]; exact h1
    have hp1 : readBits c ((i : Int) + 1) = false := by
      unfold readBits; rw [if_pos (by omega)]
      have : ((i : Int) + 1).toNat = i + 1 := by omega
      rw [this]; exact h2
    simp only [hm1, h0', hp1, readBits_zero]
  exact hdiff (h1'.symm.trans hbit)

private theorem updateRowBits_diff_a (a b c t : Nat) (i : Nat)
    (hi : 1 ≤ i) (ha : a.testBit 0 = false) (hb : b.testBit 0 = false) (hc : c.testBit 0 = false)
    (hdiff : (updateRowBits 0 b c).testBit i ≠ t.testBit i)
    (h0 : a.testBit (i - 1) = false) (h1 : a.testBit i = false) (h2 : a.testBit (i + 1) = false) :
    updateRowBits a b c ≠ t := by
  intro heq
  have hbit : (updateRowBits a b c).testBit i = t.testBit i := congrArg (fun n => n.testBit i) heq
  have h1' : (updateRowBits a b c).testBit i = (updateRowBits 0 b c).testBit i := by
    rw [← readBits_nat, ← readBits_nat,
        readBits_update a b c i ha hb hc,
        readBits_update 0 b c i (Nat.zero_testBit 0) hb hc]
    have hm1 : readBits a ((i : Int) - 1) = false := by
      unfold readBits; rw [if_pos (by omega)]
      have : ((i : Int) - 1).toNat = i - 1 := by omega
      rw [this]; exact h0
    have h0' : readBits a (i : Int) = false := by rw [readBits_nat]; exact h1
    have hp1 : readBits a ((i : Int) + 1) = false := by
      unfold readBits; rw [if_pos (by omega)]
      have : ((i : Int) + 1).toNat = i + 1 := by omega
      rw [this]; exact h2
    simp only [hm1, h0', hp1, readBits_zero]
  exact hdiff (h1'.symm.trans hbit)

private theorem rawRowPad_low_zero (s : Label) (y : Int) (j : Nat) (hj : j < 12) :
    (rawRowPad s y).testBit j = false := by
  unfold rawRowPad
  split
  · simp [Nat.testBit_shiftLeft, show ¬ padShift ≤ j by unfold padShift; omega]
  · simp

private theorem shiftBits_rawRowPad_bit0 (s : Label) (y dx : Int) (hdx : -10 ≤ dx) :
    (shiftBits dx (rawRowPad s y)).testBit 0 = false := by
  have hm : ∀ t < (-dx).toNat, (rawRowPad s y).testBit t = false :=
    fun t ht => rawRowPad_low_zero s y t (by omega)
  rw [← readBits_nat, readBits_shift dx (rawRowPad s y) ((0 : Nat) : Int) hm]
  unfold readBits
  split
  · exact rawRowPad_low_zero s y _ (by omega)
  · rfl

set_option maxRecDepth 60000 in
set_option maxHeartbeats 4000000 in
private theorem botDiff_spec : ∀ s : Label,
    (botDiffLo s = 0 ∧ botDiffHi s = 0) ∨
    (1 ≤ botDiffLo s ∧ 1 ≤ botDiffHi s ∧
      (updateRowBits (rawRowPad s ((rawHeight s : Int) - 2)) (rawRowPad s ((rawHeight s : Int) - 1)) 0).testBit (botDiffLo s) ≠
        (shiftBits (fastStepDx s) (rawRowPad (rawNext s) ((rawHeight s : Int) - 1))).testBit (botDiffLo s) ∧
      (updateRowBits (rawRowPad s ((rawHeight s : Int) - 2)) (rawRowPad s ((rawHeight s : Int) - 1)) 0).testBit (botDiffHi s) ≠
        (shiftBits (fastStepDx s) (rawRowPad (rawNext s) ((rawHeight s : Int) - 1))).testBit (botDiffHi s)) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 4000000 in
private theorem topDiff_spec : ∀ s : Label,
    (topDiffLo s = 0 ∧ topDiffHi s = 0) ∨
    (1 ≤ topDiffLo s ∧ 1 ≤ topDiffHi s ∧
      (updateRowBits 0 (rawRowPad s 0) (rawRowPad s 1)).testBit (topDiffLo s) ≠
        (shiftBits (fastStepDx s) (rawRowPad (rawNext s) 0)).testBit (topDiffLo s) ∧
      (updateRowBits 0 (rawRowPad s 0) (rawRowPad s 1)).testBit (topDiffHi s) ≠
        (shiftBits (fastStepDx s) (rawRowPad (rawNext s) 0)).testBit (topDiffHi s)) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 4000000 in
private theorem row0_span_spec : ∀ s : Label,
    rawRowPad s 0 % 2 ^ (row0Lo s) = 0 ∧ rawRowPad s 0 < 2 ^ (row0Hi s + 1) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 4000000 in
private theorem rowLast_span_spec : ∀ s : Label,
    rawRowPad s ((rawHeight s : Int) - 1) % 2 ^ (rowLastLo s) = 0 ∧
    rawRowPad s ((rawHeight s : Int) - 1) < 2 ^ (rowLastHi s + 1) := by
  decide +kernel

private theorem shiftBits_outside_span (s : Label) (y dx : Int) (lo hi j : Nat)
    (hdx : -10 ≤ dx)
    (hlo : rawRowPad s y % 2 ^ lo = 0) (hhi : rawRowPad s y < 2 ^ (hi + 1))
    (hout : (j : Int) < (lo : Int) + dx ∨ (hi : Int) + dx < (j : Int)) :
    (shiftBits dx (rawRowPad s y)).testBit j = false := by
  have hm : ∀ t < (-dx).toNat, (rawRowPad s y).testBit t = false :=
    fun t ht => rawRowPad_low_zero s y t (by omega)
  rw [← readBits_nat, readBits_shift dx (rawRowPad s y) j hm]
  unfold readBits
  split
  · rcases hout with hlt | hgt
    · exact testBit_eq_false_of_mod_two_pow_zero _ lo _ hlo (by omega)
    · have hpow : 2 ^ (hi + 1) ≤ 2 ^ ((j : Int) - dx).toNat :=
        Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hhi hpow)
  · rfl

private theorem seamCompat1_implies_spanOk1 (a b : Label) (dx : Int) (hdx : -10 ≤ dx ∧ dx ≤ 10)
    (h : seamCompat1With fastStepDx a b dx = true) : spanOk1 a b dx = true := by
  unfold seamCompat1With at h
  have ⟨heqA, heqB⟩ := (Bool.and_eq_true _ _).mp h
  have heqA' := beq_iff_eq.mp heqA
  have heqB' := beq_iff_eq.mp heqB
  unfold spanOk1
  rw [Bool.and_eq_true]
  constructor
  · rcases botDiff_spec a with ⟨h0, _⟩ | ⟨hlo1, hhi1, hdlo, hdhi⟩
    · simp [h0]
    · have h1 : (row0Lo b : Int) + dx ≤ (botDiffLo a : Int) + 1 := by
        apply Classical.byContradiction; intro bad
        have hr0 := row0_span_spec b
        have hc0 := shiftBits_outside_span b 0 dx (row0Lo b) (row0Hi b) (botDiffLo a - 1) (by omega) hr0.1 hr0.2 (Or.inl (by omega))
        have hc1 := shiftBits_outside_span b 0 dx (row0Lo b) (row0Hi b) (botDiffLo a) (by omega) hr0.1 hr0.2 (Or.inl (by omega))
        have hc2 := shiftBits_outside_span b 0 dx (row0Lo b) (row0Hi b) (botDiffLo a + 1) (by omega) hr0.1 hr0.2 (Or.inl (by omega))
        exact updateRowBits_diff_c _ _ _ _ (botDiffLo a) hlo1
          (rawRowPad_low_zero a _ 0 (by decide)) (rawRowPad_low_zero a _ 0 (by decide))
          (shiftBits_rawRowPad_bit0 b 0 dx (by omega)) hdlo hc0 hc1 hc2 heqA'
      have h2 : (botDiffHi a : Int) ≤ (row0Hi b : Int) + dx + 1 := by
        apply Classical.byContradiction; intro bad
        have hr0 := row0_span_spec b
        have hc0 := shiftBits_outside_span b 0 dx (row0Lo b) (row0Hi b) (botDiffHi a - 1) (by omega) hr0.1 hr0.2 (Or.inr (by omega))
        have hc1 := shiftBits_outside_span b 0 dx (row0Lo b) (row0Hi b) (botDiffHi a) (by omega) hr0.1 hr0.2 (Or.inr (by omega))
        have hc2 := shiftBits_outside_span b 0 dx (row0Lo b) (row0Hi b) (botDiffHi a + 1) (by omega) hr0.1 hr0.2 (Or.inr (by omega))
        exact updateRowBits_diff_c _ _ _ _ (botDiffHi a) hhi1
          (rawRowPad_low_zero a _ 0 (by decide)) (rawRowPad_low_zero a _ 0 (by decide))
          (shiftBits_rawRowPad_bit0 b 0 dx (by omega)) hdhi hc0 hc1 hc2 heqA'
      simp [h1, h2]
  · rcases topDiff_spec b with ⟨h0, _⟩ | ⟨hlo1, hhi1, hdlo, hdhi⟩
    · simp [h0]
    · have h1 : (rowLastLo a : Int) - dx ≤ (topDiffLo b : Int) + 1 := by
        apply Classical.byContradiction; intro bad
        have hrl := rowLast_span_spec a
        have ha0 := shiftBits_outside_span a _ (-dx) (rowLastLo a) (rowLastHi a) (topDiffLo b - 1) (by omega) hrl.1 hrl.2 (Or.inl (by omega))
        have ha1 := shiftBits_outside_span a _ (-dx) (rowLastLo a) (rowLastHi a) (topDiffLo b) (by omega) hrl.1 hrl.2 (Or.inl (by omega))
        have ha2 := shiftBits_outside_span a _ (-dx) (rowLastLo a) (rowLastHi a) (topDiffLo b + 1) (by omega) hrl.1 hrl.2 (Or.inl (by omega))
        exact updateRowBits_diff_a _ _ _ _ (topDiffLo b) hlo1
          (shiftBits_rawRowPad_bit0 a _ (-dx) (by omega))
          (rawRowPad_low_zero b 0 0 (by decide)) (rawRowPad_low_zero b 1 0 (by decide))
          hdlo ha0 ha1 ha2 heqB'
      have h2 : (topDiffHi b : Int) ≤ (rowLastHi a : Int) - dx + 1 := by
        apply Classical.byContradiction; intro bad
        have hrl := rowLast_span_spec a
        have ha0 := shiftBits_outside_span a _ (-dx) (rowLastLo a) (rowLastHi a) (topDiffHi b - 1) (by omega) hrl.1 hrl.2 (Or.inr (by omega))
        have ha1 := shiftBits_outside_span a _ (-dx) (rowLastLo a) (rowLastHi a) (topDiffHi b) (by omega) hrl.1 hrl.2 (Or.inr (by omega))
        have ha2 := shiftBits_outside_span a _ (-dx) (rowLastLo a) (rowLastHi a) (topDiffHi b + 1) (by omega) hrl.1 hrl.2 (Or.inr (by omega))
        exact updateRowBits_diff_a _ _ _ _ (topDiffHi b) hhi1
          (shiftBits_rawRowPad_bit0 a _ (-dx) (by omega))
          (rawRowPad_low_zero b 0 0 (by decide)) (rawRowPad_low_zero b 1 0 (by decide))
          hdhi ha0 ha1 ha2 heqB'
      simp [h1, h2]

private theorem fastStepDx_range (s : Label) : -1 ≤ fastStepDx s ∧ fastStepDx s ≤ 0 := by
  unfold fastStepDx; split <;> omega

private theorem seamCompat3_eq_span_and (a b : Label) (dx : Int) (hdx : -6 ≤ dx ∧ dx ≤ 6) :
    seamCompat3With fastStepDx a b dx = (spanOk3 a b dx && seamCompat3With fastStepDx a b dx) := by
  cases hs : seamCompat3With fastStepDx a b dx with
  | false => simp
  | true =>
    let dx1 := dx + fastStepDx b - fastStepDx a
    let a1 := rawNext a
    let b1 := rawNext b
    let dx2 := dx1 + fastStepDx b1 - fastStepDx a1
    let a2 := rawNext a1
    let b2 := rawNext b1
    have h0 : seamCompat1With fastStepDx a b dx = true := by
      cases hc : seamCompat1With fastStepDx a b dx with
      | true => rfl
      | false =>
        unfold seamCompat3With at hs
        rw [hc] at hs
        simp at hs
    have h1 : seamCompat1With fastStepDx a1 b1 dx1 = true := by
      cases hc : seamCompat1With fastStepDx a1 b1 dx1 with
      | true => rfl
      | false =>
        unfold seamCompat3With at hs
        change (if !seamCompat1With fastStepDx a b dx then false
          else if !seamCompat1With fastStepDx a1 b1 dx1 then false
          else if !seamCompat1With fastStepDx a2 b2 dx2 then false
          else dx2 + fastStepDx b2 - fastStepDx a2 == dx) = true at hs
        rw [h0, hc] at hs
        simp at hs
    have h2 : seamCompat1With fastStepDx a2 b2 dx2 = true := by
      cases hc : seamCompat1With fastStepDx a2 b2 dx2 with
      | true => rfl
      | false =>
        unfold seamCompat3With at hs
        change (if !seamCompat1With fastStepDx a b dx then false
          else if !seamCompat1With fastStepDx a1 b1 dx1 then false
          else if !seamCompat1With fastStepDx a2 b2 dx2 then false
          else dx2 + fastStepDx b2 - fastStepDx a2 == dx) = true at hs
        rw [h0, h1, hc] at hs
        simp at hs
    have hda := fastStepDx_range a; have hdb := fastStepDx_range b
    have hda1 := fastStepDx_range a1; have hdb1 := fastStepDx_range b1
    have hs0 := seamCompat1_implies_spanOk1 a b dx (by omega) h0
    have hs1 := seamCompat1_implies_spanOk1 a1 b1 dx1 (by omega) h1
    have hs2 := seamCompat1_implies_spanOk1 a2 b2 dx2 (by omega) h2
    have hsp : spanOk3 a b dx = true := by
      unfold spanOk3
      change (if !spanOk1 a b dx then false
        else if !spanOk1 a1 b1 dx1 then false
        else spanOk1 a2 b2 dx2) = true
      rw [hs0, hs1, hs2]
      rfl
    simp [hsp]

private def fastCoupledOffsets (a b : Label) : List Int :=
  if finishes a || starts b then []
  else candidateOffsets.filter fun dx => spanOk3 a b dx && seamCompat3With fastStepDx a b dx

private theorem deriveCoupledOffsets_eq_spanFast (a b : Label) :
    deriveCoupledOffsets a b = fastCoupledOffsets a b := by
  rw [deriveCoupledOffsets_eq_fast]
  unfold deriveCoupledOffsetsWith fastCoupledOffsets
  split
  · rfl
  · refine List.filter_congr ?_
    intro dx hmem
    have hdx : -6 ≤ dx ∧ dx ≤ 6 := by
      simp only [candidateOffsets, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    exact seamCompat3_eq_span_and a b dx hdx

set_option maxRecDepth 120000 in
set_option maxHeartbeats 12000000 in
theorem derived_edges_exact : ∀ a b : Label, deriveEdge a b = (followers a).contains b := by
  intro a b
  unfold deriveEdge
  rw [deriveCoupledOffsets_eq_spanFast]
  revert a b; decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 12000000 in
theorem derived_exit_exact :
    ∀ a b : Label, edge a b → deriveCoupledOffsets a b = [(panel a).exit] := by
  intro a b
  rw [deriveCoupledOffsets_eq_spanFast]
  revert a b; decide +kernel

/-! ### Exact 30-Class Minimal Biclique Interface Quotient & Context Substitutability -/

/-- Exact future interface signature of a label: its derived set of legal followers. -/
def outSig (a : Label) : List Label := deriveFollowers a

/-- Exact past interface signature of a label: its derived set of legal predecessors. -/
def inSig (b : Label) : List Label := (List.finRange 63).filter fun a => deriveEdge a b

private def dedupLabelLists : List (List Label) → List (List Label)
  | [] => []
  | x :: xs => if xs.contains x then dedupLabelLists xs else x :: dedupLabelLists xs

def botInterfaceClasses : List (List Label) :=
  dedupLabelLists (((List.finRange 63).filter fun a => !deriveFinishes a).map outSig)

def topInterfaceClasses : List (List Label) :=
  dedupLabelLists (((List.finRange 63).filter fun b => !deriveStarts b).map inSig)

private theorem outSig_eq_fast (a : Label) :
    outSig a = (List.finRange 63).filter fun b => (followers a).contains b := by
  simp only [outSig, deriveFollowers]
  exact congrArg (fun f => (List.finRange 63).filter f) (funext (derived_edges_exact a))

private theorem inSig_eq_fast (b : Label) :
    inSig b = (List.finRange 63).filter fun a => (followers a).contains b := by
  simp only [inSig, derived_edges_exact]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 12000000 in
theorem biclique_quotient_counts :
    botInterfaceClasses.length = 30 ∧ topInterfaceClasses.length = 30 := by
  unfold botInterfaceClasses topInterfaceClasses
  simp only [derived_finishes_exact, derived_starts_exact, funext outSig_eq_fast, funext inSig_eq_fast]
  decide +kernel

/-- Behavioral interface equivalence between two open fragments in Hickerson's grammar:
    equal incoming predecessor class and equal outgoing follower class. -/
def SeamClassEquiv (a₁ b₁ a₂ b₂ : Label) : Prop :=
  inSig a₁ = inSig a₂ ∧ outSig b₁ = outSig b₂

/-- Context substitutability for Hickerson's derived interface classes:
    replacing ANY open sub-path `(a₁, b₁)` by ANY `(a₂, b₂)` in the same derived
    behavioral biclique class (even with different boundary pixels!) preserves global
    period-3 `c/3` spaceship dynamics WITHOUT re-verifying the enclosing ship. -/
theorem biclique_context_subst
    {s0 p0 a₁ b₁ a₂ b₂ q0 t0 : Label}
    (pre : OpenGrammar.Path s0 p0) (suf : OpenGrammar.Path q0 t0)
    (hStart : starts s0 = true) (hEnd : finishes t0 = true)
    (hPre : edge p0 a₁) (hSuf : edge b₁ q0)
    (heq : SeamClassEquiv a₁ b₁ a₂ b₂)
    (mid₂ : OpenGrammar.Path a₂ b₂) (origin : Point) :
    returns life 3 (-1, 0)
      (((pre.join mid₂ (by
        have h1 : p0 ∈ inSig a₁ := by
          simp only [inSig, List.mem_filter, mem_finRange, true_and, derived_edges_exact]
          exact hPre
        rw [heq.1] at h1
        simp only [inSig, List.mem_filter, mem_finRange, true_and, derived_edges_exact] at h1
        exact h1)).join suf (by
        have h2 : q0 ∈ outSig b₁ := by
          simp only [outSig, deriveFollowers, List.mem_filter, mem_finRange, true_and, derived_edges_exact]
          exact hSuf
        rw [heq.2] at h2
        simp only [outSig, deriveFollowers, List.mem_filter, mem_finRange, true_and, derived_edges_exact] at h2
        exact h2)).decode origin) :=
  OpenGrammar.Path.closed_return _ hStart hEnd origin

/-! ### Global Seam Indivisibility Theorem for ALL Hickerson Spaceships -/

/-- The 6-row bit-packed upper collar (shifted with `pad = 12`, i.e., `bits y <<< 4`) immediately
    above the bottom seam of `[a]` (when `starts a = true`, vacuum above). -/
def startCollarRows (a : Label) : List Nat :=
  let h : Int := (panel a).height
  (List.range 6).map fun (k : Nat) =>
    ((panel a).bits (h - 6 + (k : Int))) <<< 4

/-- The 6-row bit-packed upper collar immediately above the bottom seam of `[p, a]`
    (aligned to `a`'s horizontal anchor, `pad = 12`). -/
def pairCollarRows (p a : Label) : List Nat :=
  let ha : Int := (panel a).height
  let hp : Int := (panel p).height
  (List.range 6).map fun (k : Nat) =>
    let y : Int := ha - 6 + (k : Int)
    if y < 0 then shiftBits (-(panel p).exit) (((panel p).bits (y + hp)) <<< 4)
    else ((panel a).bits y) <<< 4

private def nonFinishLabels : List Label := (List.finRange 63).filter fun a => !finishes a

private def startNonFinish : List Label := nonFinishLabels.filter fun a => starts a

private def pairNonFinish : List (Label × Label) :=
  nonFinishLabels.flatMap fun a =>
    (predecessors a).map fun p => (p, a)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 12000000 in
private theorem check_all_start_collars :
    startNonFinish.all (fun a => checkUpperCollar .life 3 (-1) (startCollarRows a)) = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 12000000 in
private theorem check_all_pair_collars :
    pairNonFinish.all (fun (p, a) => checkUpperCollar .life 3 (-1) (pairCollarRows p a)) = true := by
  decide +kernel

private theorem min_hickerson_height : ∀ s : Label, 4 ≤ (panel s).height := by
  decide +kernel

private theorem render_above_false (o : Point) (w : List Label) (p : Point) (above : p.2 < o.2) :
    alphabet.render o w p = false := by
  cases w with
  | nil => rfl
  | cons s rest =>
    have pos := alphabet.positive s
    simp only [StackAlphabet.render, joinRows, if_pos (show p.2 < o.2 + (alphabet.stride s).2 by omega), shift]
    exact alphabet.supported s _ (Or.inl (by simp [sub]; omega))

private theorem render_shift_inv (r : Rule) (P : Nat) (d anchor : Point) (X : Config) :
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

private theorem shift_cutUpper (anchor : Point) (cut : Int) (X : Config) :
    shift anchor (cutUpper cut X) = cutUpper (anchor.2 + cut) (shift anchor X) := by
  funext p
  have hlt : (sub p anchor).2 < cut ↔ p.2 < anchor.2 + cut := by simp [sub]; omega
  simp [shift, cutUpper, hlt]

private theorem bits_lshift4_margin (s : Label) (y : Int) (j : Nat) (hj : j < 8) :
    (((panel s).bits y) <<< 4).testBit j = false := by
  by_cases h4 : 4 ≤ j
  · simp only [Nat.testBit_shiftLeft, h4, decide_true, Bool.true_and]
    exact (panel s).bits_padding y (j - 4) (by omega)
  · simp [Nat.testBit_shiftLeft, h4]

private theorem startCollar_margin (a : Label) :
    ∀ r ∈ startCollarRows a, ∀ j ≤ 3, r.testBit j = false := by
  intro r hr j hj
  simp only [startCollarRows, List.mem_map, List.mem_range] at hr
  rcases hr with ⟨k, _, rfl⟩
  exact bits_lshift4_margin a _ j (by omega)

private theorem pairCollar_margin (p a : Label) :
    ∀ r ∈ pairCollarRows p a, ∀ j ≤ 3, r.testBit j = false := by
  intro r hr j hj
  simp only [pairCollarRows, List.mem_map, List.mem_range] at hr
  rcases hr with ⟨k, _, rfl⟩
  split
  · have hrange := (panel p).exit_range
    have hm : ∀ t < (-(-(panel p).exit)).toNat,
        (((panel p).bits (((panel a).height : Int) - 6 + (k : Int) + (panel p).height)) <<< 4).testBit t = false :=
      fun t ht => bits_lshift4_margin p _ t (by omega)
    rw [← readBits_nat, readBits_shift (-(panel p).exit) _ j hm]
    unfold readBits
    split
    · exact bits_lshift4_margin p _ _ (by omega)
    · rfl
  · exact bits_lshift4_margin a _ j (by omega)

private theorem panel_draw_eq_lshift4 (s : Label) (q : Point) :
    (panel s).draw q = readBits (((panel s).bits q.2) <<< 4) (q.1 + 12) := by
  unfold PackedPanel.draw
  have h := readBits_shift 4 ((panel s).bits q.2) (q.1 + 12) (by intro j hj; omega)
  have hidx : q.1 + 12 - 4 = q.1 + 8 := by omega
  simpa [shiftBits, hidx] using h.symm

private theorem panel_draw_shift_lshift4 (s : Label) (d q : Point) (hd : -4 ≤ d.1) :
    shift d (panel s).draw q =
      readBits (shiftBits d.1 (((panel s).bits (q.2 - d.2)) <<< 4)) (q.1 + 12) := by
  rw [shift, panel_draw_eq_lshift4]
  have hm : ∀ j < (-d.1).toNat, (((panel s).bits (q.2 - d.2)) <<< 4).testBit j = false :=
    fun j hj => bits_lshift4_margin s _ j (by omega)
  have h := readBits_shift d.1 (((panel s).bits (q.2 - d.2)) <<< 4) (q.1 + 12) hm
  have hidx : q.1 + 12 - d.1 = (sub q d).1 + 12 := by simp [sub]; omega
  simpa [sub, hidx] using h.symm

private theorem start_not_finish_of_edge (a b : Label) (h : edge a b) : finishes a = false := by
  revert a b h; decide +kernel

private theorem upperCollar_single_eq (a : Label) (suf : List Label) :
    upperCollar 3 ((panel a).height : Int) (alphabet.render (0, 0) (a :: suf)) =
      bandConfig 12 (((panel a).height : Int) - 6) (startCollarRows a) := by
  funext q
  unfold upperCollar bandConfig
  by_cases hband : ((panel a).height : Int) - 6 ≤ q.2 ∧ q.2 < ((panel a).height : Int)
  · have hlt : (q.2 - (((panel a).height : Int) - 6)).toNat < 6 := by omega
    unfold bandRow
    rw [if_pos (by omega), if_pos (by omega)]
    simp only [startCollarRows, List.getElem?_map, List.getElem?_range hlt]
    dsimp only [Option.map]
    rw [Option.getD_some]
    have hy : ((panel a).height : Int) - 6 + ((q.2 - (((panel a).height : Int) - 6)).toNat : Int) = q.2 := by omega
    rw [hy]
    by_cases hneg : q.2 < 0
    · rw [render_above_false (0, 0) (a :: suf) q hneg, (panel a).bits_outside q.2 (Or.inl hneg)]
      simp [readBits]
    · have hin : q.2 < (alphabet.stride a).2 := by simpa [alphabet, PackedPanel.alphabet, PackedPanel.stride] using hband.2
      have hrend := alphabet.render_inside_head (0, 0) a suf q hin
      have hadd : add (0, 0) q = q := by apply Prod.ext <;> simp [add]
      rw [hadd] at hrend
      rw [hrend]
      exact panel_draw_eq_lshift4 a q
  · rw [if_neg (by omega),
        bandRow_outside (startCollarRows a) (((panel a).height : Int) - 6) q.2
          (by simp [startCollarRows]; omega)]
    simp [readBits]

private theorem upperCollar_pair_eq (p a : Label) (suf : List Label) :
    upperCollar 3 ((panel a).height : Int)
      (alphabet.render (sub (0, 0) (panel p).stride) (p :: a :: suf)) =
      bandConfig 12 (((panel a).height : Int) - 6) (pairCollarRows p a) := by
  funext q
  have hp4 := min_hickerson_height p
  have ha4 := min_hickerson_height a
  have hpa : add (sub (0, 0) (panel p).stride) (alphabet.stride p) = (0, 0) := by
    apply Prod.ext <;> simp [add, sub, alphabet, PackedPanel.alphabet, PackedPanel.stride] <;> omega
  unfold upperCollar bandConfig
  by_cases hband : ((panel a).height : Int) - 6 ≤ q.2 ∧ q.2 < ((panel a).height : Int)
  · rw [if_pos (by omega)]
    have hlt : (q.2 - (((panel a).height : Int) - 6)).toNat < 6 := by omega
    have hbr : bandRow (pairCollarRows p a) (((panel a).height : Int) - 6) q.2 =
        if q.2 < 0 then shiftBits (-(panel p).exit) (((panel p).bits (q.2 + (panel p).height)) <<< 4)
        else ((panel a).bits q.2) <<< 4 := by
      unfold bandRow
      rw [if_pos (by omega)]
      simp only [pairCollarRows, List.getElem?_map, List.getElem?_range hlt]
      dsimp only [Option.map]
      rw [Option.getD_some]
      have hy : ((panel a).height : Int) - 6 + ((q.2 - (((panel a).height : Int) - 6)).toNat : Int) = q.2 := by omega
      rw [hy]
    rw [hbr]
    by_cases hneg : q.2 < 0
    · rw [if_pos hneg]
      unfold StackAlphabet.render joinRows
      have hcut : (sub (0, 0) (panel p).stride).2 + (alphabet.stride p).2 = 0 := by
        simp [sub, alphabet, PackedPanel.alphabet, PackedPanel.stride]; omega
      rw [hcut, if_pos hneg]
      have hrange := (panel p).exit_range
      have hsh := panel_draw_shift_lshift4 p (sub (0, 0) (panel p).stride) q
        (by simp [sub, PackedPanel.stride]; omega)
      simpa [alphabet, PackedPanel.alphabet, PackedPanel.stride, sub, Int.sub_neg] using hsh
    · rw [if_neg hneg]
      unfold StackAlphabet.render joinRows
      have hcut : (sub (0, 0) (panel p).stride).2 + (alphabet.stride p).2 = 0 := by
        simp [sub, alphabet, PackedPanel.alphabet, PackedPanel.stride]; omega
      rw [hcut, if_neg hneg, hpa]
      have hin : q.2 < (alphabet.stride a).2 := by simpa [alphabet, PackedPanel.alphabet, PackedPanel.stride] using hband.2
      have hrend := alphabet.render_inside_head (0, 0) a suf q hin
      have hadd : add (0, 0) q = q := by apply Prod.ext <;> simp [add]
      rw [hadd] at hrend
      rw [hrend]
      exact panel_draw_eq_lshift4 a q
  · rw [if_neg (by omega),
        bandRow_outside (pairCollarRows p a) (((panel a).height : Int) - 6) q.2
          (by simp [pairCollarRows]; omega)]
    simp [readBits]

private theorem afterWord_snoc' (origin : Point) (xs : List Label) (p : Label) :
    add (alphabet.afterWord origin xs) (alphabet.stride p) = alphabet.afterWord origin (xs ++ [p]) := by
  induction xs generalizing origin with
  | nil => rfl
  | cons x rest ih => exact ih (add origin (alphabet.stride x))

private theorem render_append_prefix_collar (origin : Point) (pre' : List Label) (p a : Label) (suf : List Label) :
    let anchor := alphabet.afterWord origin (pre' ++ [p])
    let cutY := anchor.2 + (panel a).height
    upperCollar 3 cutY (alphabet.render origin ((pre' ++ [p, a]) ++ suf)) =
      shift anchor (upperCollar 3 ((panel a).height : Int)
        (alphabet.render (sub (0, 0) (panel p).stride) (p :: a :: suf))) := by
  intro anchor cutY
  have hp4 := min_hickerson_height p
  have ha4 := min_hickerson_height a
  have hpreEq : (pre' ++ [p, a]) ++ suf = pre' ++ (p :: a :: suf) := by simp [List.append_assoc]
  have hanchorP : add (alphabet.afterWord origin pre') (alphabet.stride p) = anchor :=
    afterWord_snoc' origin pre' p
  have hanchorP2 : (alphabet.afterWord origin pre').2 + (panel p).height = anchor.2 := by
    have := congrArg Prod.snd hanchorP
    simpa [add, alphabet, PackedPanel.alphabet, PackedPanel.stride] using this
  funext q
  unfold upperCollar shift
  dsimp only
  by_cases hband : cutY - 6 ≤ q.2 ∧ q.2 < cutY
  · have hband' : ((panel a).height : Int) - 6 ≤ (sub q anchor).2 ∧ (sub q anchor).2 < (panel a).height := by
      simp only [sub, cutY]; omega
    rw [if_pos (by omega), if_pos (by omega)]
    rw [hpreEq]
    have hlow : (alphabet.afterWord origin pre').2 ≤ q.2 := by dsimp only [cutY] at hband; omega
    rw [alphabet.render_after_prefix origin pre' (p :: a :: suf) q hlow]
    have hshiftEq : alphabet.render (alphabet.afterWord origin pre') (p :: a :: suf) q =
        shift anchor (alphabet.render (sub (0, 0) (panel p).stride) (p :: a :: suf)) q := by
      rw [alphabet.render_shift]
      have hpt : add anchor (sub (0, 0) (panel p).stride) = alphabet.afterWord origin pre' := by
        rw [← hanchorP]
        apply Prod.ext <;> simp [add, sub, alphabet, PackedPanel.alphabet, PackedPanel.stride] <;> omega
      rw [hpt]
    exact hshiftEq
  · have hband' : ¬ (((panel a).height : Int) - 6 ≤ (sub q anchor).2 ∧ (sub q anchor).2 < (panel a).height) := by
      simp only [sub, cutY]; omega
    rw [if_neg (by omega), if_neg (by omega)]

private theorem afterWord_append (o : Point) (xs ys : List Label) :
    alphabet.afterWord o (xs ++ ys) = alphabet.afterWord (alphabet.afterWord o xs) ys := by
  induction xs generalizing o with
  | nil => rfl
  | cons x rest ih => exact ih (add o (alphabet.stride x))

private theorem list_nonempty_snoc {α : Type} : ∀ (xs : List α), xs ≠ [] → ∃ init last, xs = init ++ [last]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl⟩
  | x :: y :: rest, _ => by
    obtain ⟨init, last, heq⟩ := list_nonempty_snoc (y :: rest) (by simp)
    exact ⟨x :: init, last, by simp [heq]⟩

private theorem adjacent_split_edge (xs : List Label) (a b : Label) (ys : List Label)
    (hadj : adjacent edge (xs ++ [a] ++ (b :: ys))) : edge a b := by
  induction xs with
  | nil => exact hadj.1
  | cons x rest ih =>
    cases rest with
    | nil => exact hadj.2.1
    | cons y zs => exact ih hadj.2

private theorem adjacent_last_pair (xs : List Label) (p a : Label) (ys : List Label)
    (hadj : adjacent edge (xs ++ [p, a] ++ ys)) : edge p a := by
  induction xs with
  | nil => exact hadj.1
  | cons x rest ih =>
    cases rest with
    | nil => exact hadj.2.1
    | cons y zs => exact ih hadj.2

/-- **Global Seam Indivisibility Theorem for ALL of Hickerson's Infinite Language**:
    For EVERY legal Hickerson word `pre ++ suf` (with `pre ≠ []`, `suf ≠ []`) of arbitrary length,
    cutting the decoded spaceship horizontally at the component seam between `pre` and `suf`
    ALWAYS breaks `T³ = S_{(-1,0)}` on the upper sub-pattern—hence NO Hickerson spaceship of any
    length can ever split at any component seam into two independent `c/3` spaceships. -/
theorem hickerson_every_seam_indivisible
    (head : Label) (tail : List Label) (accepted : Legal head tail) (origin : Point)
    (pre suf : List Label) (hsplit : head :: tail = pre ++ suf)
    (hpre : pre ≠ []) (hsuf : suf ≠ []) :
    VerticallyIndivisibleAt life 3 (-1)
      (alphabet.render origin (head :: tail))
      (origin.2 + stackHeight alphabet.stride pre) := by
  intro ⟨hUpper, _⟩
  have hadj := accepted.2.adjacent head tail
  rw [hsplit] at hadj hUpper
  cases suf with
  | nil => contradiction
  | cons b suf' =>
    obtain ⟨init, a, rfl⟩ := list_nonempty_snoc pre hpre
    have hab : edge a b := adjacent_split_edge init a b suf' (by simpa [List.append_assoc] using hadj)
    have hnotfin : finishes a = false := start_not_finish_of_edge a b hab
    cases init with
    | nil =>
      -- Prefix is `[a]`, so `a = head` and `starts a = true`!
      have ha_head : a = head := by
        simp only [List.nil_append, List.cons_append] at hsplit
        exact (List.cons.inj hsplit).1.symm
      have hstart : starts a = true := ha_head ▸ accepted.1
      have hmem : a ∈ startNonFinish := by
        simp [startNonFinish, nonFinishLabels, mem_finRange a, hnotfin, hstart]
      have hchk : checkUpperCollar .life 3 (-1) (startCollarRows a) = true :=
        List.all_eq_true.mp check_all_start_collars a hmem
      have hcut : origin.2 + stackHeight alphabet.stride [a] = origin.2 + (panel a).height := by
        simp [stackHeight, alphabet, PackedPanel.alphabet, PackedPanel.stride]
      simp only [List.nil_append] at hUpper
      rw [hcut] at hUpper
      have hrend : alphabet.render origin ([a] ++ b :: suf') =
          shift origin (alphabet.render (0, 0) (a :: b :: suf')) := by
        rw [alphabet.render_shift]
        simp [add]
      rw [hrend, ← shift_cutUpper, render_shift_inv] at hUpper
      exact checkUpperCollar_sound .life 12 3 (-1) (alphabet.render (0, 0) (a :: b :: suf'))
        ((panel a).height : Int) (startCollarRows a) (upperCollar_single_eq a (b :: suf'))
        (startCollar_margin a) (fun r hr j hj => startCollar_margin a r hr j (by omega)) hchk hUpper
    | cons x xs =>
      -- Prefix has ≥ 2 panels: `pre = pre' ++ [p, a]` with `edge p a`!
      obtain ⟨pre', p, hinit⟩ := list_nonempty_snoc (x :: xs) (by simp)
      have hpre_eq : (x :: xs) ++ [a] = pre' ++ [p, a] := by simp [hinit, List.append_assoc]
      rw [hpre_eq] at hadj hUpper
      have hpa : edge p a := adjacent_last_pair pre' p a (b :: suf') (by simpa [List.append_assoc] using hadj)
      have hmem : (p, a) ∈ pairNonFinish := by
        simp only [pairNonFinish, List.mem_flatMap, List.mem_map, nonFinishLabels, List.mem_filter,
          mem_finRange, true_and, hnotfin, Bool.not_false, predecessors]
        exact ⟨a, by simp [hnotfin], p, hpa, rfl⟩
      have hchk : checkUpperCollar .life 3 (-1) (pairCollarRows p a) = true :=
        List.all_eq_true.mp check_all_pair_collars (p, a) hmem
      let anchor := alphabet.afterWord origin (pre' ++ [p])
      have hcut : origin.2 + stackHeight alphabet.stride (pre' ++ [p, a]) = anchor.2 + (panel a).height := by
        have h1 : anchor.2 = origin.2 + stackHeight alphabet.stride (pre' ++ [p]) :=
          alphabet.afterWord_row origin (pre' ++ [p])
        have h2 : stackHeight alphabet.stride (pre' ++ [p, a]) =
            stackHeight alphabet.stride (pre' ++ [p]) + (panel a).height := by
          have : pre' ++ [p, a] = (pre' ++ [p]) ++ [a] := by simp [List.append_assoc]
          rw [this]
          simp [stackHeight, List.map_append, alphabet, PackedPanel.alphabet, PackedPanel.stride]
          have hsum (u v : List Int) : (u ++ v).sum = u.sum + v.sum := by
            induction u with
            | nil => simp
            | cons z zs ih => simp [ih, Int.add_assoc]
          rw [hsum, hsum]; simp; omega
        omega
      rw [hcut] at hUpper
      have hcol : upperCollar 3 (anchor.2 + (panel a).height)
          (alphabet.render origin ((pre' ++ [p, a]) ++ b :: suf')) =
          shift anchor (bandConfig 12 (((panel a).height : Int) - 6) (pairCollarRows p a)) := by
        rw [render_append_prefix_collar origin pre' p a (b :: suf'), upperCollar_pair_eq p a (b :: suf')]
      -- Shift the whole configuration by `-anchor` so `upperCollar` becomes unshifted `bandConfig`!
      let X0 := shift (sub (0, 0) anchor) (alphabet.render origin ((pre' ++ [p, a]) ++ b :: suf'))
      have hUpper0 : returns life 3 (-1, 0) (cutUpper ((panel a).height : Int) X0) := by
        have hshift_back : shift anchor (cutUpper ((panel a).height : Int) X0) =
            cutUpper (anchor.2 + (panel a).height) (alphabet.render origin ((pre' ++ [p, a]) ++ b :: suf')) := by
          rw [shift_cutUpper]
          congr 1
          dsimp only [X0]
          rw [← shift_add]
          funext pt
          have h0 : add anchor (sub (0, 0) anchor) = (0, 0) := by
            apply Prod.ext <;> simp [add, sub] <;> omega
          rw [h0]
          unfold shift sub; cases pt; simp only [Int.sub_zero]
        rw [← render_shift_inv life 3 (-1, 0) anchor, hshift_back]
        exact hUpper
      have hcol0 : upperCollar 3 ((panel a).height : Int) X0 =
          bandConfig 12 (((panel a).height : Int) - 6) (pairCollarRows p a) := by
        funext q
        have h := congrFun hcol (add anchor q)
        have hsub : sub (add anchor q) anchor = q := by
          apply Prod.ext <;> simp [add, sub] <;> omega
        have hsub2 : sub q (sub (0, 0) anchor) = add anchor q := by
          apply Prod.ext <;> simp [add, sub] <;> omega
        have hc1 : (anchor.2 + (panel a).height - 6 ≤ (add anchor q).2) ↔ ((panel a).height - 6 ≤ q.2) := by
          simp [add]; omega
        have hc2 : ((add anchor q).2 < anchor.2 + (panel a).height) ↔ (q.2 < (panel a).height) := by
          simp [add]
        simpa [upperCollar, shift, X0, hsub, hsub2, hc1, hc2] using h
      exact checkUpperCollar_sound .life 12 3 (-1) X0 ((panel a).height : Int) (pairCollarRows p a)
        hcol0 (pairCollar_margin p a) (fun r hr j hj => pairCollar_margin p a r hr j (by omega)) hchk hUpper0

end CVLab.Hickerson.AutoGrammar
