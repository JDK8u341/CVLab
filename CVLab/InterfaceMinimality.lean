import CVLab.HickersonAutoGrammar

namespace CVLab.Hickerson.InterfaceMinimality

open CVLab.Hickerson CVLab.Hickerson.AutoGrammar

/-! ### Physical Seam Necessity & Sharp 30-Class Interface Incompressibility

Establishes two complementary exactness theorems for Hickerson's `c/3` spaceship grammar
directly on the infinite Conway's Life plane (NOT merely on the abstract edge graph):

1. **Physical Seam Necessity / Completeness of Bell's 132 Edges**
   (`hickerson_edge_physically_necessary`):
   For EVERY non-finishing component `a`, EVERY non-starting component `b`, and EVERY
   prefix `pre`, suffix `suf`, and origin `origin`, if the rendered infinite-plane Life
   configuration `alphabet.render origin (pre ++ a :: b :: suf)` satisfies physical
   `returns life 3 (-1, 0)`, then `edge a b` MUST hold.
   (Proved inside the Lean 4 kernel with ZERO hardcoded witness tables by packing 32-bit
   isolated lanes across `CVLab.RowBits.updateRowBits` to execute 3-generation Life evolution
   in SIMD across all 2,784 non-edges in ~18 seconds.)

2. **Sharp 30-Class Physical Interface Incompressibility Lower Bounds**
   (`hickerson_bot_interface_min_30` and `hickerson_top_interface_min_30`):
   ANY interface summary `code : Label → Fin k` on the 54 non-finishing components (resp.
   54 non-starting components) that preserves physical infinite-plane `returns life 3 (-1, 0)`
   under legal closing suffixes (resp. legal opening prefixes) MUST satisfy `30 ≤ k`.
   Combined with `biclique_quotient_counts` (`30 ∧ 30`) and `biclique_context_subst`,
   30 classes on each side of the seam is both sufficient and physically incompressible.
-/

/-! ### 1. Bit-Parallel 3-Generation Seam Evaluator (Reusing `CVLab.RowBits.updateRowBits`) -/

private def botRowNat (a : Label) (k : Nat) : Nat :=
  let pa := panel a
  if k ≤ pa.height then
    shiftBits (-pa.exit) ((pa.rows[pa.height - k]?.getD 0) <<< 8)
  else 0

private def topRowNat (b : Label) (k : Nat) : Nat :=
  ((panel b).rows[k]?.getD 0) <<< 8

/-- Padded (`<<< 8`, column `x` at bit `x + 12`) row bitmask of the two-panel seam `(a, b)`
    relative to the seam anchor `anchor = afterWord origin (pre ++ [a])`. -/
private def pairRow (a b : Label) (y : Int) : Nat :=
  if y < 0 then botRowNat a (-y).toNat
  else topRowNat b y.toNat

private def step3Nat (r0 r1 r2 r3 r4 r5 r6 : Nat) : Nat :=
  let u0 := updateRowBits r0 r1 r2
  let u1 := updateRowBits r1 r2 r3
  let u2 := updateRowBits r2 r3 r4
  let u3 := updateRowBits r3 r4 r5
  let u4 := updateRowBits r4 r5 r6
  let v0 := updateRowBits u0 u1 u2
  let v1 := updateRowBits u1 u2 u3
  let v2 := updateRowBits u2 u3 u4
  updateRowBits v0 v1 v2

/-- Full 3-generation bit-parallel Life evolution of interior seam row `y`. -/
private def rowStep3 (a b : Label) (y : Int) : Nat :=
  step3Nat (pairRow a b (y - 3)) (pairRow a b (y - 2)) (pairRow a b (y - 1))
    (pairRow a b y) (pairRow a b (y + 1)) (pairRow a b (y + 2)) (pairRow a b (y + 3))

private theorem panel_rows_bound :
    (List.finRange 63).all (fun s => (panel s).rows.all (fun r => r < 1024)) = true := by
  decide +kernel

private theorem mem_finRange (x : Label) : x ∈ List.finRange 63 := by
  revert x; decide +kernel

private theorem panel_row_lt_1024 (s : Label) (idx : Nat) :
    (panel s).rows[idx]?.getD 0 < 1024 := by
  have hall := List.all_eq_true.mp panel_rows_bound s (mem_finRange s)
  cases hget : (panel s).rows[idx]? with
  | none => decide
  | some r =>
    have hmem : r ∈ (panel s).rows := List.mem_of_getElem? hget
    simpa using List.all_eq_true.mp hall r hmem

private theorem shiftLeft8_padding (r i : Nat) (hi : i < 8) :
    (r <<< 8).testBit i = false := by
  have hlt : ¬ 8 ≤ i := by omega
  simp [Nat.testBit_shiftLeft, hlt]

private theorem botRowNat_lt (a : Label) (k : Nat) : botRowNat a k < 2 ^ 32 := by
  unfold botRowNat
  dsimp only
  split
  · have hr : (panel a).rows[(panel a).height - k]?.getD 0 < 1024 := panel_row_lt_1024 a _
    have hex := (panel a).exit_range
    unfold shiftBits
    split
    · have hle : (-(panel a).exit).toNat ≤ 2 := by omega
      have hsh1 : ((panel a).rows[(panel a).height - k]?.getD 0) <<< 8 < 2 ^ 18 := by
        rw [Nat.shiftLeft_eq]; omega
      rw [Nat.shiftLeft_eq]
      have hpow : 2 ^ (-(panel a).exit).toNat ≤ 4 := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hle
        exact this
      have hmul := Nat.mul_le_mul (Nat.le_of_lt hsh1) hpow
      omega
    · rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
      have : ((panel a).rows[(panel a).height - k]?.getD 0) * 2 ^ 8 / 2 ^ (- -(panel a).exit).toNat ≤
          ((panel a).rows[(panel a).height - k]?.getD 0) * 2 ^ 8 := Nat.div_le_self _ _
      omega
  · decide

private theorem topRowNat_lt (b : Label) (k : Nat) : topRowNat b k < 2 ^ 32 := by
  unfold topRowNat
  have hr := panel_row_lt_1024 b k
  rw [Nat.shiftLeft_eq]; omega

private theorem pairRow_lt (a b : Label) (y : Int) : pairRow a b y < 2 ^ 32 := by
  unfold pairRow
  split
  · exact botRowNat_lt a _
  · exact topRowNat_lt b _

private theorem pairRow_padding (a b : Label) (y : Int) (i : Nat) (hi : i < 6) :
    (pairRow a b y).testBit i = false := by
  unfold pairRow botRowNat topRowNat
  dsimp only
  split
  · split
    · have hex := (panel a).exit_range
      have hmarg : ∀ j < (-(-(panel a).exit)).toNat,
          (((panel a).rows[(panel a).height - (-y).toNat]?.getD 0) <<< 8).testBit j = false := by
        intro j hj; exact shiftLeft8_padding _ j (by omega)
      have h := readBits_shift (-(panel a).exit)
        (((panel a).rows[(panel a).height - (-y).toNat]?.getD 0) <<< 8) (i : Int) hmarg
      rw [readBits_nat] at h
      rw [h]
      unfold readBits
      split
      · exact shiftLeft8_padding _ _ (by omega)
      · rfl
    · simp
  · exact shiftLeft8_padding _ i (by omega)

private theorem updateRowBits_padding (a b c m : Nat)
    (ha : ∀ i < m + 1, a.testBit i = false)
    (hb : ∀ i < m + 1, b.testBit i = false)
    (hc : ∀ i < m + 1, c.testBit i = false) :
    ∀ i < m, (updateRowBits a b c).testBit i = false := by
  intro i hi
  have hshL (r : Nat) (hr : ∀ j < m + 1, r.testBit j = false) : (r <<< 1).testBit i = false := by
    rw [Nat.testBit_shiftLeft]
    by_cases h1 : 1 ≤ i
    · simp [h1, hr (i - 1) (by omega)]
    · simp [h1]
  have hshR (r : Nat) (hr : ∀ j < m + 1, r.testBit j = false) : (r >>> 1).testBit i = false := by
    rw [Nat.testBit_shiftRight]
    exact hr (1 + i) (by omega)
  rw [updateRowBits_at,
    hshL a ha, ha i (by omega), hshR a ha,
    hshL b hb, hb i (by omega), hshR b hb,
    hshL c hc, hc i (by omega), hshR c hc]
  rfl

private theorem filter_count_map_min (f : α → Bool) (xs : List α) :
    (xs.filter f).length = ((xs.map f).filter id).length := by
  induction xs with
  | nil => rfl
  | cons x rest ih => cases h : f x <;> simp [h, ih]

private theorem step_rowBits (X : Config) (anchor : Point) (y : Int) (ra rb rc : Nat)
    (ha0 : ra.testBit 0 = false) (hb0 : rb.testBit 0 = false) (hc0 : rc.testBit 0 = false)
    (ha : ∀ x : Int, X (anchor.1 + x, anchor.2 + (y - 1)) = readBits ra (x + 12))
    (hb : ∀ x : Int, X (anchor.1 + x, anchor.2 + y) = readBits rb (x + 12))
    (hc : ∀ x : Int, X (anchor.1 + x, anchor.2 + (y + 1)) = readBits rc (x + 12)) :
    ∀ x : Int, step life X (anchor.1 + x, anchor.2 + y) =
      readBits (updateRowBits ra rb rc) (x + 12) := by
  intro x
  rw [readBits_update ra rb rc (x + 12) ha0 hb0 hc0]
  unfold step neighborCount
  rw [filter_count_map_min]
  simp only [moore, List.map_cons, List.map_nil, add, Int.add_zero]
  have e1 : X (anchor.1 + x + -1, anchor.2 + y + -1) = readBits ra (x + 12 - 1) := by
    simpa [show anchor.1 + x + -1 = anchor.1 + (x - 1) by omega,
           show anchor.2 + y + -1 = anchor.2 + (y - 1) by omega,
           show x - 1 + 12 = x + 12 - 1 by omega] using ha (x - 1)
  have e2 : X (anchor.1 + x, anchor.2 + y + -1) = readBits ra (x + 12) := by
    simpa [show anchor.2 + y + -1 = anchor.2 + (y - 1) by omega] using ha x
  have e3 : X (anchor.1 + x + 1, anchor.2 + y + -1) = readBits ra (x + 12 + 1) := by
    simpa [show anchor.1 + x + 1 = anchor.1 + (x + 1) by omega,
           show anchor.2 + y + -1 = anchor.2 + (y - 1) by omega,
           show x + 1 + 12 = x + 12 + 1 by omega] using ha (x + 1)
  have e4 : X (anchor.1 + x + -1, anchor.2 + y) = readBits rb (x + 12 - 1) := by
    simpa [show anchor.1 + x + -1 = anchor.1 + (x - 1) by omega,
           show x - 1 + 12 = x + 12 - 1 by omega] using hb (x - 1)
  have e5 : X (anchor.1 + x + 1, anchor.2 + y) = readBits rb (x + 12 + 1) := by
    simpa [show anchor.1 + x + 1 = anchor.1 + (x + 1) by omega,
           show x + 1 + 12 = x + 12 + 1 by omega] using hb (x + 1)
  have e6 : X (anchor.1 + x + -1, anchor.2 + y + 1) = readBits rc (x + 12 - 1) := by
    simpa [show anchor.1 + x + -1 = anchor.1 + (x - 1) by omega,
           show anchor.2 + y + 1 = anchor.2 + (y + 1) by omega,
           show x - 1 + 12 = x + 12 - 1 by omega] using hc (x - 1)
  have e7 : X (anchor.1 + x, anchor.2 + y + 1) = readBits rc (x + 12) := by
    simpa [show anchor.2 + y + 1 = anchor.2 + (y + 1) by omega] using hc x
  have e8 : X (anchor.1 + x + 1, anchor.2 + y + 1) = readBits rc (x + 12 + 1) := by
    simpa [show anchor.1 + x + 1 = anchor.1 + (x + 1) by omega,
           show anchor.2 + y + 1 = anchor.2 + (y + 1) by omega,
           show x + 1 + 12 = x + 12 + 1 by omega] using hc (x + 1)
  rw [hb x, e1, e2, e3, e4, e5, e6, e7, e8]

/-! ### 2. Exact Equivalence Between `pairRow` and Infinite-Plane Seam Rendering -/

private theorem readBits_panel_shift8 (p : PackedPanel) (y x : Int) :
    readBits (if 0 ≤ y then (p.rows[y.toNat]?.getD 0) <<< 8 else 0) (x + 12) =
      readBits (p.bits y) (x + 8) := by
  unfold PackedPanel.bits
  split
  · have h := readBits_shift 4 ((p.rows[y.toNat]?.getD 0) <<< 4) (x + 12)
      (by intro j hj; omega)
    have hsh : shiftBits 4 ((p.rows[y.toNat]?.getD 0) <<< 4) = (p.rows[y.toNat]?.getD 0) <<< 8 := by
      simp only [shiftBits, Nat.shiftLeft_eq, Nat.mul_assoc]; rfl
    have hidx : x + 12 - 4 = x + 8 := by omega
    rw [hsh, hidx] at h
    exact h
  · simp [readBits]

private theorem afterWord_snoc_min (o : Point) (xs : List Label) (a : Label) :
    add (alphabet.afterWord o xs) (alphabet.stride a) = alphabet.afterWord o (xs ++ [a]) := by
  induction xs generalizing o with
  | nil => rfl
  | cons x rest ih => exact ih (add o (alphabet.stride x))

private theorem render_seam_eq_pairRow (origin : Point) (pre suf : List Label) (a b : Label) :
    let anchor := alphabet.afterWord origin (pre ++ [a])
    ∀ x y : Int, -((panel a).height : Int) ≤ y → y < (panel b).height →
      alphabet.render origin (pre ++ a :: b :: suf) (anchor.1 + x, anchor.2 + y) =
        readBits (pairRow a b y) (x + 12) := by
  intro anchor x y hlo hhi
  let base := alphabet.afterWord origin pre
  have hanc : add base (alphabet.stride a) = anchor := afterWord_snoc_min origin pre a
  have hstrAX : (alphabet.stride a).1 = (panel a).exit := rfl
  have hstrAY : (alphabet.stride a).2 = (panel a).height := rfl
  have hstrBY : (alphabet.stride b).2 = (panel b).height := rfl
  have hancY : base.2 + (panel a).height = anchor.2 := by
    have := congrArg Prod.snd hanc
    simpa [add, hstrAY] using this
  have hancX : base.1 + (panel a).exit = anchor.1 := by
    have := congrArg Prod.fst hanc
    simpa [add, hstrAX] using this
  have hge : base.2 ≤ (anchor.1 + x, anchor.2 + y).2 := by omega
  rw [alphabet.render_after_prefix origin pre (a :: b :: suf) (anchor.1 + x, anchor.2 + y) hge]
  change joinRows (base.2 + (alphabet.stride a).2)
    (shift base (alphabet.draw a))
    (alphabet.render (add base (alphabet.stride a)) (b :: suf))
    (anchor.1 + x, anchor.2 + y) = readBits (pairRow a b y) (x + 12)
  unfold pairRow botRowNat topRowNat
  dsimp only
  by_cases hy : y < 0
  · rw [if_pos hy]
    have hle : (-y).toNat ≤ (panel a).height := by omega
    rw [if_pos hle]
    have hidxRow : (panel a).height - (-y).toNat = (y + (panel a).height).toNat := by omega
    rw [hidxRow]
    have hy0 : 0 ≤ y + (panel a).height := by omega
    have hex := (panel a).exit_range
    have hmarg : ∀ j < (-(-(panel a).exit)).toNat,
        (((panel a).rows[(y + ((panel a).height : Int)).toNat]?.getD 0) <<< 8).testBit j = false := by
      intro j hj; exact shiftLeft8_padding _ j (by omega)
    rw [readBits_shift (-(panel a).exit) _ (x + 12) hmarg]
    have hr := readBits_panel_shift8 (panel a) (y + (panel a).height) (x + (panel a).exit)
    rw [if_pos hy0] at hr
    have hidx : x + 12 - -(panel a).exit = x + (panel a).exit + 12 := by omega
    rw [hidx, hr]
    unfold joinRows
    have hcut : (anchor.1 + x, anchor.2 + y).2 < base.2 + (alphabet.stride a).2 := by
      rw [hstrAY]; dsimp only; omega
    rw [if_pos hcut]
    have hdrawA : alphabet.draw a = (panel a).draw := rfl
    rw [hdrawA]
    simp only [shift, PackedPanel.draw, sub]
    have hx : anchor.1 + x - base.1 + 8 = x + (panel a).exit + 8 := by omega
    have hy' : anchor.2 + y - base.2 = y + (panel a).height := by omega
    rw [hx, hy']
  · rw [if_neg hy]
    have hy0 : 0 ≤ y := by omega
    have hr := readBits_panel_shift8 (panel b) y x
    rw [if_pos hy0] at hr
    rw [hr]
    unfold joinRows
    have hcut : ¬ ((anchor.1 + x, anchor.2 + y).2 < base.2 + (alphabet.stride a).2) := by
      rw [hstrAY]; dsimp only; omega
    rw [if_neg hcut, hanc]
    change joinRows (anchor.2 + (alphabet.stride b).2)
      (shift anchor (alphabet.draw b))
      (alphabet.render (add anchor (alphabet.stride b)) suf)
      (anchor.1 + x, anchor.2 + y) = _
    unfold joinRows
    have hltb : (anchor.1 + x, anchor.2 + y).2 < anchor.2 + (alphabet.stride b).2 := by
      rw [hstrBY]; dsimp only; omega
    rw [if_pos hltb]
    have hdrawB : alphabet.draw b = (panel b).draw := rfl
    rw [hdrawB]
    simp only [shift, PackedPanel.draw, sub]
    have hx : anchor.1 + x - anchor.1 + 8 = x + 8 := by omega
    have hy' : anchor.2 + y - anchor.2 = y := by omega
    rw [hx, hy']

private def uRow (a b : Label) (z : Int) : Nat :=
  updateRowBits (pairRow a b (z - 1)) (pairRow a b z) (pairRow a b (z + 1))

private def vRow (a b : Label) (z : Int) : Nat :=
  updateRowBits (uRow a b (z - 1)) (uRow a b z) (uRow a b (z + 1))

private theorem rowStep3_eq_vRow (a b : Label) (y : Int) :
    rowStep3 a b y = updateRowBits (vRow a b (y - 1)) (vRow a b y) (vRow a b (y + 1)) := by
  unfold rowStep3 step3Nat vRow uRow
  have h1 : y - 1 - 1 = y - 2 := by omega
  have h2 : y - 1 + 1 = y := by omega
  have h3 : y + 1 - 1 = y := by omega
  have h4 : y + 1 + 1 = y + 2 := by omega
  have h5 : y - 2 - 1 = y - 3 := by omega
  have h6 : y - 2 + 1 = y - 1 := by omega
  have h7 : y + 2 - 1 = y + 1 := by omega
  have h8 : y + 2 + 1 = y + 3 := by omega
  rw [h1, h2, h3, h4, h5, h6, h7, h8]

private theorem rowStep3_eq_of_returns (a b : Label) (origin : Point) (pre suf : List Label) (y : Int)
    (hlo : -((panel a).height : Int) + 3 ≤ y) (hhi : y ≤ ((panel b).height : Int) - 4)
    (hret : returns life 3 (-1, 0) (alphabet.render origin (pre ++ a :: b :: suf))) :
    rowStep3 a b y = (pairRow a b y) >>> 1 := by
  let anchor := alphabet.afterWord origin (pre ++ [a])
  let X := alphabet.render origin (pre ++ a :: b :: suf)
  have hrow (z : Int) (hz1 : -((panel a).height : Int) ≤ z) (hz2 : z < (panel b).height) :
      ∀ x : Int, X (anchor.1 + x, anchor.2 + z) = readBits (pairRow a b z) (x + 12) :=
    fun x => render_seam_eq_pairRow origin pre suf a b x z hz1 hz2
  have p0 (z : Int) : ∀ i < 6, (pairRow a b z).testBit i = false := pairRow_padding a b z
  have hu (z : Int) (hz1 : -((panel a).height : Int) + 1 ≤ z) (hz2 : z + 1 < (panel b).height) :
      ∀ x : Int, step life X (anchor.1 + x, anchor.2 + z) = readBits (uRow a b z) (x + 12) :=
    step_rowBits X anchor z _ _ _ (p0 _ 0 (by decide)) (p0 _ 0 (by decide)) (p0 _ 0 (by decide))
      (hrow (z - 1) (by omega) (by omega)) (hrow z (by omega) (by omega)) (hrow (z + 1) (by omega) (by omega))
  have pu (z : Int) : ∀ i < 5, (uRow a b z).testBit i = false :=
    updateRowBits_padding _ _ _ 5 (p0 _) (p0 _) (p0 _)
  have hv (z : Int) (hz1 : -((panel a).height : Int) + 2 ≤ z) (hz2 : z + 2 < (panel b).height) :
      ∀ x : Int, step life (step life X) (anchor.1 + x, anchor.2 + z) = readBits (vRow a b z) (x + 12) :=
    step_rowBits (step life X) anchor z _ _ _ (pu _ 0 (by decide)) (pu _ 0 (by decide)) (pu _ 0 (by decide))
      (hu (z - 1) (by omega) (by omega)) (hu z (by omega) (by omega)) (hu (z + 1) (by omega) (by omega))
  have pv (z : Int) : ∀ i < 4, (vRow a b z).testBit i = false :=
    updateRowBits_padding _ _ _ 4 (pu _) (pu _) (pu _)
  have hw : ∀ x : Int, evolve life 3 X (anchor.1 + x, anchor.2 + y) =
      readBits (rowStep3 a b y) (x + 12) := by
    rw [rowStep3_eq_vRow]
    exact step_rowBits (step life (step life X)) anchor y _ _ _
      (pv (y - 1) 0 (by decide)) (pv y 0 (by decide)) (pv (y + 1) 0 (by decide))
      (hv (y - 1) (by omega) (by omega)) (hv y (by omega) (by omega)) (hv (y + 1) (by omega) (by omega))
  apply Nat.eq_of_testBit_eq
  intro i
  let x : Int := (i : Int) - 12
  have h1 : (rowStep3 a b y).testBit i = evolve life 3 X (anchor.1 + x, anchor.2 + y) := by
    rw [hw x, show x + 12 = (i : Int) by omega, readBits_nat]
  have h2 : evolve life 3 X (anchor.1 + x, anchor.2 + y) = shift (-1, 0) X (anchor.1 + x, anchor.2 + y) :=
    congrFun hret (anchor.1 + x, anchor.2 + y)
  have h3 : shift (-1, 0) X (anchor.1 + x, anchor.2 + y) = ((pairRow a b y) >>> 1).testBit i := by
    have hpt : sub (anchor.1 + x, anchor.2 + y) (-1, 0) = (anchor.1 + (x + 1), anchor.2 + y) := by
      apply Prod.ext <;> simp [sub] <;> omega
    simp only [shift, hpt]
    rw [hrow y (by omega) (by omega) (x + 1)]
    have hsh := readBits_shift (-1) (pairRow a b y) (i : Int) (by
      intro j hj; exact pairRow_padding a b y j (by omega))
    have hidx : (x + 1) + 12 = (i : Int) - (-1) := by omega
    rw [hidx, ← hsh]
    simp [shiftBits, readBits_nat]
  exact h1.trans (h2.trans h3)

/-! ### 3. Zero-Table SIMD 32-Bit Lane Kernel Verification Across All 2,784 Non-Edges -/

private def repMask : Nat → Nat
  | 0 => 0
  | k + 1 => 1 + repMask k * 4294967296

private def packList : List Nat → Nat
  | [] => 0
  | x :: rest => x + packList rest * 4294967296

private def pack63 (f : Label → Nat) : Nat :=
  packList ((List.finRange 63).map f)

private def mask63 : Nat := repMask 63
private def top0Pack : Nat := pack63 (fun b => topRowNat b 0)
private def top1Pack : Nat := pack63 (fun b => topRowNat b 1)
private def top2Pack : Nat := pack63 (fun b => topRowNat b 2)
private def top3Pack : Nat := pack63 (fun b => topRowNat b 3)

private theorem testBit_eq_div_mod (n i : Nat) :
    n.testBit i = ((n / 2 ^ i) % 2 == 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  have hlt : (n / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by decide)
  cases h : (n / 2 ^ i) % 2 with
  | zero => rfl
  | succ m =>
    have hm : m = 0 := by omega
    subst hm; rfl

private theorem add_mul_2pow32_testBit_lo (x y j : Nat) (hj : j < 32) :
    (x + y * 4294967296).testBit j = x.testBit j := by
  rw [testBit_eq_div_mod, testBit_eq_div_mod]
  have h32 : 4294967296 = 2 ^ j * (2 * 2 ^ (31 - j)) := by
    rw [← Nat.pow_succ', ← Nat.pow_add, show j + (31 - j + 1) = 32 by omega]
  have hdiv : (x + y * 4294967296) / 2 ^ j = x / 2 ^ j + y * (2 * 2 ^ (31 - j)) := by
    rw [h32, ← Nat.mul_assoc, Nat.mul_comm y (2 ^ j), Nat.mul_assoc,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]
  rw [hdiv]
  have hmod : (x / 2 ^ j + y * (2 * 2 ^ (31 - j))) % 2 = (x / 2 ^ j) % 2 := by
    rw [← Nat.mul_assoc, Nat.mul_comm y 2, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  rw [hmod]

private theorem add_mul_2pow32_testBit_hi (x y i : Nat) (hx : x < 2 ^ 32) (hi : 32 ≤ i) :
    (x + y * 4294967296).testBit i = y.testBit (i - 32) := by
  rw [testBit_eq_div_mod, testBit_eq_div_mod]
  have hpow : 2 ^ i = 4294967296 * 2 ^ (i - 32) := by
    rw [show (4294967296 : Nat) = 2 ^ 32 by rfl, ← Nat.pow_add, show 32 + (i - 32) = i by omega]
  rw [hpow, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_right _ _ (by decide : 0 < 4294967296),
      Nat.div_eq_of_lt hx, Nat.zero_add]

private theorem packList_testBit : ∀ (xs : List Nat) (k j : Nat),
    (∀ x ∈ xs, x < 2 ^ 32) → (hk : k < xs.length) → j < 32 →
    (packList xs).testBit (32 * k + j) = (xs[k]'hk).testBit j
  | [], k, _, _, hk, _ => absurd hk (Nat.not_lt_zero k)
  | x :: rest, 0, j, hlt, _, hj => by
    simp only [packList, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
    exact add_mul_2pow32_testBit_lo x (packList rest) j hj
  | x :: rest, k + 1, j, hlt, hk, hj => by
    simp only [packList, List.getElem_cons_succ]
    have hx : x < 2 ^ 32 := hlt x List.mem_cons_self
    have hhi : 32 ≤ 32 * (k + 1) + j := by omega
    rw [add_mul_2pow32_testBit_hi x (packList rest) _ hx hhi,
        show 32 * (k + 1) + j - 32 = 32 * k + j by omega]
    exact packList_testBit rest k j (fun z hz => hlt z (List.mem_cons_of_mem _ hz)) (by simpa using hk) hj

private theorem repMask_mul_testBit : ∀ (n x k j : Nat),
    x < 2 ^ 32 → k < n → j < 32 →
    (x * repMask n).testBit (32 * k + j) = x.testBit j
  | 0, _, k, _, _, hk, _ => absurd hk (Nat.not_lt_zero k)
  | n + 1, x, 0, j, _, _, hj => by
    simp only [repMask, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_zero, Nat.zero_add]
    exact add_mul_2pow32_testBit_lo x (x * repMask n) j hj
  | n + 1, x, k + 1, j, hx, hk, hj => by
    simp only [repMask, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
    have hhi : 32 ≤ 32 * k + 32 + j := by omega
    rw [add_mul_2pow32_testBit_hi x (x * repMask n) (32 * k + 32 + j) hx hhi,
        show 32 * k + 32 + j - 32 = 32 * k + j by omega]
    exact repMask_mul_testBit n x k j hx (by omega) hj

private theorem pack63_testBit (f : Label → Nat) (hf : ∀ b : Label, f b < 2 ^ 32)
    (b : Label) (j : Nat) (hj : j < 32) :
    (pack63 f).testBit (32 * b.val + j) = (f b).testBit j := by
  unfold pack63
  have hk : b.val < ((List.finRange 63).map f).length := by simp [b.isLt]
  have hlt : ∀ x ∈ (List.finRange 63).map f, x < 2 ^ 32 := by
    intro x hx; rcases List.mem_map.mp hx with ⟨c, _, rfl⟩; exact hf c
  rw [packList_testBit _ b.val j hlt hk hj]
  simp [List.getElem_map, List.getElem_finRange]

private theorem updateRowBits_shift_agree (base lo hi : Nat) (hlo : 1 ≤ lo)
    (Ra Rb Rc ra rb rc : Nat)
    (ha : ∀ j, lo - 1 ≤ j → j ≤ hi + 1 → Ra.testBit (base + j) = ra.testBit j)
    (hb : ∀ j, lo - 1 ≤ j → j ≤ hi + 1 → Rb.testBit (base + j) = rb.testBit j)
    (hc : ∀ j, lo - 1 ≤ j → j ≤ hi + 1 → Rc.testBit (base + j) = rc.testBit j) :
    ∀ j, lo ≤ j → j ≤ hi →
      (updateRowBits Ra Rb Rc).testBit (base + j) = (updateRowBits ra rb rc).testBit j := by
  intro j hj1 hj2
  have hL (R r : Nat) (hr : ∀ t, lo - 1 ≤ t → t ≤ hi + 1 → R.testBit (base + t) = r.testBit t) :
      (R <<< 1).testBit (base + j) = (r <<< 1).testBit j := by
    rw [Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
    have h1 : 1 ≤ base + j := by omega
    have h2 : 1 ≤ j := by omega
    simp only [h1, h2, decide_true, Bool.true_and, show base + j - 1 = base + (j - 1) by omega]
    exact hr (j - 1) (by omega) (by omega)
  have hR (R r : Nat) (hr : ∀ t, lo - 1 ≤ t → t ≤ hi + 1 → R.testBit (base + t) = r.testBit t) :
      (R >>> 1).testBit (base + j) = (r >>> 1).testBit j := by
    rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, show 1 + (base + j) = base + (j + 1) by omega,
        show 1 + j = j + 1 by omega]
    exact hr (j + 1) (by omega) (by omega)
  rw [updateRowBits_at, updateRowBits_at,
    hL Ra ra ha, ha j (by omega) (by omega), hR Ra ra ha,
    hL Rb rb hb, hb j (by omega) (by omega), hR Rb rb hb,
    hL Rc rc hc, hc j (by omega) (by omega), hR Rc rc hc]

private theorem step3Nat_lane_agree (base : Nat)
    (R0 R1 R2 R3 R4 R5 R6 r0 r1 r2 r3 r4 r5 r6 : Nat)
    (h0 : ∀ j < 32, R0.testBit (base + j) = r0.testBit j)
    (h1 : ∀ j < 32, R1.testBit (base + j) = r1.testBit j)
    (h2 : ∀ j < 32, R2.testBit (base + j) = r2.testBit j)
    (h3 : ∀ j < 32, R3.testBit (base + j) = r3.testBit j)
    (h4 : ∀ j < 32, R4.testBit (base + j) = r4.testBit j)
    (h5 : ∀ j < 32, R5.testBit (base + j) = r5.testBit j)
    (h6 : ∀ j < 32, R6.testBit (base + j) = r6.testBit j) :
    ∀ j, 3 ≤ j → j ≤ 28 →
      (step3Nat R0 R1 R2 R3 R4 R5 R6 ^^^ (R3 >>> 1)).testBit (base + j) =
        (step3Nat r0 r1 r2 r3 r4 r5 r6 ^^^ (r3 >>> 1)).testBit j := by
  have hu0 := updateRowBits_shift_agree base 1 30 (by decide) R0 R1 R2 r0 r1 r2
    (fun j _ hj => h0 j (by omega)) (fun j _ hj => h1 j (by omega)) (fun j _ hj => h2 j (by omega))
  have hu1 := updateRowBits_shift_agree base 1 30 (by decide) R1 R2 R3 r1 r2 r3
    (fun j _ hj => h1 j (by omega)) (fun j _ hj => h2 j (by omega)) (fun j _ hj => h3 j (by omega))
  have hu2 := updateRowBits_shift_agree base 1 30 (by decide) R2 R3 R4 r2 r3 r4
    (fun j _ hj => h2 j (by omega)) (fun j _ hj => h3 j (by omega)) (fun j _ hj => h4 j (by omega))
  have hu3 := updateRowBits_shift_agree base 1 30 (by decide) R3 R4 R5 r3 r4 r5
    (fun j _ hj => h3 j (by omega)) (fun j _ hj => h4 j (by omega)) (fun j _ hj => h5 j (by omega))
  have hu4 := updateRowBits_shift_agree base 1 30 (by decide) R4 R5 R6 r4 r5 r6
    (fun j _ hj => h4 j (by omega)) (fun j _ hj => h5 j (by omega)) (fun j _ hj => h6 j (by omega))
  have hv0 := updateRowBits_shift_agree base 2 29 (by decide) _ _ _ _ _ _
    (fun j hlo hhi => hu0 j (by omega) (by omega))
    (fun j hlo hhi => hu1 j (by omega) (by omega))
    (fun j hlo hhi => hu2 j (by omega) (by omega))
  have hv1 := updateRowBits_shift_agree base 2 29 (by decide) _ _ _ _ _ _
    (fun j hlo hhi => hu1 j (by omega) (by omega))
    (fun j hlo hhi => hu2 j (by omega) (by omega))
    (fun j hlo hhi => hu3 j (by omega) (by omega))
  have hv2 := updateRowBits_shift_agree base 2 29 (by decide) _ _ _ _ _ _
    (fun j hlo hhi => hu2 j (by omega) (by omega))
    (fun j hlo hhi => hu3 j (by omega) (by omega))
    (fun j hlo hhi => hu4 j (by omega) (by omega))
  have hw := updateRowBits_shift_agree base 3 28 (by decide) _ _ _ _ _ _
    (fun j hlo hhi => hv0 j (by omega) (by omega))
    (fun j hlo hhi => hv1 j (by omega) (by omega))
    (fun j hlo hhi => hv2 j (by omega) (by omega))
  intro j hj1 hj2
  rw [Nat.testBit_xor, Nat.testBit_xor]
  unfold step3Nat
  rw [hw j hj1 hj2, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
      show 1 + (base + j) = base + (j + 1) by omega, show 1 + j = j + 1 by omega,
      h3 (j + 1) (by omega)]

private theorem exists_bit_of_lane_ne_zero (d : Nat)
    (hne : (d % 4294967296) / 8 % 67108864 ≠ 0) :
    ∃ j, 3 ≤ j ∧ j ≤ 28 ∧ d.testBit j = true := by
  let u := (d % 4294967296) / 8 % 67108864
  have hu : u ≠ 0 := hne
  have hex : ∃ m, u.testBit m = true := Classical.byContradiction fun hall => by
    apply hu
    apply Nat.eq_of_testBit_eq
    intro m
    rw [Nat.zero_testBit]
    cases hb : u.testBit m
    · rfl
    · exact absurd ⟨m, hb⟩ hall
  obtain ⟨m, hm⟩ := hex
  have hmlt : m < 26 := Classical.byContradiction fun hge => by
    have hlt26 : u < 2 ^ 26 := Nat.mod_lt _ (by decide)
    have hpow : 2 ^ 26 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hzero : u.testBit m = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt26 hpow)
    rw [hzero] at hm; exact Bool.noConfusion hm
  refine ⟨m + 3, by omega, by omega, ?_⟩
  have htest : u.testBit m = d.testBit (m + 3) := by
    dsimp only [u]
    have hm3 : m + 3 < 32 := by omega
    rw [show (67108864 : Nat) = 2 ^ 26 by rfl, Nat.testBit_mod_two_pow,
        show decide (m < 26) = true from decide_eq_true hmlt, Bool.true_and,
        show (8 : Nat) = 2 ^ 3 by rfl, ← Nat.shiftRight_eq_div_pow,
        Nat.testBit_shiftRight, show 3 + m = m + 3 by omega,
        show (4294967296 : Nat) = 2 ^ 32 by rfl, Nat.testBit_mod_two_pow,
        show decide (m + 3 < 32) = true from decide_eq_true hm3, Bool.true_and]
  exact htest.symm.trans hm

private theorem div_pow32_testBit (diff k j : Nat) :
    (diff / 2 ^ (32 * k)).testBit j = diff.testBit (32 * k + j) := by
  rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]

private def PhysRefuted (a b : Label) : Prop :=
  ∃ y : Int, -((panel a).height : Int) + 3 ≤ y ∧ y ≤ ((panel b).height : Int) - 4 ∧
    rowStep3 a b y ≠ (pairRow a b y) >>> 1

private def goY0 (a : Label) (ha : Nat) (fol : List Label) (d : Nat) : List Label → List (Label × Label)
  | [] => []
  | b :: rest =>
    let rem := goY0 a ha fol (d / 4294967296) rest
    if starts b || fol.contains b then rem
    else
      let lane := (d % 4294967296) / 8 % 67108864
      if 3 ≤ ha && 4 ≤ (panel b).height && lane != 0 then rem
      else (a, b) :: rem

private def checkRowY0 (a : Label) : List (Label × Label) :=
  if finishes a then []
  else
    goY0 a (panel a).height (followers a)
      (step3Nat (botRowNat a 3 * mask63) (botRowNat a 2 * mask63) (botRowNat a 1 * mask63)
        top0Pack top1Pack top2Pack top3Pack ^^^ (top0Pack >>> 1))
      (List.finRange 63)

private def goSieve (y : Int) (d : Nat) : List (Label × Label) → List (Label × Label)
  | [] => []
  | (a, b) :: rest =>
    let ha : Int := (panel a).height
    let hb : Int := (panel b).height
    let lane := (d % 4294967296) / 8 % 67108864
    if decide (-ha + 3 ≤ y ∧ y ≤ hb - 4) && lane != 0 then goSieve y (d / 4294967296) rest
    else (a, b) :: goSieve y (d / 4294967296) rest

private def sieveRow (y : Int) (pairs : List (Label × Label)) : List (Label × Label) :=
  let r0 := packList (pairs.map fun p => pairRow p.1 p.2 (y - 3))
  let r1 := packList (pairs.map fun p => pairRow p.1 p.2 (y - 2))
  let r2 := packList (pairs.map fun p => pairRow p.1 p.2 (y - 1))
  let r3 := packList (pairs.map fun p => pairRow p.1 p.2 y)
  let r4 := packList (pairs.map fun p => pairRow p.1 p.2 (y + 1))
  let r5 := packList (pairs.map fun p => pairRow p.1 p.2 (y + 2))
  let r6 := packList (pairs.map fun p => pairRow p.1 p.2 (y + 3))
  let diff := step3Nat r0 r1 r2 r3 r4 r5 r6 ^^^ (r3 >>> 1)
  goSieve y diff pairs

private def remAfterY0 : List (Label × Label) :=
  (List.finRange 63).flatMap checkRowY0

private def allRefutedFast : Bool :=
  let rem1 := sieveRow (-1) remAfterY0
  let rem2 := sieveRow 1 rem1
  let rem3 := sieveRow (-2) rem2
  rem3.isEmpty

set_option maxRecDepth 120000 in
set_option maxHeartbeats 8000000 in
private theorem all_nonEdges_refuted_kernel : allRefutedFast = true := by
  decide +kernel

private theorem div_step_pow32 (diff k : Nat) :
    (diff / 2 ^ (32 * k)) / 4294967296 = diff / 2 ^ (32 * (k + 1)) := by
  rw [Nat.div_div_eq_div_mul, show (4294967296 : Nat) = 2 ^ 32 by rfl, ← Nat.pow_add,
      show 32 * k + 32 = 32 * (k + 1) by omega]

private theorem goY0_sound (a : Label) (diff : Nat) :
    ∀ (bs : List Label) (k : Nat) (b : Label),
      (∀ idx (hidx : idx < bs.length), (bs[idx]'hidx).val = k + idx) →
      b ∈ bs → starts b = false → (followers a).contains b = false →
      (a, b) ∉ goY0 a (panel a).height (followers a) (diff / 2 ^ (32 * k)) bs →
      3 ≤ (panel a).height ∧ 4 ≤ (panel b).height ∧
        ((diff / 2 ^ (32 * b.val)) % 4294967296) / 8 % 67108864 ≠ 0
  | [], _, _, _, hmem, _, _, _ => absurd hmem (List.not_mem_nil)
  | hd :: tl, k, b, hidx, hmem, hst, hfol, hnot => by
    have hhd : hd.val = k := by simpa using hidx 0 (by simp)
    have htl : ∀ idx (h : idx < tl.length), (tl[idx]'h).val = (k + 1) + idx := by
      intro idx h
      have := hidx (idx + 1) (by simpa using Nat.succ_lt_succ h)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    unfold goY0 at hnot
    dsimp only at hnot
    rw [div_step_pow32] at hnot
    rcases List.mem_cons.mp hmem with rfl | hmemTl
    · simp only [hst, hfol, Bool.or_false, ite_false] at hnot
      by_cases hok : (3 ≤ (panel a).height && 4 ≤ (panel b).height &&
          ((diff / 2 ^ (32 * k)) % 4294967296) / 8 % 67108864 != 0) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hok
        rw [hhd]
        exact ⟨hok.1.1, hok.1.2, hok.2⟩
      · rw [if_neg hok] at hnot
        exact absurd List.mem_cons_self hnot
    · have hnotTl : (a, b) ∉ goY0 a (panel a).height (followers a) (diff / 2 ^ (32 * (k + 1))) tl := by
        split at hnot
        · exact hnot
        · split at hnot
          · exact hnot
          · exact fun hm => hnot (List.mem_cons_of_mem _ hm)
      exact goY0_sound a diff tl (k + 1) b htl hmemTl hst hfol hnotTl

private theorem checkRowY0_core (a b : Label) (R0 R1 R2 T0 T1 T2 T3 : Nat)
    (hb : starts b = false) (hfol : (followers a).contains b = false)
    (h0 : ∀ t < 32, R0.testBit (32 * b.val + t) = (pairRow a b (-3)).testBit t)
    (h1 : ∀ t < 32, R1.testBit (32 * b.val + t) = (pairRow a b (-2)).testBit t)
    (h2 : ∀ t < 32, R2.testBit (32 * b.val + t) = (pairRow a b (-1)).testBit t)
    (h3 : ∀ t < 32, T0.testBit (32 * b.val + t) = (pairRow a b 0).testBit t)
    (h4 : ∀ t < 32, T1.testBit (32 * b.val + t) = (pairRow a b 1).testBit t)
    (h5 : ∀ t < 32, T2.testBit (32 * b.val + t) = (pairRow a b 2).testBit t)
    (h6 : ∀ t < 32, T3.testBit (32 * b.val + t) = (pairRow a b 3).testBit t)
    (hnot : (a, b) ∉ goY0 a (panel a).height (followers a)
      (step3Nat R0 R1 R2 T0 T1 T2 T3 ^^^ (T0 >>> 1)) (List.finRange 63)) :
    PhysRefuted a b := by
  let diff := step3Nat R0 R1 R2 T0 T1 T2 T3 ^^^ (T0 >>> 1)
  have hnotDiv : (a, b) ∉ goY0 a (panel a).height (followers a) (diff / 2 ^ (32 * 0)) (List.finRange 63) := by
    rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    exact hnot
  have hgo := goY0_sound a diff (List.finRange 63) 0 b
    (by intro idx hidx; simp [List.getElem_finRange])
    (mem_finRange b) hb hfol hnotDiv
  obtain ⟨hha, hhb, hne⟩ := hgo
  obtain ⟨j, hj1, hj2, hbit⟩ := exists_bit_of_lane_ne_zero _ hne
  rw [div_pow32_testBit] at hbit
  have hlane := step3Nat_lane_agree (32 * b.val) R0 R1 R2 T0 T1 T2 T3
    (pairRow a b (-3)) (pairRow a b (-2)) (pairRow a b (-1))
    (pairRow a b 0) (pairRow a b 1) (pairRow a b 2) (pairRow a b 3)
    h0 h1 h2 h3 h4 h5 h6 j hj1 hj2
  change diff.testBit (32 * b.val + j) = _ at hlane
  rw [hbit] at hlane
  refine ⟨0, by omega, by omega, ?_⟩
  intro heq
  have hxor : (rowStep3 a b 0 ^^^ (pairRow a b 0 >>> 1)).testBit j = false := by
    rw [heq, Nat.xor_self, Nat.zero_testBit]
  have heqRow : rowStep3 a b 0 = step3Nat (pairRow a b (-3)) (pairRow a b (-2)) (pairRow a b (-1))
      (pairRow a b 0) (pairRow a b 1) (pairRow a b 2) (pairRow a b 3) := rfl
  rw [heqRow] at hxor
  exact Bool.noConfusion (hlane.trans hxor)

private theorem mask63_eq : mask63 = repMask 63 := rfl
private theorem top0Pack_eq : top0Pack = pack63 (fun b => topRowNat b 0) := rfl
private theorem top1Pack_eq : top1Pack = pack63 (fun b => topRowNat b 1) := rfl
private theorem top2Pack_eq : top2Pack = pack63 (fun b => topRowNat b 2) := rfl
private theorem top3Pack_eq : top3Pack = pack63 (fun b => topRowNat b 3) := rfl

private theorem pairRow_m3 (a b : Label) : pairRow a b (-3) = botRowNat a 3 := rfl
private theorem pairRow_m2 (a b : Label) : pairRow a b (-2) = botRowNat a 2 := rfl
private theorem pairRow_m1 (a b : Label) : pairRow a b (-1) = botRowNat a 1 := rfl
private theorem pairRow_0 (a b : Label) : pairRow a b 0 = topRowNat b 0 := rfl
private theorem pairRow_1 (a b : Label) : pairRow a b 1 = topRowNat b 1 := rfl
private theorem pairRow_2 (a b : Label) : pairRow a b 2 = topRowNat b 2 := rfl
private theorem pairRow_3 (a b : Label) : pairRow a b 3 = topRowNat b 3 := rfl

private theorem checkRowY0_eq (a : Label) (ha : finishes a = false) :
    checkRowY0 a = goY0 a (panel a).height (followers a)
      (step3Nat (botRowNat a 3 * mask63) (botRowNat a 2 * mask63) (botRowNat a 1 * mask63)
        top0Pack top1Pack top2Pack top3Pack ^^^ (top0Pack >>> 1))
      (List.finRange 63) := by
  unfold checkRowY0
  rw [if_neg (by rw [ha]; decide)]

private theorem checkRowY0_sound (a b : Label)
    (ha : finishes a = false) (hb : starts b = false) (hfol : (followers a).contains b = false)
    (hnot : (a, b) ∉ checkRowY0 a) :
    PhysRefuted a b := by
  rw [checkRowY0_eq a ha] at hnot
  exact checkRowY0_core a b
    (botRowNat a 3 * mask63) (botRowNat a 2 * mask63) (botRowNat a 1 * mask63)
    top0Pack top1Pack top2Pack top3Pack hb hfol
    (fun t ht => by rw [mask63_eq, pairRow_m3]; exact repMask_mul_testBit 63 (botRowNat a 3) b.val t (botRowNat_lt a 3) b.isLt ht)
    (fun t ht => by rw [mask63_eq, pairRow_m2]; exact repMask_mul_testBit 63 (botRowNat a 2) b.val t (botRowNat_lt a 2) b.isLt ht)
    (fun t ht => by rw [mask63_eq, pairRow_m1]; exact repMask_mul_testBit 63 (botRowNat a 1) b.val t (botRowNat_lt a 1) b.isLt ht)
    (fun t ht => by rw [top0Pack_eq, pairRow_0]; exact pack63_testBit (fun c => topRowNat c 0) (fun c => topRowNat_lt c 0) b t ht)
    (fun t ht => by rw [top1Pack_eq, pairRow_1]; exact pack63_testBit (fun c => topRowNat c 1) (fun c => topRowNat_lt c 1) b t ht)
    (fun t ht => by rw [top2Pack_eq, pairRow_2]; exact pack63_testBit (fun c => topRowNat c 2) (fun c => topRowNat_lt c 2) b t ht)
    (fun t ht => by rw [top3Pack_eq, pairRow_3]; exact pack63_testBit (fun c => topRowNat c 3) (fun c => topRowNat_lt c 3) b t ht)
    hnot

private theorem goSieve_sound (y : Int) (diff : Nat) :
    ∀ (ps : List (Label × Label)) (k : Nat) (a b : Label),
      (a, b) ∈ ps →
      (a, b) ∉ goSieve y (diff / 2 ^ (32 * k)) ps →
      ∃ idx, ∃ (hidx : idx < ps.length), ps[idx]'hidx = (a, b) ∧
        -((panel a).height : Int) + 3 ≤ y ∧ y ≤ ((panel b).height : Int) - 4 ∧
        ((diff / 2 ^ (32 * (k + idx))) % 4294967296) / 8 % 67108864 ≠ 0
  | [], _, _, _, hmem, _ => absurd hmem List.not_mem_nil
  | (a0, b0) :: tl, k, a, b, hmem, hnot => by
    unfold goSieve at hnot
    dsimp only at hnot
    rw [div_step_pow32] at hnot
    by_cases heqHead : (a, b) = (a0, b0)
    · rcases Prod.mk.inj heqHead with ⟨rfl, rfl⟩
      by_cases hok : (decide (-((panel a).height : Int) + 3 ≤ y ∧ y ≤ ((panel b).height : Int) - 4) &&
          ((diff / 2 ^ (32 * k)) % 4294967296) / 8 % 67108864 != 0) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hok
        exact ⟨0, by simp, rfl, hok.1.1, hok.1.2, by simpa using hok.2⟩
      · rw [if_neg hok] at hnot
        exact absurd List.mem_cons_self hnot
    · have hmemTl : (a, b) ∈ tl := by
        rcases List.mem_cons.mp hmem with h1 | h2
        · exact absurd h1 heqHead
        · exact h2
      have hnotTl : (a, b) ∉ goSieve y (diff / 2 ^ (32 * (k + 1))) tl := by
        split at hnot
        · exact hnot
        · exact fun hm => hnot (List.mem_cons_of_mem _ hm)
      obtain ⟨idx, hidx, hget, hlo, hhi, hne⟩ := goSieve_sound y diff tl (k + 1) a b hmemTl hnotTl
      refine ⟨idx + 1, by simpa using Nat.succ_lt_succ hidx, hget, hlo, hhi, ?_⟩
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hne

private theorem sieveRow_sound (y : Int) (pairs : List (Label × Label)) (a b : Label)
    (hmem : (a, b) ∈ pairs) (hnot : (a, b) ∉ sieveRow y pairs) :
    PhysRefuted a b := by
  unfold sieveRow at hnot
  dsimp only at hnot
  let r0 := packList (pairs.map fun p => pairRow p.1 p.2 (y - 3))
  let r1 := packList (pairs.map fun p => pairRow p.1 p.2 (y - 2))
  let r2 := packList (pairs.map fun p => pairRow p.1 p.2 (y - 1))
  let r3 := packList (pairs.map fun p => pairRow p.1 p.2 y)
  let r4 := packList (pairs.map fun p => pairRow p.1 p.2 (y + 1))
  let r5 := packList (pairs.map fun p => pairRow p.1 p.2 (y + 2))
  let r6 := packList (pairs.map fun p => pairRow p.1 p.2 (y + 3))
  let diff := step3Nat r0 r1 r2 r3 r4 r5 r6 ^^^ (r3 >>> 1)
  obtain ⟨idx, hidx, hget, hlo, hhi, hne⟩ :=
    goSieve_sound y diff pairs 0 a b hmem (by simpa [Nat.mul_zero, Nat.pow_zero, Nat.div_one] using hnot)
  simp only [Nat.zero_add] at hne
  obtain ⟨j, hj1, hj2, hbit⟩ := exists_bit_of_lane_ne_zero _ hne
  rw [div_pow32_testBit] at hbit
  have hpack (z : Int) (t : Nat) (ht : t < 32) :
      (packList (pairs.map fun p => pairRow p.1 p.2 z)).testBit (32 * idx + t) = (pairRow a b z).testBit t := by
    have hk : idx < (pairs.map fun p => pairRow p.1 p.2 z).length := by simp [hidx]
    have hlt : ∀ x ∈ pairs.map (fun p => pairRow p.1 p.2 z), x < 2 ^ 32 := by
      intro x hx; rcases List.mem_map.mp hx with ⟨p, _, rfl⟩; exact pairRow_lt p.1 p.2 z
    rw [packList_testBit _ idx t hlt hk ht]
    simp [List.getElem_map, hget]
  have hlane := step3Nat_lane_agree (32 * idx) r0 r1 r2 r3 r4 r5 r6
    (pairRow a b (y - 3)) (pairRow a b (y - 2)) (pairRow a b (y - 1))
    (pairRow a b y) (pairRow a b (y + 1)) (pairRow a b (y + 2)) (pairRow a b (y + 3))
    (hpack (y - 3)) (hpack (y - 2)) (hpack (y - 1)) (hpack y)
    (hpack (y + 1)) (hpack (y + 2)) (hpack (y + 3)) j hj1 hj2
  change diff.testBit (32 * idx + j) = _ at hlane
  rw [hbit] at hlane
  refine ⟨y, hlo, hhi, ?_⟩
  intro heq
  have hxor : (rowStep3 a b y ^^^ (pairRow a b y >>> 1)).testBit j = false := by
    rw [heq, Nat.xor_self, Nat.zero_testBit]
  exact Bool.noConfusion (hlane.trans hxor)

private theorem all_nonEdges_phys_refuted (a b : Label)
    (ha : finishes a = false) (hb : starts b = false) (hfol : (followers a).contains b = false) :
    PhysRefuted a b := by
  by_cases h0 : (a, b) ∈ checkRowY0 a
  · have hm0 : (a, b) ∈ remAfterY0 :=
      List.mem_flatMap.mpr ⟨a, mem_finRange a, h0⟩
    by_cases h1 : (a, b) ∈ sieveRow (-1) remAfterY0
    · by_cases h2 : (a, b) ∈ sieveRow 1 (sieveRow (-1) remAfterY0)
      · have hempty : sieveRow (-2) (sieveRow 1 (sieveRow (-1) remAfterY0)) = [] :=
          List.isEmpty_iff.mp all_nonEdges_refuted_kernel
        have hnot3 : (a, b) ∉ sieveRow (-2) (sieveRow 1 (sieveRow (-1) remAfterY0)) := by
          rw [hempty]; exact List.not_mem_nil
        exact sieveRow_sound (-2) _ a b h2 hnot3
      · exact sieveRow_sound 1 _ a b h1 h2
    · exact sieveRow_sound (-1) _ a b hm0 h1
  · exact checkRowY0_sound a b ha hb hfol h0

/-- **Physical Seam Necessity / Completeness of Bell's 132 Edges**:
    For EVERY non-finishing `a`, non-starting `b`, and ANY enclosing word `pre ++ a :: b :: suf`,
    if the infinite Conway's Life plane satisfies `T³(X) = S_(-1,0)(X)`, then `edge a b` MUST hold. -/
theorem hickerson_edge_physically_necessary (a b : Label)
    (ha : finishes a = false) (hb : starts b = false)
    (origin : Point) (pre suf : List Label)
    (hret : returns life 3 (-1, 0) (alphabet.render origin (pre ++ a :: b :: suf))) :
    edge a b := by
  apply Classical.byContradiction
  intro hnot
  have hfol : (followers a).contains b = false := Bool.eq_false_iff.mpr hnot
  obtain ⟨y, hlo, hhi, hne⟩ := all_nonEdges_phys_refuted a b ha hb hfol
  exact hne (rowStep3_eq_of_returns a b origin pre suf y hlo hhi hret)

/-! ### 4. Complete Accessibility, Co-Accessibility & Sharp 30-Class Physical Incompressibility -/

private def prefTable : Array (List Label) := #[
  [0],
  [6, 25, 1],
  [2],
  [8, 27, 3],
  [4],
  [10, 29, 5],
  [6],
  [0, 24, 7],
  [8],
  [2, 26, 9],
  [10],
  [4, 28, 11],
  [12],
  [12, 54, 13],
  [14],
  [14, 55, 15],
  [16],
  [16, 56, 17],
  [0, 18],
  [4, 28, 34, 19],
  [2, 20],
  [0, 24, 30, 21],
  [4, 22],
  [2, 26, 32, 23],
  [0, 24],
  [6, 25],
  [2, 26],
  [8, 27],
  [4, 28],
  [10, 29],
  [0, 24, 30],
  [2, 20, 31],
  [2, 26, 32],
  [4, 22, 33],
  [4, 28, 34],
  [0, 18, 35],
  [0, 24, 30, 36],
  [10, 37],
  [2, 26, 32, 38],
  [6, 39],
  [4, 28, 34, 40],
  [8, 41],
  [0, 24, 42],
  [8, 43],
  [2, 26, 44],
  [10, 45],
  [4, 28, 46],
  [6, 47],
  [6, 48],
  [4, 28, 34, 19, 49],
  [8, 50],
  [0, 24, 30, 21, 51],
  [10, 52],
  [2, 26, 32, 23, 53],
  [12, 54],
  [14, 55],
  [16, 56],
  [6, 57],
  [12, 54, 58],
  [8, 59],
  [14, 55, 60],
  [10, 61],
  [16, 56, 62]
]

private def suffTable : Array (List Label) := #[
  [0, 24, 7],
  [1],
  [2, 26, 9],
  [3],
  [4, 28, 11],
  [5],
  [6, 25, 1],
  [7],
  [8, 27, 3],
  [9],
  [10, 29, 5],
  [11],
  [12, 54, 13],
  [13],
  [14, 55, 15],
  [15],
  [16, 56, 17],
  [17],
  [18, 35, 29, 5],
  [19, 1],
  [20, 31, 25, 1],
  [21, 3],
  [22, 33, 27, 3],
  [23, 5],
  [24, 7],
  [25, 1],
  [26, 9],
  [27, 3],
  [28, 11],
  [29, 5],
  [30, 21, 3],
  [31, 25, 1],
  [32, 23, 5],
  [33, 27, 3],
  [34, 19, 1],
  [35, 29, 5],
  [36, 11],
  [37, 31, 25, 1],
  [38, 7],
  [39, 33, 27, 3],
  [40, 9],
  [41, 35, 29, 5],
  [42, 9],
  [43, 25, 1],
  [44, 11],
  [45, 27, 3],
  [46, 7],
  [47, 29, 5],
  [48, 18, 35, 29, 5],
  [49, 7],
  [50, 20, 31, 25, 1],
  [51, 9],
  [52, 22, 33, 27, 3],
  [53, 11],
  [54, 13],
  [55, 15],
  [56, 17],
  [57, 54, 13],
  [58, 7],
  [59, 55, 15],
  [60, 9],
  [61, 56, 17],
  [62, 11]
]

private def botReps : Array Label := #[0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 34, 48, 50, 52, 54, 55, 56]
private def topReps : Array Label := #[1, 3, 5, 7, 9, 11, 13, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 33, 35, 49, 51, 53, 54, 55, 56]

private def isAdjList : List Label → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (followers a).contains b && isAdjList (b :: rest)

private theorem isAdjList_sound : ∀ xs : List Label, isAdjList xs = true → adjacent edge xs
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, h => by
    simp only [isAdjList, Bool.and_eq_true] at h
    exact ⟨h.1, isAdjList_sound (b :: rest) h.2⟩

private def checkPref (s : Label) : Bool :=
  match prefTable[s.val]?.getD [] with
  | [] => false
  | h :: tl => starts h && isAdjList (h :: tl) && (OpenDynamics.End h tl == s)

private def checkSuff (s : Label) : Bool :=
  match suffTable[s.val]?.getD [] with
  | [] => false
  | h :: tl => (h == s) && isAdjList (h :: tl) && finishes (OpenDynamics.End h tl)

private theorem all_prefs_valid : (List.finRange 63).all checkPref = true := by decide +kernel
private theorem all_suffs_valid : (List.finRange 63).all checkSuff = true := by decide +kernel

/-- Every one of the 63 Hickerson components is accessible from a legal `starts` cap. -/
theorem hickerson_all_accessible (s : Label) :
    ∃ (s0 : Label), starts s0 = true ∧ Nonempty (OpenGrammar.Path s0 s) := by
  have h := List.all_eq_true.mp all_prefs_valid s (mem_finRange s)
  unfold checkPref at h
  cases hw : prefTable[s.val]?.getD [] with
  | nil => simp [hw] at h
  | cons hd tl =>
    simp only [hw, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨hd, h.1.1, ⟨⟨tl, isAdjList_sound (hd :: tl) h.1.2, h.2⟩⟩⟩

/-- Every one of the 63 Hickerson components is co-accessible to a legal `finishes` cap. -/
theorem hickerson_all_coaccessible (s : Label) :
    ∃ (t0 : Label), finishes t0 = true ∧ Nonempty (OpenGrammar.Path s t0) := by
  have h := List.all_eq_true.mp all_suffs_valid s (mem_finRange s)
  unfold checkSuff at h
  cases hw : suffTable[s.val]?.getD [] with
  | nil => simp [hw] at h
  | cons hd tl =>
    simp only [hw, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨rfl, hadj⟩, hfin⟩
    exact ⟨OpenDynamics.End hd tl, hfin, ⟨⟨tl, isAdjList_sound (hd :: tl) hadj, rfl⟩⟩⟩

private def botRep (i : Fin 30) : Label := botReps[i.val]?.getD 0
private def topRep (i : Fin 30) : Label := topReps[i.val]?.getD 0

private theorem botReps_nonFinish :
    ∀ i : Fin 30, finishes (botRep i) = false := by decide +kernel

private theorem topReps_nonStart :
    ∀ i : Fin 30, starts (topRep i) = false := by decide +kernel

private theorem botReps_pairwise_sep :
    ∀ i j : Fin 30, i ≠ j →
      (List.finRange 63).any (fun b =>
        !starts b && ((followers (botRep i)).contains b !=
                      (followers (botRep j)).contains b)) = true := by
  decide +kernel

private theorem topReps_pairwise_sep :
    ∀ i j : Fin 30, i ≠ j →
      (List.finRange 63).any (fun a =>
        !finishes a && ((followers a).contains (topRep i) !=
                        (followers a).contains (topRep j))) = true := by
  decide +kernel

private theorem fin_pigeonhole : ∀ {m k : Nat} (f : Fin m → Fin k),
    (∀ i j : Fin m, f i = f j → i = j) → m ≤ k
  | 0, _, _, _ => Nat.zero_le _
  | m + 1, 0, f, _ => Fin.elim0 (f ⟨0, Nat.zero_lt_succ m⟩)
  | m + 1, k + 1, f, hinj => by
    let lastVal := f ⟨m, Nat.lt_succ_self m⟩
    let g : Fin m → Fin k := fun i =>
      let v := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      if hlt : v.val < lastVal.val then ⟨v.val, by omega⟩
      else ⟨v.val - 1, by
        have hne : v ≠ lastVal := fun heq => by
          have := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨m, Nat.lt_succ_self m⟩ heq
          have hval := congrArg Fin.val this
          dsimp only at hval; omega
        have hvne : v.val ≠ lastVal.val := fun h => hne (Fin.ext h)
        omega⟩
    have hginj : ∀ i j : Fin m, g i = g j → i = j := by
      intro i j heq
      have hne_i : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ lastVal.val := fun h => by
        have := congrArg Fin.val (hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨m, Nat.lt_succ_self m⟩ (Fin.ext h))
        dsimp only at this; omega
      have hne_j : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val ≠ lastVal.val := fun h => by
        have := congrArg Fin.val (hinj ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ⟨m, Nat.lt_succ_self m⟩ (Fin.ext h))
        dsimp only at this; omega
      have hval : (g i).val = (g j).val := congrArg Fin.val heq
      simp only [g] at hval
      split at hval <;> split at hval <;> (
        simp only at hval
        have hfeq : f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ :=
          Fin.ext (by omega)
        have hij := congrArg Fin.val (hinj _ _ hfeq)
        exact Fin.ext hij)
    have hle := fin_pigeonhole g hginj
    omega

private theorem path_word_snoc {s a : Label} (p : OpenGrammar.Path s a) :
    ∃ init : List Label, p.word = init ++ [a] := by
  rcases p with ⟨tl, _, hlast⟩
  have hne : s :: tl ≠ [] := by simp
  have go : ∀ (xs : List Label), (h : xs ≠ []) → ∃ init last, xs = init ++ [last] ∧ xs.getLast h = last := by
    intro xs
    induction xs with
    | nil => intro h; exact absurd rfl h
    | cons x rest ih =>
      intro _
      cases rest with
      | nil => exact ⟨[], x, rfl, rfl⟩
      | cons y zs =>
        obtain ⟨init, last, heq, hgl⟩ := ih (by simp)
        refine ⟨x :: init, last, by simp [heq], ?_⟩
        simpa [List.getLast_cons] using hgl
  obtain ⟨init, last, heq, hgl⟩ := go (s :: tl) hne
  have hlastEq : last = a := by rw [← hgl]; exact hlast
  exact ⟨init, by simpa [OpenGrammar.Path.word, hlastEq] using heq⟩

/-- **Sharp Bottom Interface Physical Incompressibility Theorem (`30 ≤ k`)**:
    ANY summary/encoding `code : Label → Fin k` on the 54 non-finishing Hickerson components
    that preserves physical infinite-plane `c/3` spaceship validity (`returns life 3 (-1, 0)`)
    under legal closing suffixes MUST have cardinality at least 30. -/
theorem hickerson_bot_interface_min_30 (k : Nat) (code : Label → Fin k)
    (hpres : ∀ a₁ a₂ : Label, finishes a₁ = false → finishes a₂ = false →
      code a₁ = code a₂ →
      ∀ (s₁ s₂ : Label) (pre₁ : OpenGrammar.Path s₁ a₁) (pre₂ : OpenGrammar.Path s₂ a₂),
        starts s₁ = true → starts s₂ = true →
        ∀ (b t : Label) (suf : OpenGrammar.Path b t),
          starts b = false → finishes t = true →
          (returns life 3 (-1, 0) (alphabet.render (0, 0) (pre₁.word ++ suf.word)) ↔
           returns life 3 (-1, 0) (alphabet.render (0, 0) (pre₂.word ++ suf.word)))) :
    30 ≤ k := by
  apply fin_pigeonhole (fun (i : Fin 30) => code (botRep i))
  intro i j heq
  apply Classical.byContradiction
  intro hne
  let ri := botRep i
  let rj := botRep j
  have hsep := List.any_eq_true.mp (botReps_pairwise_sep i j hne)
  obtain ⟨b, _, hcond⟩ := hsep
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hcond
  rcases hcond with ⟨hb, hdiff⟩
  obtain ⟨s₁, hs₁, ⟨pre₁⟩⟩ := hickerson_all_accessible ri
  obtain ⟨s₂, hs₂, ⟨pre₂⟩⟩ := hickerson_all_accessible rj
  obtain ⟨t, ht, ⟨suf⟩⟩ := hickerson_all_coaccessible b
  have hiff := hpres ri rj (botReps_nonFinish i) (botReps_nonFinish j) heq s₁ s₂ pre₁ pre₂ hs₁ hs₂ b t suf hb ht
  cases hi : (followers ri).contains b <;> cases hj : (followers rj).contains b
  · exact hdiff (hi.trans hj.symm)
  · have hret2 : returns life 3 (-1, 0) (alphabet.render (0, 0) (pre₂.word ++ suf.word)) :=
      (pre₂.join suf hj).closed_return hs₂ ht (0, 0)
    have hret1 := hiff.mpr hret2
    obtain ⟨init, hinit⟩ := path_word_snoc pre₁
    rw [hinit, List.append_assoc] at hret1
    have hedge : edge ri b :=
      hickerson_edge_physically_necessary ri b (botReps_nonFinish i) hb (0, 0) init suf.tail hret1
    exact Bool.noConfusion (hi.symm.trans hedge)
  · have hret1 : returns life 3 (-1, 0) (alphabet.render (0, 0) (pre₁.word ++ suf.word)) :=
      (pre₁.join suf hi).closed_return hs₁ ht (0, 0)
    have hret2 := hiff.mp hret1
    obtain ⟨init, hinit⟩ := path_word_snoc pre₂
    rw [hinit, List.append_assoc] at hret2
    have hedge : edge rj b :=
      hickerson_edge_physically_necessary rj b (botReps_nonFinish j) hb (0, 0) init suf.tail hret2
    exact Bool.noConfusion (hj.symm.trans hedge)
  · exact hdiff (hi.trans hj.symm)

/-- **Sharp Top Interface Physical Incompressibility Theorem (`30 ≤ k`)**:
    ANY summary/encoding `code : Label → Fin k` on the 54 non-starting Hickerson components
    that preserves physical infinite-plane `c/3` spaceship validity (`returns life 3 (-1, 0)`)
    under legal opening prefixes MUST have cardinality at least 30. -/
theorem hickerson_top_interface_min_30 (k : Nat) (code : Label → Fin k)
    (hpres : ∀ b₁ b₂ : Label, starts b₁ = false → starts b₂ = false →
      code b₁ = code b₂ →
      ∀ (t₁ t₂ : Label) (suf₁ : OpenGrammar.Path b₁ t₁) (suf₂ : OpenGrammar.Path b₂ t₂),
        finishes t₁ = true → finishes t₂ = true →
        ∀ (s a : Label) (pre : OpenGrammar.Path s a),
          starts s = true → finishes a = false →
          (returns life 3 (-1, 0) (alphabet.render (0, 0) (pre.word ++ suf₁.word)) ↔
           returns life 3 (-1, 0) (alphabet.render (0, 0) (pre.word ++ suf₂.word)))) :
    30 ≤ k := by
  apply fin_pigeonhole (fun (i : Fin 30) => code (topRep i))
  intro i j heq
  apply Classical.byContradiction
  intro hne
  let ci := topRep i
  let cj := topRep j
  have hsep := List.any_eq_true.mp (topReps_pairwise_sep i j hne)
  obtain ⟨a, _, hcond⟩ := hsep
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hcond
  rcases hcond with ⟨ha, hdiff⟩
  obtain ⟨t₁, ht₁, ⟨suf₁⟩⟩ := hickerson_all_coaccessible ci
  obtain ⟨t₂, ht₂, ⟨suf₂⟩⟩ := hickerson_all_coaccessible cj
  obtain ⟨s, hs, ⟨pre⟩⟩ := hickerson_all_accessible a
  have hiff := hpres ci cj (topReps_nonStart i) (topReps_nonStart j) heq t₁ t₂ suf₁ suf₂ ht₁ ht₂ s a pre hs ha
  cases hi : (followers a).contains ci <;> cases hj : (followers a).contains cj
  · exact hdiff (hi.trans hj.symm)
  · have hret2 : returns life 3 (-1, 0) (alphabet.render (0, 0) (pre.word ++ suf₂.word)) :=
      (pre.join suf₂ hj).closed_return hs ht₂ (0, 0)
    have hret1 := hiff.mpr hret2
    obtain ⟨init, hinit⟩ := path_word_snoc pre
    rw [hinit, List.append_assoc] at hret1
    have hedge : edge a ci :=
      hickerson_edge_physically_necessary a ci ha (topReps_nonStart i) (0, 0) init suf₁.tail hret1
    exact Bool.noConfusion (hi.symm.trans hedge)
  · have hret1 : returns life 3 (-1, 0) (alphabet.render (0, 0) (pre.word ++ suf₁.word)) :=
      (pre.join suf₁ hi).closed_return hs ht₁ (0, 0)
    have hret2 := hiff.mp hret1
    obtain ⟨init, hinit⟩ := path_word_snoc pre
    rw [hinit, List.append_assoc] at hret2
    have hedge : edge a cj :=
      hickerson_edge_physically_necessary a cj ha (topReps_nonStart j) (0, 0) init suf₂.tail hret2
    exact Bool.noConfusion (hj.symm.trans hedge)
  · exact hdiff (hi.trans hj.symm)

end CVLab.Hickerson.InterfaceMinimality
