import CVLab.PlanarSupport

namespace CVLab.PlanarSupport

/-! ### Exact Multi-Step Directional Support (`t = 3, 4, 5`) & First Life/HighLife `B6` Separation

Closes the open optimality question of `docs/planar-support.md` for `t = 3, 4, 5`
across the ENTIRE octant `0 ≤ p ≤ q` in both Conway's Game of Life (`B3/S23`)
and HighLife (`B36/S23`):

1. **`t = 3` (`exact_three`)**: `Works r p q 3 b ↔ budget p q 3 ≤ b` for ALL
   `0 ≤ p ≤ q` in BOTH `life` and `highLife` (2 universal witnesses: 7-cell bar
   and 8-cell steep pattern).
2. **`t = 4` (`exact_four`)**: `Works r p q 4 b ↔ budget p q 4 ≤ b` for ALL
   `0 ≤ p ≤ q` in BOTH `life` and `highLife` (2 universal witnesses: 9-cell bar
   and 11-cell steep pattern).
3. **`t = 5` in HighLife (`exact_five_highLife`)**:
   `Works highLife p q 5 b ↔ budget p q 5 ≤ b` STILL holds across the ENTIRE
   octant `0 ≤ p ≤ q` (attained via an 11-cell bar and a 15-cell `B6`-powered
   universal steep witness).
4. **`t = 5` in Conway's Game of Life (`exact_five_life`)**:
   Define `lifeFive p q := if 2 * p ≤ q then 5 * (q - p) else min (5 * p) (3 * q)`.
   Then `Works life p q 5 b ↔ lifeFive p q ≤ b` for ALL `0 ≤ p ≤ q`!
   - Proved via two kernel-verified straight-line local-stencil refutation
     certificates (`certMid`: 3 splits, `certSteep`: 10 splits) ruling out ALL
     subsets of `S_mid` (28 cells, covering `3*q < 5*p ∧ 3*p < 2*q`) and
     `S_steep` (30 cells, covering `2*q ≤ 3*p ∧ p < q`), together with two
     universal witnesses (11-cell bar and 14-cell universal witness).
5. **Exact First Directional-Support Rule Separation (`five_rule_separation_iff`)**:
   For every `0 ≤ p ≤ q`:
     `(∃ b, Works life p q 5 b ∧ ¬ Works highLife p q 5 b) ↔ (3 * q < 5 * p ∧ p < q)`.
   Because `t = 1, 2, 3, 4` have identical exact support in both rules, `t = 5`
   is the EXACT first generation where HighLife's `B6` rule separates directional
   propagation from Life — and iterating `lifeFive` gives a strictly tighter
   asymptotic speed limit `lifeBudget5` in Conway's Game of Life across the
   cone `3/5 < p/q < 4/5` (e.g. `9/5 = 1.8` vs `2.0` per tick along `(2, 3)`),
   plus a strict improvement on every odd generation `t = 2j + 5` across the
   entire cone `3/5 < p/q < 1` (`life_odd_strict_gain`).
-/

set_option maxRecDepth 4096

/-! ### Kernel-primitive `Nat` bit operations (using `Nat.pow`/`div`/`mod`/`add`) -/

private def hasBit (n k : Nat) : Bool :=
  (n / 2 ^ k) % 2 == 1

private def addBit (n k : Nat) : Nat :=
  if hasBit n k then n else n + 2 ^ k

private theorem hasBit_zero (k : Nat) : hasBit 0 k = false := by
  unfold hasBit
  rw [Nat.zero_div]
  rfl

private theorem pow2_pos (k : Nat) : 0 < 2 ^ k := Nat.pow_pos (by decide)

private theorem hasBit_addBit (n k j : Nat) :
    hasBit (addBit n k) j = (hasBit n j || decide (k = j)) := by
  unfold addBit
  by_cases hnk : hasBit n k = true
  · rw [if_pos hnk]
    by_cases heq : k = j
    · subst heq; simp [hnk]
    · simp [heq]
  · rw [if_neg hnk]
    have hnk0 : (n / 2 ^ k) % 2 = 0 := by
      unfold hasBit at hnk
      have hne : (n / 2 ^ k) % 2 ≠ 1 := by
        intro h1; exact hnk (beq_iff_eq.mpr h1)
      omega
    by_cases heq : k = j
    · subst heq
      unfold hasBit
      rw [Nat.add_div_right _ (pow2_pos k)]
      have hmod1 : (n / 2 ^ k + 1) % 2 = 1 := by omega
      simp [hmod1]
    · simp only [heq,decide_false,Bool.or_false]
      unfold hasBit
      by_cases hjk : j < k
      · have hsplit : 2 ^ k = 2 ^ j * (2 * 2 ^ (k - j - 1)) := by
          rw [← Nat.pow_succ',← Nat.pow_add]
          congr 1; omega
        have hdiv : (n + 2 ^ k) / 2 ^ j = n / 2 ^ j + 2 * 2 ^ (k - j - 1) := by
          rw [hsplit,Nat.mul_comm (2 ^ j),Nat.add_mul_div_right _ _ (pow2_pos j)]
        rw [hdiv]
        have hmod : (n / 2 ^ j + 2 * 2 ^ (k - j - 1)) % 2 = (n / 2 ^ j) % 2 := by omega
        rw [hmod]
      · have hkj : k + 1 ≤ j := by omega
        let r := n % 2 ^ j
        let q := n / 2 ^ j
        have hnr : n = 2 ^ j * q + r := (Nat.div_add_mod n (2 ^ j)).symm
        have hrlt : r < 2 ^ j := Nat.mod_lt n (pow2_pos j)
        have hpow : 2 ^ j = 2 ^ (k + 1) * 2 ^ (j - (k + 1)) := by
          rw [← Nat.pow_add]; congr 1; omega
        have hpowk : 2 ^ j = 2 ^ k * (2 * 2 ^ (j - (k + 1))) := by
          rw [hpow,Nat.pow_succ,Nat.mul_assoc]
        have hr_bitk : (r / 2 ^ k) % 2 = 0 := by
          have h1 : n / 2 ^ k = r / 2 ^ k + 2 * (2 ^ (j - (k + 1)) * q) := by
            conv => lhs; rw [hnr,hpowk,Nat.mul_assoc,Nat.mul_assoc,Nat.add_comm]
            rw [Nat.mul_comm (2 ^ k),Nat.add_mul_div_right _ _ (pow2_pos k)]
          rw [h1] at hnk0
          omega
        have hr_rem : r % 2 ^ (k + 1) < 2 ^ k := by
          have hdm := Nat.div_add_mod r (2 ^ (k + 1))
          have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
          have hq1 : r / 2 ^ k = (r % 2 ^ (k + 1)) / 2 ^ k + 2 * (r / 2 ^ (k + 1)) := by
            have heqR : r = r % 2 ^ (k + 1) + 2 ^ k * (2 * (r / 2 ^ (k + 1))) := by
              calc r = 2 ^ (k + 1) * (r / 2 ^ (k + 1)) + r % 2 ^ (k + 1) := hdm.symm
                _ = r % 2 ^ (k + 1) + 2 ^ (k + 1) * (r / 2 ^ (k + 1)) := Nat.add_comm ..
                _ = r % 2 ^ (k + 1) + (2 ^ k * 2) * (r / 2 ^ (k + 1)) := by rw [h2]
                _ = r % 2 ^ (k + 1) + 2 ^ k * (2 * (r / 2 ^ (k + 1))) := by rw [Nat.mul_assoc]
            conv => lhs; rw [heqR]
            rw [Nat.add_mul_div_left _ _ (pow2_pos k)]
          have hsmall : (r % 2 ^ (k + 1)) / 2 ^ k < 2 := by
            have hlt : r % 2 ^ (k + 1) < 2 ^ k * 2 := by
              rw [← h2]; exact Nat.mod_lt r (pow2_pos (k + 1))
            exact Nat.div_lt_of_lt_mul hlt
          have hzero : (r % 2 ^ (k + 1)) / 2 ^ k = 0 := by
            rw [hq1,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hsmall] at hr_bitk
            exact hr_bitk
          have hdm2 := Nat.div_add_mod (r % 2 ^ (k + 1)) (2 ^ k)
          rw [hzero,Nat.mul_zero,Nat.zero_add] at hdm2
          rw [← hdm2]
          exact Nat.mod_lt _ (pow2_pos k)
        have hq_le : r / 2 ^ (k + 1) + 1 ≤ 2 ^ (j - (k + 1)) := by
          have hlt : r / 2 ^ (k + 1) < 2 ^ (j - (k + 1)) := by
            rw [hpow] at hrlt
            exact Nat.div_lt_of_lt_mul hrlt
          omega
        have hrk_lt : r + 2 ^ k < 2 ^ j := by
          have hdm := Nat.div_add_mod r (2 ^ (k + 1))
          have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
          have hmul : 2 ^ (k + 1) * (r / 2 ^ (k + 1) + 1) ≤ 2 ^ j := by
            rw [hpow]
            exact Nat.mul_le_mul_left _ hq_le
          rw [Nat.mul_add,Nat.mul_one] at hmul
          omega
        have hdiv : (n + 2 ^ k) / 2 ^ j = q := by
          have heqN : n + 2 ^ k = (r + 2 ^ k) + q * 2 ^ j := by
            rw [hnr,Nat.mul_comm (2 ^ j) q]; omega
          rw [heqN,Nat.add_mul_div_right _ _ (pow2_pos j),Nat.div_eq_of_lt hrk_lt,Nat.zero_add]
        rw [hdiv]

/-! ### Fast 11×11 bitboard evaluator for finite witness verification (`t ≤ 5`) -/

private def gIdx (x y : Int) : Nat :=
  (x + 5).toNat * 11 + (y + 5).toNat

private theorem gIdx_inj {x₁ y₁ x₂ y₂ : Int}
    (hx₁ : -5 ≤ x₁ ∧ x₁ ≤ 5) (hy₁ : -5 ≤ y₁ ∧ y₁ ≤ 5)
    (hx₂ : -5 ≤ x₂ ∧ x₂ ≤ 5) (hy₂ : -5 ≤ y₂ ∧ y₂ ≤ 5)
    (h : gIdx x₁ y₁ = gIdx x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  unfold gIdx at h
  omega

private def gGet (g : Nat) (x y : Int) : Bool :=
  hasBit g (gIdx x y)

private def gNbrCount (g : Nat) (x y : Int) : Nat :=
  bit (gGet g (x - 1) (y - 1)) + bit (gGet g x (y - 1)) + bit (gGet g (x + 1) (y - 1)) +
  bit (gGet g (x - 1) y) + bit (gGet g (x + 1) y) +
  bit (gGet g (x - 1) (y + 1)) + bit (gGet g x (y + 1)) + bit (gGet g (x + 1) (y + 1))

private def gOfList (cells : List Point) : Nat :=
  cells.foldl (fun acc p =>
    if -5 ≤ p.1 ∧ p.1 ≤ 5 ∧ -5 ≤ p.2 ∧ p.2 ≤ 5 then
      addBit acc (gIdx p.1 p.2)
    else acc) 0

private theorem gOfList_hasBit (cells : List Point) (x y : Int)
    (hx : -5 ≤ x ∧ x ≤ 5) (hy : -5 ≤ y ∧ y ≤ 5) :
    gGet (gOfList cells) x y = finitePattern cells (x, y) := by
  have hfold : ∀ (ps : List Point) (acc : Nat),
      hasBit (ps.foldl (fun a p =>
        if -5 ≤ p.1 ∧ p.1 ≤ 5 ∧ -5 ≤ p.2 ∧ p.2 ≤ 5 then
          addBit a (gIdx p.1 p.2)
        else a) acc) (gIdx x y) =
      (hasBit acc (gIdx x y) || ps.contains (x, y)) := by
    intro ps
    induction ps with
    | nil => intro acc; simp
    | cons p rest ih =>
      intro acc
      simp only [List.foldl_cons,List.contains_cons]
      rw [ih]
      by_cases hb : -5 ≤ p.1 ∧ p.1 ≤ 5 ∧ -5 ≤ p.2 ∧ p.2 ≤ 5
      · rw [if_pos hb,hasBit_addBit]
        by_cases heq : p = (x, y)
        · subst heq; simp
        · have hne : gIdx p.1 p.2 ≠ gIdx x y := by
            intro hidx
            have ⟨h1,h2⟩ := gIdx_inj ⟨hb.1,hb.2.1⟩ ⟨hb.2.2.1,hb.2.2.2⟩ hx hy hidx
            exact heq (Prod.ext h1 h2)
          have hbeq : ((x, y) == p) = false := beq_false_of_ne (fun h => heq h.symm)
          simp [hne,hbeq]
      · rw [if_neg hb]
        have hne : (x, y) ≠ p := by
          intro h; rw [← h] at hb; exact hb ⟨hx.1,hx.2,hy.1,hy.2⟩
        have hbeq : ((x, y) == p) = false := beq_false_of_ne hne
        simp [hbeq]
  unfold gGet gOfList finitePattern
  rw [hfold cells 0,hasBit_zero,Bool.false_or]

private def coords9 : List Int := [-4, -3, -2, -1, 0, 1, 2, 3, 4]

private def coordsAll9 : List Point :=
  coords9.flatMap fun x => coords9.map fun y => (x, y)

private theorem mem_coordsAll9 {x y : Int} (hx : -4 ≤ x ∧ x ≤ 4) (hy : -4 ≤ y ∧ y ≤ 4) :
    (x, y) ∈ coordsAll9 := by
  have hx' : x ∈ coords9 := by unfold coords9; simp only [List.mem_cons,List.not_mem_nil,or_false]; omega
  have hy' : y ∈ coords9 := by unfold coords9; simp only [List.mem_cons,List.not_mem_nil,or_false]; omega
  unfold coordsAll9
  exact List.mem_flatMap.mpr ⟨x,hx',List.mem_map.mpr ⟨y,hy',rfl⟩⟩

private theorem mem_coordsAll9_bounds {p : Point} (hp : p ∈ coordsAll9) :
    -4 ≤ p.1 ∧ p.1 ≤ 4 ∧ -4 ≤ p.2 ∧ p.2 ≤ 4 := by
  unfold coordsAll9 at hp
  obtain ⟨x,hx,h2⟩ := List.mem_flatMap.mp hp
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h2
  unfold coords9 at hx hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

private def gStep (r : Rule) (g : Nat) : Nat :=
  coordsAll9.foldl (fun acc p =>
    if r (gGet g p.1 p.2) (gNbrCount g p.1 p.2) then addBit acc (gIdx p.1 p.2) else acc) 0

private def gEvolve (r : Rule) : Nat → Nat → Nat
  | 0, g => g
  | n + 1, g => gStep r (gEvolve r n g)

private theorem count_eq (X : Config) (x y : Int) : neighborCount X (x, y) =
    bit (X (x - 1, y - 1)) + bit (X (x, y - 1)) + bit (X (x + 1, y - 1)) +
    bit (X (x - 1, y)) + bit (X (x + 1, y)) +
    bit (X (x - 1, y + 1)) + bit (X (x, y + 1)) + bit (X (x + 1, y + 1)) := by
  rw [neighborCount,← List.countP_eq_length_filter]
  simp only [moore,add,Prod.fst,Prod.snd,List.countP_cons,List.countP_nil,
    Int.add_zero,Int.add_neg_eq_sub,bit]
  omega

private theorem gStep_hasBit (r : Rule) (g : Nat) (x y : Int)
    (hx : -4 ≤ x ∧ x ≤ 4) (hy : -4 ≤ y ∧ y ≤ 4) :
    gGet (gStep r g) x y = r (gGet g x y) (gNbrCount g x y) := by
  have hfold : ∀ (ps : List Point) (acc : Nat),
      (∀ q ∈ ps, -4 ≤ q.1 ∧ q.1 ≤ 4 ∧ -4 ≤ q.2 ∧ q.2 ≤ 4) →
      hasBit (ps.foldl (fun a p =>
        if r (gGet g p.1 p.2) (gNbrCount g p.1 p.2) then addBit a (gIdx p.1 p.2) else a) acc) (gIdx x y) =
      (hasBit acc (gIdx x y) || (decide ((x, y) ∈ ps) && r (gGet g x y) (gNbrCount g x y))) := by
    intro ps
    induction ps with
    | nil => intro acc _; simp
    | cons p rest ih =>
      intro acc hbd
      have hp := hbd p List.mem_cons_self
      have hrest : ∀ q ∈ rest, -4 ≤ q.1 ∧ q.1 ≤ 4 ∧ -4 ≤ q.2 ∧ q.2 ≤ 4 :=
        fun q hq => hbd q (List.mem_cons_of_mem p hq)
      simp only [List.foldl_cons]
      rw [ih _ hrest]
      by_cases heq : p = (x, y)
      · subst heq
        by_cases hrule : r (gGet g x y) (gNbrCount g x y) = true
        · rw [if_pos hrule,hasBit_addBit]; simp [hrule]
        · rw [if_neg hrule]
          have hf : r (gGet g x y) (gNbrCount g x y) = false := Bool.eq_false_iff.mpr hrule
          simp [hf]
      · have hne : gIdx p.1 p.2 ≠ gIdx x y := by
          intro hidx
          have ⟨h1,h2⟩ := gIdx_inj ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
            ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ hidx
          exact heq (Prod.ext h1 h2)
        have hmem : ((x, y) ∈ p :: rest) ↔ ((x, y) ∈ rest) := by
          simp [Ne.symm heq]
        by_cases hrule : r (gGet g p.1 p.2) (gNbrCount g p.1 p.2) = true
        · rw [if_pos hrule,hasBit_addBit]; simp [hne,hmem]
        · rw [if_neg hrule]; simp [hmem]
  unfold gStep
  change hasBit _ (gIdx x y) = _
  rw [hfold coordsAll9 0 (fun _ h => mem_coordsAll9_bounds h),hasBit_zero]
  have hmem : (x, y) ∈ coordsAll9 := mem_coordsAll9 hx hy
  simp [hmem]

private theorem gEvolve_exact (r : Rule) (cells : List Point) :
    ∀ (t : Nat), t ≤ 5 →
      ∀ (x y : Int), -(5 - (t : Int)) ≤ x ∧ x ≤ 5 - (t : Int) →
        -(5 - (t : Int)) ≤ y ∧ y ≤ 5 - (t : Int) →
        gGet (gEvolve r t (gOfList cells)) x y = evolve r t (finitePattern cells) (x, y) := by
  intro t
  induction t with
  | zero =>
    intro _ x y hx hy
    exact gOfList_hasBit cells x y (by omega) (by omega)
  | succ t ih =>
    intro hle x y hx hy
    unfold gEvolve evolve
    rw [gStep_hasBit r _ x y (by omega) (by omega),step,count_eq]
    have hlt : t ≤ 5 := by omega
    have hpt (dx dy : Int) (hdx : -1 ≤ dx ∧ dx ≤ 1) (hdy : -1 ≤ dy ∧ dy ≤ 1) :
        gGet (gEvolve r t (gOfList cells)) (x + dx) (y + dy) =
          evolve r t (finitePattern cells) (x + dx, y + dy) :=
      ih hlt (x + dx) (y + dy) (by omega) (by omega)
    have hc := hpt 0 0 (by omega) (by omega)
    have h00 := hpt (-1) (-1) (by omega) (by omega)
    have h10 := hpt 0 (-1) (by omega) (by omega)
    have h20 := hpt 1 (-1) (by omega) (by omega)
    have h01 := hpt (-1) 0 (by omega) (by omega)
    have h21 := hpt 1 0 (by omega) (by omega)
    have h02 := hpt (-1) 1 (by omega) (by omega)
    have h12 := hpt 0 1 (by omega) (by omega)
    have h22 := hpt 1 1 (by omega) (by omega)
    simp only [Int.add_zero,Int.add_neg_eq_sub] at hc h00 h10 h20 h01 h21 h02 h12 h22
    unfold gNbrCount
    rw [hc,h00,h10,h20,h01,h21,h02,h12,h22]

private theorem gEvolve_origin (r : Rule) (cells : List Point) (t : Nat) (ht : t ≤ 5)
    (h : gGet (gEvolve r t (gOfList cells)) 0 0 = true) :
    evolve r t (finitePattern cells) (0, 0) = true := by
  rw [← gEvolve_exact r cells t ht 0 0 (by omega) (by omega)]
  exact h

private theorem listedCells (p q a : Int) (cells : List Point)
    (all : ∀ z ∈ cells, a ≤ p * z.1 + q * z.2) : Above p q a (finitePattern cells) := by
  intro x y live
  exact all (x, y) (List.contains_iff_mem.mp live)

/-! ### Exact 3-Step Characterization (Life & HighLife, entire octant `0 ≤ p ≤ q`) -/

def w3Low : List Point :=
  [(-3,3),(-2,3),(-1,3),(0,3),(1,3),(2,3),(3,3)]

def w3Steep : List Point :=
  [(-1,3),(0,2),(0,3),(1,2),(2,1),(2,3),(3,0),(3,1)]

private theorem w3Low_hits (r : Rule) (supported : r = life ∨ r = highLife) :
    evolve r 3 (finitePattern w3Low) (0, 0) = true := by
  rcases supported with rfl | rfl
  · exact gEvolve_origin life w3Low 3 (by decide) (by decide +kernel)
  · exact gEvolve_origin highLife w3Low 3 (by decide) (by decide +kernel)

private theorem w3Steep_hits (r : Rule) (supported : r = life ∨ r = highLife) :
    evolve r 3 (finitePattern w3Steep) (0, 0) = true := by
  rcases supported with rfl | rfl
  · exact gEvolve_origin life w3Steep 3 (by decide) (by decide +kernel)
  · exact gEvolve_origin highLife w3Steep 3 (by decide) (by decide +kernel)

theorem three_attained (r : Rule) (supported : r = life ∨ r = highLife)
    (p q : Int) (nonneg : 0 ≤ p) (ordered : p ≤ q) :
    ∃ cells : List Point, Above p q (budget p q 3) (finitePattern cells) ∧
      evolve r 3 (finitePattern cells) (0, 0) = true := by
  by_cases low : 2 * p ≤ q
  · refine ⟨w3Low, listedCells _ _ _ _ ?_, w3Low_hits r supported⟩
    intro z hz
    simp only [w3Low,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [budget,two,one] <;> omega
  · refine ⟨w3Steep, listedCells _ _ _ _ ?_, w3Steep_hits r supported⟩
    intro z hz
    simp only [w3Steep,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [budget,two,one] <;> omega

theorem exact_three (r : Rule) (supported : r = life ∨ r = highLife)
    (p q : Int) (nonneg : 0 ≤ p) (ordered : p ≤ q) (b : Int) :
    Works r p q 3 b ↔ budget p q 3 ≤ b := by
  constructor
  · intro claim
    obtain ⟨cells,fit,live⟩ := three_attained r supported p q nonneg ordered
    have := claim _ _ fit 0 0 live
    simp only [Int.mul_zero,Int.add_zero] at this
    omega
  · intro enough a X fit x y lit
    have := bound r supported p q nonneg ordered a X fit 3 x y lit
    omega

/-! ### Exact 4-Step Characterization (Life & HighLife, entire octant `0 ≤ p ≤ q`) -/

def w4Low : List Point :=
  [(-4,4),(-3,4),(-2,4),(-1,4),(0,4),(1,4),(2,4),(3,4),(4,4)]

def w4Steep : List Point :=
  [(-2,4),(0,3),(0,4),(1,2),(1,3),(2,3),(3,1),(3,2),(4,0),(4,1),(4,3)]

private theorem w4Low_hits (r : Rule) (supported : r = life ∨ r = highLife) :
    evolve r 4 (finitePattern w4Low) (0, 0) = true := by
  rcases supported with rfl | rfl
  · exact gEvolve_origin life w4Low 4 (by decide) (by decide +kernel)
  · exact gEvolve_origin highLife w4Low 4 (by decide) (by decide +kernel)

private theorem w4Steep_hits (r : Rule) (supported : r = life ∨ r = highLife) :
    evolve r 4 (finitePattern w4Steep) (0, 0) = true := by
  rcases supported with rfl | rfl
  · exact gEvolve_origin life w4Steep 4 (by decide) (by decide +kernel)
  · exact gEvolve_origin highLife w4Steep 4 (by decide) (by decide +kernel)

theorem four_attained (r : Rule) (supported : r = life ∨ r = highLife)
    (p q : Int) (nonneg : 0 ≤ p) (ordered : p ≤ q) :
    ∃ cells : List Point, Above p q (budget p q 4) (finitePattern cells) ∧
      evolve r 4 (finitePattern cells) (0, 0) = true := by
  by_cases low : 2 * p ≤ q
  · refine ⟨w4Low, listedCells _ _ _ _ ?_, w4Low_hits r supported⟩
    intro z hz
    simp only [w4Low,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [budget,two,one] <;> omega
  · refine ⟨w4Steep, listedCells _ _ _ _ ?_, w4Steep_hits r supported⟩
    intro z hz
    simp only [w4Steep,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [budget,two,one] <;> omega

theorem exact_four (r : Rule) (supported : r = life ∨ r = highLife)
    (p q : Int) (nonneg : 0 ≤ p) (ordered : p ≤ q) (b : Int) :
    Works r p q 4 b ↔ budget p q 4 ≤ b := by
  constructor
  · intro claim
    obtain ⟨cells,fit,live⟩ := four_attained r supported p q nonneg ordered
    have := claim _ _ fit 0 0 live
    simp only [Int.mul_zero,Int.add_zero] at this
    omega
  · intro enough a X fit x y lit
    have := bound r supported p q nonneg ordered a X fit 4 x y lit
    omega

/-! ### Exact 5-Step HighLife Characterization (`B36/S23`, entire octant `0 ≤ p ≤ q`) -/

def w5Low : List Point :=
  [(-5,5),(-4,5),(-3,5),(-2,5),(-1,5),(0,5),(1,5),(2,5),(3,5),(4,5),(5,5)]

/-- 15-cell `B6`-powered universal steep witness attaining `budget p q 5` across
    the ENTIRE steep half-octant `q ≤ 2*p ≤ 2*q` in HighLife (`B36/S23`). -/
def w5HighSteep : List Point :=
  [(-2,5),(-1,4),(-1,5),(1,3),(1,4),(1,5),(2,2),(2,3),(2,5),(3,3),(4,1),(4,2),(5,0),(5,1),(5,3)]

private theorem w5Low_hits (r : Rule) (supported : r = life ∨ r = highLife) :
    evolve r 5 (finitePattern w5Low) (0, 0) = true := by
  rcases supported with rfl | rfl
  · exact gEvolve_origin life w5Low 5 (by decide) (by decide +kernel)
  · exact gEvolve_origin highLife w5Low 5 (by decide) (by decide +kernel)

private theorem w5HighSteep_hits :
    evolve highLife 5 (finitePattern w5HighSteep) (0, 0) = true :=
  gEvolve_origin highLife w5HighSteep 5 (by decide) (by decide +kernel)

theorem five_highLife_attained (p q : Int) (nonneg : 0 ≤ p) (ordered : p ≤ q) :
    ∃ cells : List Point, Above p q (budget p q 5) (finitePattern cells) ∧
      evolve highLife 5 (finitePattern cells) (0, 0) = true := by
  by_cases low : 2 * p ≤ q
  · refine ⟨w5Low, listedCells _ _ _ _ ?_, w5Low_hits highLife (Or.inr rfl)⟩
    intro z hz
    simp only [w5Low,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [budget,two,one] <;> omega
  · refine ⟨w5HighSteep, listedCells _ _ _ _ ?_, w5HighSteep_hits⟩
    intro z hz
    simp only [w5HighSteep,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [budget,two,one] <;> omega

theorem exact_five_highLife (p q : Int) (nonneg : 0 ≤ p) (ordered : p ≤ q) (b : Int) :
    Works highLife p q 5 b ↔ budget p q 5 ≤ b := by
  constructor
  · intro claim
    obtain ⟨cells,fit,live⟩ := five_highLife_attained p q nonneg ordered
    have := claim _ _ fit 0 0 live
    simp only [Int.mul_zero,Int.add_zero] at this
    omega
  · intro enough a X fit x y lit
    have := bound highLife (Or.inr rfl) p q nonneg ordered a X fit 5 x y lit
    omega

/-! ### Kernel-Verified Local-Stencil Refutation Checker for Conway's Game of Life (`t = 5`) -/

private def stIdx (t : Nat) (x y : Int) : Nat :=
  t * 121 + (x + 5).toNat * 11 + (y + 5).toNat

private theorem stIdx_inj {t₁ t₂ : Nat} {x₁ y₁ x₂ y₂ : Int}
    (_ht₁ : t₁ ≤ 5) (hx₁ : -5 ≤ x₁ ∧ x₁ ≤ 5) (hy₁ : -5 ≤ y₁ ∧ y₁ ≤ 5)
    (_ht₂ : t₂ ≤ 5) (hx₂ : -5 ≤ x₂ ∧ x₂ ≤ 5) (hy₂ : -5 ≤ y₂ ∧ y₂ ≤ 5)
    (h : stIdx t₁ x₁ y₁ = stIdx t₂ x₂ y₂) : t₁ = t₂ ∧ x₁ = x₂ ∧ y₁ = y₂ := by
  unfold stIdx at h
  omega

/-- Partial spacetime assignment over `t ∈ [0, 5]`, `(x, y) ∈ [-5, 5]²`,
    encoded as `(deadMask, liveMask) : Nat × Nat` using kernel-primitive `hasBit`/`addBit`. -/
private abbrev PState := Nat × Nat

private def inRange (t : Nat) (x y : Int) : Bool :=
  decide (t ≤ 5 ∧ -5 ≤ x ∧ x ≤ 5 ∧ -5 ≤ y ∧ y ≤ 5)

private def setBit (st : PState) (t : Nat) (x y : Int) (b : Bool) : PState :=
  if inRange t x y then
    let idx := stIdx t x y
    if b then (st.1, addBit st.2 idx) else (addBit st.1 idx, st.2)
  else st

private def Sound (X : Config) (st : PState) : Prop :=
  ∀ (t : Nat) (x y : Int), t ≤ 5 → -5 ≤ x → x ≤ 5 → -5 ≤ y → y ≤ 5 →
    (hasBit st.1 (stIdx t x y) = true → evolve life t X (x, y) = false) ∧
    (hasBit st.2 (stIdx t x y) = true → evolve life t X (x, y) = true)

private theorem Sound.setBit_of {X : Config} {st : PState} (hs : Sound X st)
    (t : Nat) (x y : Int) (b : Bool) (hval : evolve life t X (x, y) = b) :
    Sound X (setBit st t x y b) := by
  unfold setBit
  by_cases hr : inRange t x y = true
  · rw [if_pos hr]
    have hrb : t ≤ 5 ∧ -5 ≤ x ∧ x ≤ 5 ∧ -5 ≤ y ∧ y ≤ 5 := of_decide_eq_true hr
    intro t' x' y' ht' hx'1 hx'2 hy'1 hy'2
    have h0 := hs t' x' y' ht' hx'1 hx'2 hy'1 hy'2
    cases b
    · simp only [Bool.false_eq_true,ite_false,hasBit_addBit]
      refine ⟨?_,h0.2⟩
      intro hbit
      rcases Bool.or_eq_true_iff.mp hbit with h1 | h2
      · exact h0.1 h1
      · have heq := stIdx_inj hrb.1 ⟨hrb.2.1,hrb.2.2.1⟩ ⟨hrb.2.2.2.1,hrb.2.2.2.2⟩
          ht' ⟨hx'1,hx'2⟩ ⟨hy'1,hy'2⟩ (of_decide_eq_true h2)
        rcases heq with ⟨rfl,rfl,rfl⟩
        exact hval
    · simp only [ite_true,hasBit_addBit]
      refine ⟨h0.1,?_⟩
      intro hbit
      rcases Bool.or_eq_true_iff.mp hbit with h1 | h2
      · exact h0.2 h1
      · have heq := stIdx_inj hrb.1 ⟨hrb.2.1,hrb.2.2.1⟩ ⟨hrb.2.2.2.1,hrb.2.2.2.2⟩
          ht' ⟨hx'1,hx'2⟩ ⟨hy'1,hy'2⟩ (of_decide_eq_true h2)
        rcases heq with ⟨rfl,rfl,rfl⟩
        exact hval
  · rw [if_neg hr]; exact hs

private def canBe (st : PState) (t : Nat) (x y : Int) (b : Bool) : Bool :=
  if b then !(hasBit st.1 (stIdx t x y)) else !(hasBit st.2 (stIdx t x y))

private theorem canBe_actual {X : Config} {st : PState} (hs : Sound X st)
    (t : Nat) (x y : Int) (ht : t ≤ 5) (hx1 : -5 ≤ x) (hx2 : x ≤ 5)
    (hy1 : -5 ≤ y) (hy2 : y ≤ 5) :
    canBe st t x y (evolve life t X (x, y)) = true := by
  have h := hs t x y ht hx1 hx2 hy1 hy2
  unfold canBe
  cases hv : evolve life t X (x, y)
  · simp only [Bool.false_eq_true,ite_false,Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro h1
    have := h.2 h1
    rw [hv] at this; contradiction
  · simp only [ite_true,Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro h0
    have := h.1 h0
    rw [hv] at this; contradiction

private def nbrAdd (st : PState) (t : Nat) (x y : Int) (acc : Nat × Nat) : Nat × Nat :=
  let i := stIdx t x y
  let d := hasBit st.1 i
  let l := hasBit st.2 i
  (acc.1 + (if l then 1 else 0), acc.2 + (if d then 0 else 1))

private theorem nbrAdd_bounds {X : Config} {st : PState} (hs : Sound X st)
    (t : Nat) (x y : Int) (ht : t ≤ 5) (hx1 : -5 ≤ x) (hx2 : x ≤ 5)
    (hy1 : -5 ≤ y) (hy2 : y ≤ 5) (lo hi s : Nat) (h1 : lo ≤ s) (h2 : s ≤ hi) :
    (nbrAdd st t x y (lo, hi)).1 ≤ s + bit (evolve life t X (x, y)) ∧
    s + bit (evolve life t X (x, y)) ≤ (nbrAdd st t x y (lo, hi)).2 := by
  have h := hs t x y ht hx1 hx2 hy1 hy2
  unfold nbrAdd
  dsimp only
  cases hv : evolve life t X (x, y)
  · have hl : hasBit st.2 (stIdx t x y) = false :=
      Bool.eq_false_iff.mpr fun h2' => by have := h.2 h2'; rw [hv] at this; contradiction
    simp only [hl,Bool.false_eq_true,ite_false,bit]
    cases hasBit st.1 (stIdx t x y) <;> simp <;> omega
  · have hd : hasBit st.1 (stIdx t x y) = false :=
      Bool.eq_false_iff.mpr fun h1' => by have := h.1 h1'; rw [hv] at this; contradiction
    simp only [hd,Bool.false_eq_true,ite_false,bit]
    cases hasBit st.2 (stIdx t x y) <;> simp <;> omega

private def nbrBounds (st : PState) (t : Nat) (x y : Int) : Nat × Nat :=
  let a0 := (0, 0)
  let a1 := nbrAdd st t (x - 1) (y - 1) a0
  let a2 := nbrAdd st t x (y - 1) a1
  let a3 := nbrAdd st t (x + 1) (y - 1) a2
  let a4 := nbrAdd st t (x - 1) y a3
  let a5 := nbrAdd st t (x + 1) y a4
  let a6 := nbrAdd st t (x - 1) (y + 1) a5
  let a7 := nbrAdd st t x (y + 1) a6
  nbrAdd st t (x + 1) (y + 1) a7

private theorem nbrBounds_sound {X : Config} {st : PState} (hs : Sound X st)
    (t : Nat) (x y : Int) (ht : t ≤ 5) (hx1 : -4 ≤ x) (hx2 : x ≤ 4)
    (hy1 : -4 ≤ y) (hy2 : y ≤ 4) :
    (nbrBounds st t x y).1 ≤ neighborCount (evolve life t X) (x, y) ∧
    neighborCount (evolve life t X) (x, y) ≤ (nbrBounds st t x y).2 := by
  rw [count_eq]
  unfold nbrBounds
  have h1 := nbrAdd_bounds hs t (x - 1) (y - 1) ht (by omega) (by omega) (by omega) (by omega) 0 0 0 (by omega) (by omega)
  have h2 := nbrAdd_bounds hs t x (y - 1) ht (by omega) (by omega) (by omega) (by omega) _ _ _ h1.1 h1.2
  have h3 := nbrAdd_bounds hs t (x + 1) (y - 1) ht (by omega) (by omega) (by omega) (by omega) _ _ _ h2.1 h2.2
  have h4 := nbrAdd_bounds hs t (x - 1) y ht (by omega) (by omega) (by omega) (by omega) _ _ _ h3.1 h3.2
  have h5 := nbrAdd_bounds hs t (x + 1) y ht (by omega) (by omega) (by omega) (by omega) _ _ _ h4.1 h4.2
  have h6 := nbrAdd_bounds hs t (x - 1) (y + 1) ht (by omega) (by omega) (by omega) (by omega) _ _ _ h5.1 h5.2
  have h7 := nbrAdd_bounds hs t x (y + 1) ht (by omega) (by omega) (by omega) (by omega) _ _ _ h6.1 h6.2
  have h8 := nbrAdd_bounds hs t (x + 1) (y + 1) ht (by omega) (by omega) (by omega) (by omega) _ _ _ h7.1 h7.2
  simpa [Nat.zero_add,Nat.add_assoc] using h8

/-- Exact local 3×3 Life stencil contradiction test at `(t, x, y)`.
    Returns `true` iff NO completion of `(center, neighborCount ∈ [lo, hi], out)`
    satisfies `life center neighborCount = out`. -/
private def checkContra (st : PState) (t : Nat) (x y : Int) : Bool :=
  if decide (1 ≤ t ∧ t ≤ 5 ∧ -4 ≤ x ∧ x ≤ 4 ∧ -4 ≤ y ∧ y ≤ 4) then
    let t0 := t - 1
    let (lo, hi) := nbrBounds st t0 x y
    let cF := canBe st t0 x y false
    let cT := canBe st t0 x y true
    let oF := canBe st t x y false
    let oT := canBe st t x y true
    let canOutT := oT && (
      ((cF || cT) && decide (lo ≤ 3 ∧ 3 ≤ hi)) ||
      (cT && decide (lo ≤ 2 ∧ 2 ≤ hi)))
    let canOutF := oF && (
      (cF && (decide (lo ≤ 2) || decide (4 ≤ hi))) ||
      (cT && (decide (lo ≤ 1) || decide (4 ≤ hi))))
    !(canOutT || canOutF)
  else false

private theorem checkContra_sound {X : Config} {st : PState} (hs : Sound X st)
    (t : Nat) (x y : Int) (hc : checkContra st t x y = true) : False := by
  unfold checkContra at hc
  by_cases hr : decide (1 ≤ t ∧ t ≤ 5 ∧ -4 ≤ x ∧ x ≤ 4 ∧ -4 ≤ y ∧ y ≤ 4) = true
  · rw [if_pos hr] at hc
    have hrb : 1 ≤ t ∧ t ≤ 5 ∧ -4 ≤ x ∧ x ≤ 4 ∧ -4 ≤ y ∧ y ≤ 4 := of_decide_eq_true hr
    have hteq : t = (t - 1) + 1 := by omega
    have hstep : evolve life t X (x, y) = life (evolve life (t - 1) X (x, y))
        (neighborCount (evolve life (t - 1) X) (x, y)) := by
      conv => lhs; rw [hteq]; unfold evolve step
    have hcbC := canBe_actual hs (t - 1) x y (by omega) (by omega) (by omega) (by omega) (by omega)
    have hcbO := canBe_actual hs t x y hrb.2.1 (by omega) (by omega) (by omega) (by omega)
    have hnb := nbrBounds_sound hs (t - 1) x y (by omega) hrb.2.2.1 hrb.2.2.2.1 hrb.2.2.2.2.1 hrb.2.2.2.2.2
    dsimp only at hc
    let cnt := neighborCount (evolve life (t - 1) X) (x, y)
    let lo := (nbrBounds st (t - 1) x y).1
    let hi := (nbrBounds st (t - 1) x y).2
    change lo ≤ cnt ∧ cnt ≤ hi at hnb
    change evolve life t X (x, y) = life (evolve life (t - 1) X (x, y)) cnt at hstep
    cases hcv : evolve life (t - 1) X (x, y)
    · rw [hcv] at hcbC hstep
      cases hov : evolve life t X (x, y)
      · rw [hov] at hcbO hstep
        have hne3 : cnt ≠ 3 := by
          intro h3; rw [h3] at hstep; simp [life] at hstep
        have hlo_hi : lo ≤ 2 ∨ 4 ≤ hi := by omega
        rcases hlo_hi with h1 | h2
        · simp [lo,hi] at h1; simp [hcbC,hcbO,h1] at hc
        · simp [lo,hi] at h2; simp [hcbC,hcbO,h2] at hc
      · rw [hov] at hcbO hstep
        have heq3 : cnt = 3 := by
          have : decide (cnt = 3) = true := by simpa [life] using hstep.symm
          exact of_decide_eq_true this
        have h3 : lo ≤ 3 ∧ 3 ≤ hi := by omega
        simp [lo,hi] at h3; simp [hcbC,hcbO,h3] at hc
    · rw [hcv] at hcbC hstep
      cases hov : evolve life t X (x, y)
      · rw [hov] at hcbO hstep
        have hne23 : cnt ≠ 2 ∧ cnt ≠ 3 := by
          constructor <;> (intro h; rw [h] at hstep; simp [life] at hstep)
        have hlo_hi : lo ≤ 1 ∨ 4 ≤ hi := by omega
        rcases hlo_hi with h1 | h2
        · simp [lo,hi] at h1; simp [hcbC,hcbO,h1] at hc
        · simp [lo,hi] at h2; simp [hcbC,hcbO,h2] at hc
      · rw [hov] at hcbO hstep
        have h23 : cnt = 2 ∨ cnt = 3 := by
          have : decide (cnt = 2 ∨ cnt = 3) = true := by
            cases hc2 : decide (cnt = 2)
            · cases hc3 : decide (cnt = 3)
              · have hne2 : cnt ≠ 2 := of_decide_eq_false hc2
                have hne3 : cnt ≠ 3 := of_decide_eq_false hc3
                simp [life,hne2,hne3] at hstep
              · simp [of_decide_eq_true hc3]
            · simp [of_decide_eq_true hc2]
          exact of_decide_eq_true this
        rcases h23 with h2 | h3
        · have h2b : lo ≤ 2 ∧ 2 ≤ hi := by omega
          simp [lo,hi] at h2b; simp [hcbC,hcbO,h2b] at hc
        · have h3b : lo ≤ 3 ∧ 3 ≤ hi := by omega
          simp [lo,hi] at h3b; simp [hcbC,hcbO,h3b] at hc
  · rw [if_neg hr] at hc; contradiction

private structure DStep where
  t : Nat
  x : Int
  y : Int
  t' : Nat
  x' : Int
  y' : Int
  val : Bool

private inductive RefuteCert where
  | contra (t : Nat) (x y : Int)
  | seq (steps : List DStep) (tail : RefuteCert)
  | split (t : Nat) (x y : Int) (onFalse onTrue : RefuteCert)

private def checkSteps (st : PState) : List DStep → Option PState
  | [] => some st
  | s :: rest =>
    if checkContra (setBit st s.t' s.x' s.y' (!s.val)) s.t s.x s.y then
      checkSteps (setBit st s.t' s.x' s.y' s.val) rest
    else none

private theorem checkSteps_sound {X : Config} {st st' : PState} {steps : List DStep}
    (hs : Sound X st) (hc : checkSteps st steps = some st') : Sound X st' := by
  induction steps generalizing st with
  | nil =>
    simp only [checkSteps,Option.some.injEq] at hc
    subst hc; exact hs
  | cons s rest ih =>
    unfold checkSteps at hc
    by_cases hcontra : checkContra (setBit st s.t' s.x' s.y' (!s.val)) s.t s.x s.y = true
    · rw [if_pos hcontra] at hc
      have hval : evolve life s.t' X (s.x', s.y') = s.val := by
        cases hcur : evolve life s.t' X (s.x', s.y') <;> cases hsv : s.val
        · rfl
        · exfalso
          rw [hsv] at hcontra
          exact checkContra_sound (hs.setBit_of s.t' s.x' s.y' false hcur) s.t s.x s.y hcontra
        · exfalso
          rw [hsv] at hcontra
          exact checkContra_sound (hs.setBit_of s.t' s.x' s.y' true hcur) s.t s.x s.y hcontra
        · rfl
      exact ih (hs.setBit_of s.t' s.x' s.y' s.val hval) hc
    · rw [if_neg hcontra] at hc; contradiction

private def checkCert (st : PState) : RefuteCert → Bool
  | .contra t x y => checkContra st t x y
  | .seq steps tail =>
    match checkSteps st steps with
    | some st' => checkCert st' tail
    | none => false
  | .split t x y onF onT =>
    checkCert (setBit st t x y false) onF && checkCert (setBit st t x y true) onT

private theorem checkCert_sound {X : Config} {st : PState} {cert : RefuteCert}
    (hs : Sound X st) (hc : checkCert st cert = true) : False := by
  induction cert generalizing st with
  | contra t x y =>
    exact checkContra_sound hs t x y hc
  | seq steps tail ih =>
    unfold checkCert at hc
    cases hst : checkSteps st steps with
    | none => rw [hst] at hc; contradiction
    | some st' =>
      rw [hst] at hc
      exact ih (checkSteps_sound hs hst) hc
  | split t x y onF onT ihF ihT =>
    unfold checkCert at hc
    rcases Bool.and_eq_true_iff.mp hc with ⟨hF,hT⟩
    cases hv : evolve life t X (x, y)
    · exact ihF (hs.setBit_of t x y false hv) hF
    · exact ihT (hs.setBit_of t x y true hv) hT

/-! ### Verified UNSAT Certificates for `S_mid` (28 cells) and `S_steep` (30 cells) -/

private def coords11 : List Int := [-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5]

private def allCoords11 : List Point :=
  coords11.flatMap fun x => coords11.map fun y => (x, y)

private def isSteepCell (p : Point) : Bool :=
  decide (p.1 + p.2 ≥ 4 ∨ p = (-1, 4) ∨ p = (-2, 5))

private def isMidCell (p : Point) : Bool :=
  decide ((p.1 + p.2 ≥ 4 ∧ p ≠ (5, -1) ∧ p ≠ (4, 0) ∧ p ≠ (3, 1)) ∨
    p = (-1, 4) ∨ p = (-2, 5) ∨ p = (-3, 5))

private def initStateFrom (allow : Point → Bool) : PState :=
  let dead0 := allCoords11.foldl (fun acc p =>
    if allow p then acc else addBit acc (stIdx 0 p.1 p.2)) 0
  (dead0, addBit 0 (stIdx 5 0 0))

private theorem initStateFrom_sound (allow : Point → Bool) (X : Config)
    (hX : ∀ x y : Int, -5 ≤ x → x ≤ 5 → -5 ≤ y → y ≤ 5 → X (x, y) = true → allow (x, y) = true)
    (hhit : evolve life 5 X (0, 0) = true) :
    Sound X (initStateFrom allow) := by
  have hfold : ∀ (ps : List Point) (acc : Nat),
      (∀ q ∈ ps, -5 ≤ q.1 ∧ q.1 ≤ 5 ∧ -5 ≤ q.2 ∧ q.2 ≤ 5) →
      (∀ t x y, t ≤ 5 → -5 ≤ x → x ≤ 5 → -5 ≤ y → y ≤ 5 →
        hasBit acc (stIdx t x y) = true → evolve life t X (x, y) = false) →
      ∀ t x y, t ≤ 5 → -5 ≤ x → x ≤ 5 → -5 ≤ y → y ≤ 5 →
        hasBit (ps.foldl (fun a p => if allow p then a else addBit a (stIdx 0 p.1 p.2)) acc)
          (stIdx t x y) = true →
        evolve life t X (x, y) = false := by
    intro ps
    induction ps with
    | nil => intro acc _ hacc; exact hacc
    | cons p rest ih =>
      intro acc hbd hacc
      simp only [List.foldl_cons]
      apply ih _ (fun q hq => hbd q (List.mem_cons_of_mem p hq))
      intro t x y ht hx1 hx2 hy1 hy2 hbit
      by_cases ha : allow p = true
      · rw [if_pos ha] at hbit
        exact hacc t x y ht hx1 hx2 hy1 hy2 hbit
      · rw [if_neg ha,hasBit_addBit] at hbit
        rcases Bool.or_eq_true_iff.mp hbit with h1 | h2
        · exact hacc t x y ht hx1 hx2 hy1 hy2 h1
        · have hp := hbd p List.mem_cons_self
          have heq := stIdx_inj (by omega) ⟨hp.1,hp.2.1⟩ ⟨hp.2.2.1,hp.2.2.2⟩
            ht ⟨hx1,hx2⟩ ⟨hy1,hy2⟩ (of_decide_eq_true h2)
          rcases heq with ⟨rfl,hxEq,hyEq⟩
          have hpEq : p = (x, y) := Prod.ext hxEq hyEq
          rw [hpEq] at ha
          apply Bool.eq_false_iff.mpr
          intro hl
          exact ha (hX x y hx1 hx2 hy1 hy2 hl)
  have hAllB : ∀ q ∈ allCoords11, -5 ≤ q.1 ∧ q.1 ≤ 5 ∧ -5 ≤ q.2 ∧ q.2 ≤ 5 := by
    intro q hq
    unfold allCoords11 at hq
    obtain ⟨x,hx,h2⟩ := List.mem_flatMap.mp hq
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h2
    unfold coords11 at hx hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  intro t x y ht hx1 hx2 hy1 hy2
  unfold initStateFrom
  dsimp only
  constructor
  · exact hfold allCoords11 0 hAllB (fun _ _ _ _ _ _ _ _ h => by rw [hasBit_zero] at h; contradiction)
      t x y ht hx1 hx2 hy1 hy2
  · rw [hasBit_addBit,hasBit_zero,Bool.false_or]
    intro hbit
    have heq := stIdx_inj (by omega) (by omega) (by omega) ht ⟨hx1,hx2⟩ ⟨hy1,hy2⟩
      (of_decide_eq_true hbit)
    rcases heq with ⟨rfl,rfl,rfl⟩
    exact hhit

private def certMid : RefuteCert :=
  .seq [
    ⟨1,-4,-4,1,-4,-4,false⟩, ⟨1,-4,-3,1,-4,-3,false⟩, ⟨1,-4,-2,1,-4,-2,false⟩, ⟨1,-4,-1,1,-4,-1,false⟩,
    ⟨1,-4,0,1,-4,0,false⟩, ⟨1,-4,1,1,-4,1,false⟩, ⟨1,-4,2,1,-4,2,false⟩, ⟨1,-4,3,1,-4,3,false⟩,
    ⟨1,-4,4,1,-4,4,false⟩, ⟨1,-3,-4,1,-3,-4,false⟩, ⟨1,-3,-3,1,-3,-3,false⟩, ⟨1,-3,-2,1,-3,-2,false⟩,
    ⟨1,-3,-1,1,-3,-1,false⟩, ⟨1,-3,0,1,-3,0,false⟩, ⟨1,-3,1,1,-3,1,false⟩, ⟨1,-3,2,1,-3,2,false⟩,
    ⟨1,-3,3,1,-3,3,false⟩, ⟨1,-3,4,1,-3,4,false⟩, ⟨1,-2,-4,1,-2,-4,false⟩, ⟨1,-2,-3,1,-2,-3,false⟩,
    ⟨1,-2,-2,1,-2,-2,false⟩, ⟨1,-2,-1,1,-2,-1,false⟩, ⟨1,-2,0,1,-2,0,false⟩, ⟨1,-2,1,1,-2,1,false⟩,
    ⟨1,-2,2,1,-2,2,false⟩, ⟨1,-2,3,1,-2,3,false⟩, ⟨1,-1,-4,1,-1,-4,false⟩, ⟨1,-1,-3,1,-1,-3,false⟩,
    ⟨1,-1,-2,1,-1,-2,false⟩, ⟨1,-1,-1,1,-1,-1,false⟩, ⟨1,-1,0,1,-1,0,false⟩, ⟨1,-1,1,1,-1,1,false⟩,
    ⟨1,-1,2,1,-1,2,false⟩, ⟨1,-1,3,1,-1,3,false⟩, ⟨1,0,-4,1,0,-4,false⟩, ⟨1,0,-3,1,0,-3,false⟩,
    ⟨1,0,-2,1,0,-2,false⟩, ⟨1,0,-1,1,0,-1,false⟩, ⟨1,0,0,1,0,0,false⟩, ⟨1,0,1,1,0,1,false⟩,
    ⟨1,0,2,1,0,2,false⟩, ⟨1,1,-4,1,1,-4,false⟩, ⟨1,1,-3,1,1,-3,false⟩, ⟨1,1,-2,1,1,-2,false⟩,
    ⟨1,1,-1,1,1,-1,false⟩, ⟨1,1,0,1,1,0,false⟩, ⟨1,1,1,1,1,1,false⟩, ⟨1,2,-4,1,2,-4,false⟩,
    ⟨1,2,-3,1,2,-3,false⟩, ⟨1,2,-2,1,2,-2,false⟩, ⟨1,2,-1,1,2,-1,false⟩, ⟨1,2,0,1,2,0,false⟩,
    ⟨1,2,1,1,2,1,false⟩, ⟨1,3,-4,1,3,-4,false⟩, ⟨1,3,-3,1,3,-3,false⟩, ⟨1,3,-2,1,3,-2,false⟩,
    ⟨1,3,-1,1,3,-1,false⟩, ⟨1,3,0,1,3,0,false⟩, ⟨1,4,-4,1,4,-4,false⟩, ⟨1,4,-3,1,4,-3,false⟩,
    ⟨1,4,-2,1,4,-2,false⟩, ⟨1,4,-1,1,4,-1,false⟩, ⟨2,-3,-3,2,-3,-3,false⟩, ⟨2,-3,-2,2,-3,-2,false⟩,
    ⟨2,-3,-1,2,-3,-1,false⟩, ⟨2,-3,0,2,-3,0,false⟩, ⟨2,-3,1,2,-3,1,false⟩, ⟨2,-3,2,2,-3,2,false⟩,
    ⟨2,-3,3,2,-3,3,false⟩, ⟨2,-2,-3,2,-2,-3,false⟩, ⟨2,-2,-2,2,-2,-2,false⟩, ⟨2,-2,-1,2,-2,-1,false⟩,
    ⟨2,-2,0,2,-2,0,false⟩, ⟨2,-2,1,2,-2,1,false⟩, ⟨2,-2,2,2,-2,2,false⟩, ⟨2,-2,3,2,-2,3,false⟩,
    ⟨2,-1,-3,2,-1,-3,false⟩, ⟨2,-1,-2,2,-1,-2,false⟩, ⟨2,-1,-1,2,-1,-1,false⟩, ⟨2,-1,0,2,-1,0,false⟩,
    ⟨2,-1,1,2,-1,1,false⟩, ⟨2,-1,2,2,-1,2,false⟩, ⟨2,0,-3,2,0,-3,false⟩, ⟨2,0,-2,2,0,-2,false⟩,
    ⟨2,0,-1,2,0,-1,false⟩, ⟨2,0,0,2,0,0,false⟩, ⟨2,0,1,2,0,1,false⟩, ⟨2,1,-3,2,1,-3,false⟩,
    ⟨2,1,-2,2,1,-2,false⟩, ⟨2,1,-1,2,1,-1,false⟩, ⟨2,1,0,2,1,0,false⟩, ⟨2,1,1,2,1,1,false⟩,
    ⟨2,2,-3,2,2,-3,false⟩, ⟨2,2,-2,2,2,-2,false⟩, ⟨2,2,-1,2,2,-1,false⟩, ⟨2,2,0,2,2,0,false⟩,
    ⟨2,3,-3,2,3,-3,false⟩, ⟨2,3,-2,2,3,-2,false⟩, ⟨2,3,-1,2,3,-1,false⟩, ⟨3,-2,-2,3,-2,-2,false⟩,
    ⟨3,-2,-1,3,-2,-1,false⟩, ⟨3,-2,0,3,-2,0,false⟩, ⟨3,-2,1,3,-2,1,false⟩, ⟨3,-2,2,3,-2,2,false⟩,
    ⟨3,-1,-2,3,-1,-2,false⟩, ⟨3,-1,-1,3,-1,-1,false⟩, ⟨3,-1,0,3,-1,0,false⟩, ⟨3,-1,1,3,-1,1,false⟩,
    ⟨3,0,-2,3,0,-2,false⟩, ⟨3,0,-1,3,0,-1,false⟩, ⟨3,0,0,3,0,0,false⟩, ⟨3,0,1,3,0,1,false⟩,
    ⟨3,1,-2,3,1,-2,false⟩, ⟨3,1,-1,3,1,-1,false⟩, ⟨3,1,0,3,1,0,false⟩, ⟨3,2,-2,3,2,-2,false⟩,
    ⟨3,2,-1,3,2,-1,false⟩, ⟨4,-1,-1,4,-1,-1,false⟩, ⟨4,-1,0,4,-1,0,false⟩, ⟨4,-1,1,4,-1,1,false⟩,
    ⟨4,0,-1,4,0,-1,false⟩, ⟨4,0,0,4,0,0,false⟩, ⟨4,1,-1,4,1,-1,false⟩, ⟨5,0,0,4,0,1,true⟩,
    ⟨5,0,0,4,1,0,true⟩, ⟨5,0,0,4,1,1,true⟩, ⟨4,1,0,3,1,1,true⟩, ⟨4,1,0,3,2,0,true⟩,
    ⟨4,1,0,3,2,1,true⟩, ⟨3,2,0,2,2,1,true⟩, ⟨3,2,0,2,3,0,true⟩, ⟨2,3,0,1,3,1,true⟩,
    ⟨2,3,0,1,4,0,true⟩, ⟨1,4,0,0,4,1,true⟩]
    (.split 3 0 2
      (.seq [
        ⟨4,0,1,3,-1,2,true⟩, ⟨4,0,1,3,1,2,true⟩, ⟨3,-1,2,2,-1,3,true⟩, ⟨3,-1,2,2,0,2,true⟩,
        ⟨3,-1,2,2,0,3,true⟩, ⟨3,0,2,2,1,2,true⟩, ⟨3,0,2,2,1,3,true⟩, ⟨3,1,1,2,2,2,false⟩]
        (.contra 3 1 2))
      (.seq [
        ⟨4,1,1,3,1,2,false⟩, ⟨4,0,1,3,-1,2,true⟩, ⟨3,-1,2,2,-1,3,true⟩, ⟨3,-1,2,2,0,2,true⟩,
        ⟨3,-1,2,2,0,3,true⟩, ⟨2,0,2,1,0,3,true⟩, ⟨2,0,2,1,1,2,true⟩, ⟨2,0,2,1,1,3,true⟩,
        ⟨1,1,2,0,1,3,true⟩, ⟨1,1,2,0,2,2,true⟩, ⟨1,1,2,0,2,3,true⟩]
        (.split 1 2 3
          (.seq [
            ⟨2,1,2,2,1,2,true⟩, ⟨3,0,2,2,1,3,false⟩, ⟨3,1,1,2,2,2,false⟩, ⟨3,1,2,2,2,3,true⟩]
            (.split 1 2 2
              (.seq [
                ⟨1,2,2,0,3,2,true⟩, ⟨1,2,2,0,3,3,true⟩, ⟨1,3,1,0,4,2,false⟩, ⟨1,3,2,1,3,2,false⟩]
                (.contra 2 2 1))
              (.seq [
                ⟨2,2,1,1,3,2,false⟩, ⟨2,2,2,1,3,3,true⟩]
                (.contra 2 2 3))))
          (.seq [
            ⟨2,2,2,2,2,2,false⟩, ⟨3,1,1,2,1,2,true⟩, ⟨2,1,2,1,2,2,false⟩, ⟨1,2,2,0,3,2,true⟩,
            ⟨1,2,2,0,3,3,true⟩]
            (.contra 1 2 3)))))

private def certSteep : RefuteCert :=
  .seq [
    ⟨1,-4,-4,1,-4,-4,false⟩, ⟨1,-4,-3,1,-4,-3,false⟩, ⟨1,-4,-2,1,-4,-2,false⟩, ⟨1,-4,-1,1,-4,-1,false⟩,
    ⟨1,-4,0,1,-4,0,false⟩, ⟨1,-4,1,1,-4,1,false⟩, ⟨1,-4,2,1,-4,2,false⟩, ⟨1,-4,3,1,-4,3,false⟩,
    ⟨1,-4,4,1,-4,4,false⟩, ⟨1,-3,-4,1,-3,-4,false⟩, ⟨1,-3,-3,1,-3,-3,false⟩, ⟨1,-3,-2,1,-3,-2,false⟩,
    ⟨1,-3,-1,1,-3,-1,false⟩, ⟨1,-3,0,1,-3,0,false⟩, ⟨1,-3,1,1,-3,1,false⟩, ⟨1,-3,2,1,-3,2,false⟩,
    ⟨1,-3,3,1,-3,3,false⟩, ⟨1,-3,4,1,-3,4,false⟩, ⟨1,-2,-4,1,-2,-4,false⟩, ⟨1,-2,-3,1,-2,-3,false⟩,
    ⟨1,-2,-2,1,-2,-2,false⟩, ⟨1,-2,-1,1,-2,-1,false⟩, ⟨1,-2,0,1,-2,0,false⟩, ⟨1,-2,1,1,-2,1,false⟩,
    ⟨1,-2,2,1,-2,2,false⟩, ⟨1,-2,3,1,-2,3,false⟩, ⟨1,-1,-4,1,-1,-4,false⟩, ⟨1,-1,-3,1,-1,-3,false⟩,
    ⟨1,-1,-2,1,-1,-2,false⟩, ⟨1,-1,-1,1,-1,-1,false⟩, ⟨1,-1,0,1,-1,0,false⟩, ⟨1,-1,1,1,-1,1,false⟩,
    ⟨1,-1,2,1,-1,2,false⟩, ⟨1,-1,3,1,-1,3,false⟩, ⟨1,0,-4,1,0,-4,false⟩, ⟨1,0,-3,1,0,-3,false⟩,
    ⟨1,0,-2,1,0,-2,false⟩, ⟨1,0,-1,1,0,-1,false⟩, ⟨1,0,0,1,0,0,false⟩, ⟨1,0,1,1,0,1,false⟩,
    ⟨1,0,2,1,0,2,false⟩, ⟨1,1,-4,1,1,-4,false⟩, ⟨1,1,-3,1,1,-3,false⟩, ⟨1,1,-2,1,1,-2,false⟩,
    ⟨1,1,-1,1,1,-1,false⟩, ⟨1,1,0,1,1,0,false⟩, ⟨1,1,1,1,1,1,false⟩, ⟨1,2,-4,1,2,-4,false⟩,
    ⟨1,2,-3,1,2,-3,false⟩, ⟨1,2,-2,1,2,-2,false⟩, ⟨1,2,-1,1,2,-1,false⟩, ⟨1,2,0,1,2,0,false⟩,
    ⟨1,3,-4,1,3,-4,false⟩, ⟨1,3,-3,1,3,-3,false⟩, ⟨1,3,-2,1,3,-2,false⟩, ⟨1,3,-1,1,3,-1,false⟩,
    ⟨1,4,-4,1,4,-4,false⟩, ⟨1,4,-3,1,4,-3,false⟩, ⟨1,4,-2,1,4,-2,false⟩, ⟨2,-3,-3,2,-3,-3,false⟩,
    ⟨2,-3,-2,2,-3,-2,false⟩, ⟨2,-3,-1,2,-3,-1,false⟩, ⟨2,-3,0,2,-3,0,false⟩, ⟨2,-3,1,2,-3,1,false⟩,
    ⟨2,-3,2,2,-3,2,false⟩, ⟨2,-3,3,2,-3,3,false⟩, ⟨2,-2,-3,2,-2,-3,false⟩, ⟨2,-2,-2,2,-2,-2,false⟩,
    ⟨2,-2,-1,2,-2,-1,false⟩, ⟨2,-2,0,2,-2,0,false⟩, ⟨2,-2,1,2,-2,1,false⟩, ⟨2,-2,2,2,-2,2,false⟩,
    ⟨2,-2,3,2,-2,3,false⟩, ⟨2,-1,-3,2,-1,-3,false⟩, ⟨2,-1,-2,2,-1,-2,false⟩, ⟨2,-1,-1,2,-1,-1,false⟩,
    ⟨2,-1,0,2,-1,0,false⟩, ⟨2,-1,1,2,-1,1,false⟩, ⟨2,-1,2,2,-1,2,false⟩, ⟨2,0,-3,2,0,-3,false⟩,
    ⟨2,0,-2,2,0,-2,false⟩, ⟨2,0,-1,2,0,-1,false⟩, ⟨2,0,0,2,0,0,false⟩, ⟨2,0,1,2,0,1,false⟩,
    ⟨2,1,-3,2,1,-3,false⟩, ⟨2,1,-2,2,1,-2,false⟩, ⟨2,1,-1,2,1,-1,false⟩, ⟨2,1,0,2,1,0,false⟩,
    ⟨2,2,-3,2,2,-3,false⟩, ⟨2,2,-2,2,2,-2,false⟩, ⟨2,2,-1,2,2,-1,false⟩, ⟨2,3,-3,2,3,-3,false⟩,
    ⟨2,3,-2,2,3,-2,false⟩, ⟨3,-2,-2,3,-2,-2,false⟩, ⟨3,-2,-1,3,-2,-1,false⟩, ⟨3,-2,0,3,-2,0,false⟩,
    ⟨3,-2,1,3,-2,1,false⟩, ⟨3,-2,2,3,-2,2,false⟩, ⟨3,-1,-2,3,-1,-2,false⟩, ⟨3,-1,-1,3,-1,-1,false⟩,
    ⟨3,-1,0,3,-1,0,false⟩, ⟨3,-1,1,3,-1,1,false⟩, ⟨3,0,-2,3,0,-2,false⟩, ⟨3,0,-1,3,0,-1,false⟩,
    ⟨3,0,0,3,0,0,false⟩, ⟨3,1,-2,3,1,-2,false⟩, ⟨3,1,-1,3,1,-1,false⟩, ⟨3,2,-2,3,2,-2,false⟩,
    ⟨4,-1,-1,4,-1,-1,false⟩, ⟨4,-1,0,4,-1,0,false⟩, ⟨4,0,-1,4,0,-1,false⟩]
    (.split 3 0 1
      (.seq [
        ⟨4,-1,1,4,-1,1,false⟩, ⟨4,0,0,4,0,0,false⟩]
        (.split 2 1 1
          (.seq [
            ⟨3,1,0,3,1,0,false⟩, ⟨4,1,-1,4,1,-1,false⟩, ⟨5,0,0,4,0,1,true⟩, ⟨5,0,0,4,1,0,true⟩,
            ⟨5,0,0,4,1,1,true⟩]
            (.split 2 2 0
              (.seq [
                ⟨3,2,-1,3,2,-1,false⟩, ⟨4,1,0,3,1,1,true⟩, ⟨4,1,0,3,2,0,true⟩, ⟨4,1,0,3,2,1,true⟩]
                (.split 3 0 2
                  (.seq [
                    ⟨4,0,1,3,-1,2,true⟩, ⟨4,0,1,3,1,2,true⟩, ⟨3,-1,2,2,-1,3,true⟩, ⟨3,-1,2,2,0,2,true⟩,
                    ⟨3,-1,2,2,0,3,true⟩, ⟨3,0,2,2,1,2,true⟩, ⟨3,0,2,2,1,3,true⟩, ⟨3,1,2,2,2,1,false⟩,
                    ⟨3,1,2,2,2,2,false⟩]
                    (.contra 3 1 1))
                  (.seq [
                    ⟨4,1,1,3,1,2,false⟩, ⟨4,0,1,3,-1,2,true⟩, ⟨3,-1,2,2,-1,3,true⟩, ⟨3,-1,2,2,0,2,true⟩,
                    ⟨3,-1,2,2,0,3,true⟩, ⟨2,0,2,1,0,3,true⟩, ⟨2,0,2,1,1,2,true⟩, ⟨2,0,2,1,1,3,true⟩,
                    ⟨1,1,2,0,1,3,true⟩, ⟨1,1,2,0,2,2,true⟩, ⟨1,1,2,0,2,3,true⟩]
                    (.split 1 (-1) 4
                      (.seq [
                        ⟨2,-1,3,1,-2,4,true⟩, ⟨2,-1,3,1,0,4,true⟩, ⟨1,-2,4,0,-2,5,true⟩, ⟨1,-2,4,0,-1,4,true⟩,
                        ⟨1,-2,4,0,-1,5,true⟩, ⟨1,-1,4,0,0,4,true⟩, ⟨1,-1,4,0,0,5,true⟩, ⟨1,0,3,0,1,4,false⟩]
                        (.contra 1 0 4))
                      (.seq [
                        ⟨2,0,3,1,0,4,false⟩, ⟨2,0,3,1,1,4,false⟩, ⟨2,-1,3,1,-2,4,true⟩, ⟨1,-2,4,0,-2,5,true⟩,
                        ⟨1,-2,4,0,-1,4,true⟩, ⟨1,-2,4,0,-1,5,true⟩]
                        (.split 2 3 (-1)
                          (.seq [
                            ⟨3,2,0,2,2,1,true⟩, ⟨3,2,0,2,3,0,true⟩, ⟨3,2,0,2,3,1,true⟩]
                            (.split 2 1 2
                              (.seq [
                                ⟨3,1,1,2,2,2,true⟩]
                                (.split 1 2 1
                                  (.seq [
                                    ⟨2,1,2,1,2,2,true⟩, ⟨2,1,2,1,2,3,true⟩, ⟨2,2,2,1,3,1,false⟩, ⟨2,2,2,1,3,2,false⟩,
                                    ⟨2,2,1,1,3,0,true⟩, ⟨1,3,0,0,3,1,true⟩, ⟨1,3,0,0,4,0,true⟩, ⟨1,3,0,0,4,1,true⟩,
                                    ⟨1,2,1,0,3,2,false⟩, ⟨1,3,1,0,4,2,true⟩]
                                    (.split 1 4 (-1)
                                      (.seq [
                                        ⟨2,3,0,1,4,0,true⟩, ⟨2,3,0,1,4,1,true⟩]
                                        (.contra 2 3 1))
                                      (.seq [
                                        ⟨1,4,-1,0,5,-1,true⟩, ⟨1,4,-1,0,5,0,true⟩, ⟨1,4,0,1,4,0,false⟩, ⟨1,4,1,1,4,1,false⟩]
                                        (.contra 2 3 0))))
                                  (.seq [
                                    ⟨1,2,1,0,3,1,true⟩, ⟨1,2,1,0,3,2,true⟩, ⟨1,2,2,1,2,2,false⟩, ⟨2,1,2,1,2,3,true⟩]
                                    (.contra 2 2 2))))
                              (.seq [
                                ⟨3,0,2,2,1,3,false⟩, ⟨3,1,1,2,2,2,false⟩, ⟨3,1,2,2,2,3,true⟩]
                                (.split 1 2 2
                                  (.seq [
                                    ⟨2,1,3,1,2,3,true⟩, ⟨2,1,3,1,2,4,true⟩, ⟨2,2,3,1,3,2,false⟩, ⟨2,1,2,1,2,1,false⟩,
                                    ⟨2,2,1,1,3,0,true⟩, ⟨2,2,1,1,3,1,true⟩, ⟨1,3,0,0,3,1,true⟩, ⟨1,3,0,0,4,0,true⟩,
                                    ⟨1,3,0,0,4,1,true⟩, ⟨1,3,1,0,3,2,false⟩, ⟨1,2,2,0,3,3,true⟩, ⟨1,2,3,0,1,4,false⟩,
                                    ⟨1,2,3,0,2,4,false⟩, ⟨1,2,3,0,3,4,false⟩, ⟨1,2,4,0,1,5,false⟩, ⟨1,0,3,0,0,4,true⟩,
                                    ⟨1,0,4,0,0,5,true⟩]
                                    (.contra 1 (-1) 4))
                                  (.seq [
                                    ⟨2,1,1,1,2,1,false⟩, ⟨2,1,2,1,2,3,false⟩, ⟨2,1,3,1,2,4,true⟩]
                                    (.contra 2 2 3))))))
                          (.seq [
                            ⟨2,3,-1,1,3,0,true⟩, ⟨2,3,-1,1,4,-1,true⟩, ⟨2,3,-1,1,4,0,true⟩, ⟨1,3,0,0,3,1,true⟩,
                            ⟨1,3,0,0,4,0,true⟩, ⟨1,3,0,0,4,1,true⟩, ⟨1,4,-1,0,5,-1,true⟩, ⟨1,4,-1,0,5,0,true⟩]
                            (.contra 1 4 0))))))))
              (.seq [
                ⟨2,2,0,1,2,1,true⟩, ⟨2,2,0,1,3,0,true⟩, ⟨2,2,0,1,3,1,true⟩, ⟨1,2,1,0,2,2,true⟩,
                ⟨1,2,1,0,3,1,true⟩, ⟨1,2,1,0,3,2,true⟩, ⟨1,3,0,0,4,0,true⟩, ⟨1,3,0,0,4,1,true⟩]
                (.contra 1 3 1))))
          (.seq [
            ⟨2,1,1,1,1,2,true⟩, ⟨2,1,1,1,2,1,true⟩, ⟨2,1,1,1,2,2,true⟩, ⟨1,1,2,0,1,3,true⟩,
            ⟨1,1,2,0,2,2,true⟩, ⟨1,1,2,0,2,3,true⟩, ⟨1,2,1,0,3,1,true⟩, ⟨1,2,1,0,3,2,true⟩]
            (.contra 1 2 2))))
      (.seq [
        ⟨3,0,1,2,0,2,true⟩, ⟨3,0,1,2,1,1,true⟩, ⟨3,0,1,2,1,2,true⟩, ⟨2,0,2,1,0,3,true⟩,
        ⟨2,0,2,1,1,2,true⟩, ⟨2,0,2,1,1,3,true⟩, ⟨2,1,1,1,2,1,true⟩, ⟨2,1,1,1,2,2,true⟩]
        (.contra 2 1 2)))

private theorem certMid_ok : checkCert (initStateFrom isMidCell) certMid = true := by
  decide +kernel

private theorem certSteep_ok : checkCert (initStateFrom isSteepCell) certSteep = true := by
  decide +kernel

/-- No initial configuration (finite or infinite) whose cells in `[-5, 5]²` lie
    inside the 28-cell mask `S_mid` can light `(0, 0)` at tick 5 in Life. -/
theorem unsat_S_mid (X : Config)
    (hX : ∀ x y : Int, -5 ≤ x → x ≤ 5 → -5 ≤ y → y ≤ 5 → X (x, y) = true → isMidCell (x, y) = true) :
    evolve life 5 X (0, 0) = false := by
  apply Bool.eq_false_iff.mpr
  intro hhit
  exact checkCert_sound (initStateFrom_sound isMidCell X hX hhit) certMid_ok

/-- No initial configuration (finite or infinite) whose cells in `[-5, 5]²` lie
    inside the 30-cell mask `S_steep` can light `(0, 0)` at tick 5 in Life. -/
theorem unsat_S_steep (X : Config)
    (hX : ∀ x y : Int, -5 ≤ x → x ≤ 5 → -5 ≤ y → y ≤ 5 → X (x, y) = true → isSteepCell (x, y) = true) :
    evolve life 5 X (0, 0) = false := by
  apply Bool.eq_false_iff.mpr
  intro hhit
  exact checkCert_sound (initStateFrom_sound isSteepCell X hX hhit) certSteep_ok

/-! ### Exact 5-Step Life Characterization, Asymptotic Tightening, and First `B6` Separation -/

private theorem budget_five_eq (p q : Int) :
    budget p q 5 = 2 * min (2 * max p (q - p)) (2 * q - p) + max p (q - p) := by
  unfold budget two one
  rw [show (5 / 2 : Nat) = 2 by decide, show (5 % 2 : Nat) = 1 by decide]
  simp

/-- Exact 5-step directional support drop in Conway's Game of Life (`B3/S23`)
    across the entire octant `0 ≤ p ≤ q`:
    - `5 * (q - p)` on `2*p ≤ q` (matching `budget p q 5`),
    - `5 * p` on `q < 2*p` and `5*p ≤ 3*q` (matching `budget p q 5`),
    - `3 * q` on `3*q < 5*p ≤ 5*q` (strictly tighter than `budget p q 5` whenever `p < q`). -/
def lifeFive (p q : Int) : Int :=
  if 2 * p ≤ q then 5 * (q - p) else min (5 * p) (3 * q)

/-- Universal sharp 5-step bound in Conway's Game of Life across the ENTIRE
    octant `0 ≤ p ≤ q` (valid for ALL finite and infinite configurations `X`). -/
theorem life_five (p q : Int) (nonneg : 0 ≤ p) (ordered : p ≤ q)
    (a : Int) (X : Config) (h : Above p q a X) :
    Above p q (a - lifeFive p q) (evolve life 5 X) := by
  intro x y lit
  have hbud := bound life (Or.inl rfl) p q nonneg ordered a X h 5 x y lit
  unfold lifeFive
  by_cases h2p : 2 * p ≤ q
  · rw [if_pos h2p]
    have hbeq : budget p q 5 = 5 * (q - p) := by
      rw [budget_five_eq]
      have hmax : max p (q - p) = q - p := by omega
      rw [hmax]
      have hmin : min (2 * (q - p)) (2 * q - p) = 2 * (q - p) := by omega
      rw [hmin]; omega
    rw [← hbeq]; exact hbud
  · rw [if_neg h2p]
    by_cases h5p : 5 * p ≤ 3 * q
    · have hm : min (5 * p) (3 * q) = 5 * p := by omega
      have hbeq : budget p q 5 = 5 * p := by
        rw [budget_five_eq]
        have hmax : max p (q - p) = p := by omega
        rw [hmax]
        have hmin : min (2 * p) (2 * q - p) = 2 * p := by omega
        rw [hmin]; omega
      rw [hm,← hbeq]; exact hbud
    · have hm : min (5 * p) (3 * q) = 3 * q := by omega
      rw [hm]
      by_cases hdiag : p = q
      · subst hdiag
        have hbeq : budget p p 5 = 3 * p := by
          rw [budget_five_eq]
          have hmax : max p (p - p) = p := by omega
          rw [hmax]
          have hmin : min (2 * p) (2 * p - p) = p := by omega
          rw [hmin]; omega
        rw [← hbeq]; exact hbud
      · have hcone : 3 * q < 5 * p ∧ p < q := by omega
        apply Int.le_of_not_gt
        intro far
        let Y : Config := shift (-x, -y) X
        have hYlit : evolve life 5 Y (0, 0) = true := by
          unfold Y
          rw [evolve_shift,shift]
          have hsub : sub (0, 0) (-x, -y) = (x, y) := by
            apply Prod.ext <;> simp [sub]
          rw [hsub]; exact lit
        have hYabove : ∀ u v : Int, Y (u, v) = true → 3 * q + 1 ≤ p * u + q * v := by
          intro u v hlive
          unfold Y shift at hlive
          have hsub : sub (u, v) (-x, -y) = (u + x, v + y) := by
            apply Prod.ext <;> simp [sub] <;> omega
          rw [hsub] at hlive
          have hab := h (u + x) (v + y) hlive
          rw [Int.mul_add,Int.mul_add] at hab
          omega
        by_cases hsteep : 2 * q ≤ 3 * p
        · have hsub : ∀ u v : Int, -5 ≤ u → u ≤ 5 → -5 ≤ v → v ≤ 5 →
              Y (u, v) = true → isSteepCell (u, v) = true := by
            intro u v hu1 hu2 hv1 hv2 hlive
            have hp := hYabove u v hlive
            unfold isSteepCell
            apply decide_eq_true
            apply Classical.byContradiction
            intro hnot
            have hsum : u + v ≤ 3 := by
              apply Int.le_of_not_gt
              intro hgt; exact hnot (Or.inl (by omega))
            by_cases hv3 : v ≤ 3
            · have hmul : p * (u + v) ≤ p * 3 := Int.mul_le_mul_of_nonneg_left hsum nonneg
              have hdiff : (q - p) * v ≤ (q - p) * 3 := Int.mul_le_mul_of_nonneg_left hv3 (by omega)
              rw [Int.mul_add] at hmul
              rw [Int.sub_mul,Int.sub_mul] at hdiff
              omega
            · by_cases hv4 : v = 4
              · subst hv4
                have hu2' : u ≤ -2 := by
                  have hne : u ≠ -1 := fun h => hnot (Or.inr (Or.inl (by rw [h])))
                  omega
                have hmul := Int.mul_le_mul_of_nonneg_left hu2' nonneg
                omega
              · have hv5 : v = 5 := by omega
                subst hv5
                have hu3 : u ≤ -3 := by
                  have hne : u ≠ -2 := fun h => hnot (Or.inr (Or.inr (by rw [h])))
                  omega
                have hmul := Int.mul_le_mul_of_nonneg_left hu3 nonneg
                omega
          have hf := unsat_S_steep Y hsub
          rw [hYlit] at hf; contradiction
        · have hsub : ∀ u v : Int, -5 ≤ u → u ≤ 5 → -5 ≤ v → v ≤ 5 →
              Y (u, v) = true → isMidCell (u, v) = true := by
            intro u v hu1 hu2 hv1 hv2 hlive
            have hp := hYabove u v hlive
            unfold isMidCell
            apply decide_eq_true
            apply Classical.byContradiction
            intro hnot
            by_cases hsum : u + v ≥ 4
            · by_cases h5 : (u, v) = (5, -1)
              · injection h5 with hu hv; subst hu; subst hv; omega
              · by_cases h4 : (u, v) = (4, 0)
                · injection h4 with hu hv; subst hu; subst hv; omega
                · by_cases h3 : (u, v) = (3, 1)
                  · injection h3 with hu hv; subst hu; subst hv; omega
                  · exact hnot (Or.inl ⟨hsum,h5,h4,h3⟩)
            · have hle3 : u + v ≤ 3 := by omega
              by_cases hv3 : v ≤ 3
              · have hmul : p * (u + v) ≤ p * 3 := Int.mul_le_mul_of_nonneg_left hle3 nonneg
                have hdiff : (q - p) * v ≤ (q - p) * 3 := Int.mul_le_mul_of_nonneg_left hv3 (by omega)
                rw [Int.mul_add] at hmul
                rw [Int.sub_mul,Int.sub_mul] at hdiff
                omega
              · by_cases hv4 : v = 4
                · subst hv4
                  have hu2' : u ≤ -2 := by
                    have hne : u ≠ -1 := fun h => hnot (Or.inr (Or.inl (by rw [h])))
                    omega
                  have hmul := Int.mul_le_mul_of_nonneg_left hu2' nonneg
                  omega
                · have hv5 : v = 5 := by omega
                  subst hv5
                  have hu4 : u ≤ -4 := by
                    have hne2 : u ≠ -2 := fun h => hnot (Or.inr (Or.inr (Or.inl (by rw [h]))))
                    have hne3 : u ≠ -3 := fun h => hnot (Or.inr (Or.inr (Or.inr (by rw [h]))))
                    omega
                  have hmul := Int.mul_le_mul_of_nonneg_left hu4 nonneg
                  omega
          have hf := unsat_S_mid Y hsub
          rw [hYlit] at hf; contradiction

/-- 14-cell universal witness attaining `lifeFive p q = min (5*p) (3*q)` across
    the ENTIRE steep half-octant `q ≤ 2*p ≤ 2*q` in Conway's Game of Life. -/
def w5LifeSteep : List Point :=
  [(-2,5),(-1,4),(0,3),(0,4),(0,5),(2,2),(2,3),(3,3),(4,1),(4,2),(5,0),(5,1),(5,3),(5,5)]

private theorem w5LifeSteep_hits :
    evolve life 5 (finitePattern w5LifeSteep) (0, 0) = true :=
  gEvolve_origin life w5LifeSteep 5 (by decide) (by decide +kernel)

theorem five_life_attained (p q : Int) (nonneg : 0 ≤ p) (ordered : p ≤ q) :
    ∃ cells : List Point, Above p q (lifeFive p q) (finitePattern cells) ∧
      evolve life 5 (finitePattern cells) (0, 0) = true := by
  by_cases low : 2 * p ≤ q
  · refine ⟨w5Low, listedCells _ _ _ _ ?_, w5Low_hits life (Or.inl rfl)⟩
    intro z hz
    simp only [w5Low,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [lifeFive,low] <;> omega
  · refine ⟨w5LifeSteep, listedCells _ _ _ _ ?_, w5LifeSteep_hits⟩
    intro z hz
    simp only [w5LifeSteep,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [lifeFive,low] <;> omega

/-- Complete exact 5-step directional support characterization for Conway's Game
    of Life across the ENTIRE octant `0 ≤ p ≤ q`. -/
theorem exact_five_life (p q : Int) (nonneg : 0 ≤ p) (ordered : p ≤ q) (b : Int) :
    Works life p q 5 b ↔ lifeFive p q ≤ b := by
  constructor
  · intro claim
    obtain ⟨cells,fit,live⟩ := five_life_attained p q nonneg ordered
    have := claim _ _ fit 0 0 live
    simp only [Int.mul_zero,Int.add_zero] at this
    omega
  · intro enough a X fit x y lit
    have := life_five p q nonneg ordered a X fit x y lit
    omega

/-- Exact iff characterization of the FIRST directional-support separation
    between Conway's Game of Life (`B3/S23`) and HighLife (`B36/S23`) at `t = 5`:
    Life is strictly tighter than HighLife at `t = 5` if and only if
    `3 * q < 5 * p ∧ p < q` (the open cone `3/5 < p/q < 1`). -/
theorem five_rule_separation_iff (p q : Int) (nonneg : 0 ≤ p) (ordered : p ≤ q) :
    (∃ b : Int, Works life p q 5 b ∧ ¬ Works highLife p q 5 b) ↔
      (3 * q < 5 * p ∧ p < q) := by
  constructor
  · rintro ⟨b,hL,hH⟩
    rw [exact_five_life p q nonneg ordered b] at hL
    rw [exact_five_highLife p q nonneg ordered b] at hH
    unfold lifeFive at hL
    rw [budget_five_eq] at hH
    by_cases h2p : 2 * p ≤ q
    · rw [if_pos h2p] at hL
      have hmax : max p (q - p) = q - p := by omega
      rw [hmax] at hH
      have hmin : min (2 * (q - p)) (2 * q - p) = 2 * (q - p) := by omega
      rw [hmin] at hH; omega
    · rw [if_neg h2p] at hL
      have hmax : max p (q - p) = p := by omega
      rw [hmax] at hH
      by_cases h3p : 3 * p ≤ 2 * q
      · have hmin : min (2 * p) (2 * q - p) = 2 * p := by omega
        rw [hmin] at hH; omega
      · have hmin : min (2 * p) (2 * q - p) = 2 * q - p := by omega
        rw [hmin] at hH; omega
  · rintro ⟨h1,h2⟩
    refine ⟨3 * q, ?_, ?_⟩
    · rw [exact_five_life p q nonneg ordered]
      unfold lifeFive
      rw [if_neg (by omega)]; omega
    · rw [exact_five_highLife p q nonneg ordered]
      rw [budget_five_eq]
      have hmax : max p (q - p) = p := by omega
      rw [hmax]; omega

/-- Concrete separation witness at `(2, 3)`: `Works life 2 3 5 9` holds while
    `Works highLife 2 3 5 9` fails (HighLife attains `budget 2 3 5 = 10` via `B6`). -/
theorem five_separation_2_3 :
    Works life 2 3 5 9 ∧ ¬ Works highLife 2 3 5 9 := by
  constructor
  · rw [exact_five_life 2 3 (by decide) (by decide)]; decide
  · rw [exact_five_highLife 2 3 (by decide) (by decide)]; decide

/-- Sharpened arbitrary-time directional support budget in Conway's Game of Life,
    iterating `lifeFive` in 5-step blocks plus the exact remainder `budget p q (t % 5)`. -/
def lifeBudget5 (p q : Int) (t : Nat) : Int :=
  ((t / 5 : Nat) : Int) * lifeFive p q + budget p q (t % 5)

theorem life_bound_five (p q : Int) (nonneg : 0 ≤ p) (ordered : p ≤ q)
    (a : Int) (X : Config) (h : Above p q a X) (t : Nat) :
    Above p q (a - lifeBudget5 p q t) (evolve life t X) := by
  have blocks (k : Nat) : Above p q (a - (k : Int) * lifeFive p q) (evolve life (5 * k) X) := by
    induction k with
    | zero => simpa [evolve] using h
    | succ k ih =>
      rw [Nat.mul_succ,evolve_add,Int.natCast_succ,Int.add_mul,Int.one_mul,
        show a - ((k : Int) * lifeFive p q + lifeFive p q) =
          a - (k : Int) * lifeFive p q - lifeFive p q by omega]
      exact life_five p q nonneg ordered _ _ ih
  have hrem := bound life (Or.inl rfl) p q nonneg ordered _ _ (blocks (t / 5)) (t % 5)
  rw [← evolve_add,Nat.div_add_mod] at hrem
  intro x y lit
  have := hrem x y lit
  unfold lifeBudget5
  omega

/-- Strict asymptotic tightening across the ENTIRE open cone `3/5 < p/q < 4/5`
    (`3 * q < 5 * p ∧ 5 * p < 4 * q`): for every `k ≥ 1`, `lifeBudget5 p q (5 * k)`
    strictly beats `PlanarSupport.budget p q (5 * k)` linearly in `k`
    (e.g., `9 * k` vs `10 * k` along `(2, 3)`, a 10% asymptotic speed-limit improvement). -/
theorem lifeBudget5_strict_gain (p q : Int) (nonneg : 0 ≤ p) (_ordered : p ≤ q)
    (h1 : 3 * q < 5 * p) (h2 : 5 * p < 4 * q) (k : Nat) (hk : 0 < k) :
    lifeBudget5 p q (5 * k) < budget p q (5 * k) := by
  have hdiv : (5 * k) / 5 = k := by omega
  have hmod : (5 * k) % 5 = 0 := by omega
  have hlf : lifeFive p q = 3 * q := by unfold lifeFive; rw [if_neg (by omega)]; omega
  have htwo : two p q = min (2 * p) (2 * q - p) := by unfold two one; omega
  have hone : one p q = p := by unfold one; omega
  have hlhs : lifeBudget5 p q (5 * k) = (k : Int) * (3 * q) := by
    unfold lifeBudget5; rw [hdiv,hmod,hlf]; simp [budget]
  rw [hlhs]
  unfold budget
  have hq2 : 2 * (3 * q) < 5 * two p q := by rw [htwo]; omega
  have hk0 : (0 : Int) < (k : Int) := by omega
  have hmul : (k : Int) * (2 * (3 * q)) < (k : Int) * (5 * two p q) :=
    Int.mul_lt_mul_of_pos_left hq2 hk0
  have h2lhs : 2 * ((k : Int) * (3 * q)) = (k : Int) * (2 * (3 * q)) := by
    rw [← Int.mul_assoc,Int.mul_comm 2 (k : Int),Int.mul_assoc]
  by_cases heven : (5 * k) % 2 = 0
  · rw [heven,Int.natCast_zero,Int.zero_mul,Int.add_zero]
    have hnat : 2 * ((5 * k) / 2) = 5 * k := by omega
    have he2 : (2 : Int) * (((5 * k) / 2 : Nat) : Int) = (k : Int) * 5 := by
      have : ((2 * ((5 * k) / 2) : Nat) : Int) = ((5 * k : Nat) : Int) := congrArg Nat.cast hnat
      simp only [Int.natCast_mul] at this
      omega
    have h2rhs : 2 * ((((5 * k) / 2 : Nat) : Int) * two p q) = (k : Int) * (5 * two p q) := by
      rw [← Int.mul_assoc,he2,Int.mul_assoc]
    omega
  · have hodd : (5 * k) % 2 = 1 := by omega
    rw [hodd,Int.natCast_one,Int.one_mul,hone]
    have hnat : 2 * ((5 * k) / 2) + 1 = 5 * k := by omega
    have he2 : (2 : Int) * (((5 * k) / 2 : Nat) : Int) = (k : Int) * 5 - 1 := by
      have : ((2 * ((5 * k) / 2) + 1 : Nat) : Int) = ((5 * k : Nat) : Int) := congrArg Nat.cast hnat
      simp only [Int.natCast_add,Int.natCast_mul] at this
      omega
    have h2rhs : 2 * ((((5 * k) / 2 : Nat) : Int) * two p q + p) =
        (k : Int) * (5 * two p q) + (2 * p - two p q) := by
      rw [Int.mul_add,← Int.mul_assoc,he2,Int.sub_mul,Int.one_mul,Int.mul_assoc]
      omega
    have hge : 0 ≤ 2 * p - two p q := by rw [htwo]; omega
    omega

/-- Even on the steeper cone `4/5 ≤ p/q < 1`, applying `life_five` once strictly
    tightens EVERY odd horizon `t = 2*j + 5` (`j ≥ 0`) by `q - p > 0`. -/
theorem life_odd_strict_gain (p q : Int) (nonneg : 0 ≤ p) (ordered : p ≤ q)
    (h1 : 3 * q < 5 * p) (h2 : p < q) (j : Nat) (a : Int) (X : Config) (h : Above p q a X) :
    Above p q (a - ((j : Int) * two p q + 3 * q)) (evolve life (2 * j + 5) X) ∧
    (j : Int) * two p q + 3 * q < budget p q (2 * j + 5) := by
  have h5 := life_five p q nonneg ordered a X h
  have hlf : lifeFive p q = 3 * q := by unfold lifeFive; rw [if_neg (by omega)]; omega
  rw [hlf] at h5
  have hrest := bound life (Or.inl rfl) p q nonneg ordered _ _ h5 (2 * j)
  rw [← evolve_add,Nat.add_comm 5 (2 * j)] at hrest
  have h2j : budget p q (2 * j) = (j : Int) * two p q := by
    unfold budget
    have hd : (2 * j) / 2 = j := by omega
    have hm : (2 * j) % 2 = 0 := by omega
    rw [hd,hm]; simp
  rw [h2j] at hrest
  refine ⟨fun x y lit => by have := hrest x y lit; omega, ?_⟩
  have hbud : budget p q (2 * j + 5) = (j : Int) * two p q + budget p q 5 := by
    unfold budget
    have hd : (2 * j + 5) / 2 = j + 2 := by omega
    have hm : (2 * j + 5) % 2 = 1 := by omega
    have hd5 : (5 : Nat) / 2 = 2 := by decide
    have hm5 : (5 : Nat) % 2 = 1 := by decide
    rw [hd,hm,hd5,hm5,Int.natCast_add,Int.add_mul]
    omega
  rw [hbud,budget_five_eq]
  have hmax : max p (q - p) = p := by omega
  rw [hmax]; omega

end CVLab.PlanarSupport
