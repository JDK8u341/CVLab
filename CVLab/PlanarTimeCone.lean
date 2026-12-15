import CVLab.PlanarDAG

namespace CVLab.PlanarCompose

open CVLab PlanarSupport PlanarRaster PlanarIndex PlanarResidual PlanarSchedule

/-! ### Piecewise-in-Time Causal Envelopes (`TimeCone`) & Exact 4-Axis Safe Horizons

Provides the causal-geometry foundation for closed interacting composition
`C = A ⋈ B` without re-expanding non-interacting substructures or re-evolving
pre-collision history:

1. **Exact 4-Axis Finite Safe Horizon (`ConeBox.safeHorizon`)**:
   - Returns `none` (∞) iff two `ConeBox`es are forever disjoint, or `some H`
     certifying `∀ t < H, Apart (evolve r t X) (evolve r t Y)` and therefore
     `∀ t ≤ H, evolve r t (merge X Y) = merge (evolve r t X) (evolve r t Y)`
     in O(1) integer division (supporting `H ~ 10^50` in microseconds!).
2. **Velocity-Preserving Global Enclosure (`ConeBox.rewindBy`, `ConeBox.encloseBefore`)**:
   - Encloses any finite pre-collision/collision window inside the asymptotic
     velocity cone of a settled tail WITHOUT widening `[vLo, vHi]`, so settled
     interactions `A ⋈ B` can immediately be tiled into `10^15`-element `array1D`s!
3. **Piecewise-in-Time Causal Envelopes (`TimeCone`)**:
   - Represents piecewise-linear spacetime envelopes as finite `(dur, List ConeBox)`
     stages followed by an infinite `tail : List ConeBox`, preserving tight
     per-component separation before, during, and after multi-stage collisions.
   - Closed under `translate`, `transform` ($D_4$), `advance`, `union`, `spliceAt`,
     exact multi-stage `safeHorizon`, `globalCone`, and guaranteed-unclipped
     point-in-time `windowAt` extraction (even at `t ~ 10^50`).
4. **Exact `array1D` Surgical Splitting (`arrayConfig_split`, `arrayAdmit_split_disjoint`)**:
   - Allows O(1) splitting of an arbitrary `n`-element `array1D` (e.g. `n = 10^15`)
     into unexpanded prefix `[0, lo)`, colliding slice `[lo, hi)`, and unexpanded
     suffix `[hi, n)`.
-/

/-! ### `Frame` inverse helper -/

def frameInv (f : Frame) : Frame :=
  if f.swap then ⟨true, f.negY, f.negX⟩ else f

theorem frameInv_read_eq_place (f : Frame) (p : Point) :
    (frameInv f).read p = f.place p := by
  rcases f with ⟨s,a,b⟩
  rcases p with ⟨x,y⟩
  cases s <;> cases a <;> cases b <;> simp [frameInv,Frame.read,Frame.place]

theorem frameRead_frameInv (f : Frame) (p : Point) :
    f.read ((frameInv f).read p) = p := by
  rw [frameInv_read_eq_place,Frame.read_place]

theorem frameInv_frameRead (f : Frame) (p : Point) :
    (frameInv f).read (f.read p) = p := by
  rw [frameInv_read_eq_place,Frame.place_read]

theorem frameInv_inv (f : Frame) : frameInv (frameInv f) = f := by
  rcases f with ⟨s,a,b⟩
  cases s <;> cases a <;> cases b <;> decide

/-! ### Pointwise `ConeBox.containsAt` algebra -/

namespace ConeBox

theorem containsAt_iff (B : ConeBox) (t : Nat) (p : Point) :
    B.containsAt t p = true ↔
      B.isEmpty = false ∧ ∀ ax : ConeAxis,
        B.loOf ax + (t : Int) * B.vLoOf ax ≤ (B.denom : Int) * ax.dot p ∧
        (B.denom : Int) * ax.dot p ≤ B.hiOf ax + (t : Int) * B.vHiOf ax := by
  unfold containsAt
  by_cases he : B.isEmpty = true
  · rw [if_pos he]; simp [he]
  · have hne : B.isEmpty = false := Bool.eq_false_iff.mpr he
    rw [if_neg he]
    simp only [hne,true_and,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨⟨h1,h2⟩,⟨h3,h4⟩⟩,⟨h5,h6⟩⟩,⟨h7,h8⟩⟩ ax
      cases ax
      · exact ⟨h1,h2⟩
      · exact ⟨h3,h4⟩
      · exact ⟨h5,h6⟩
      · exact ⟨h7,h8⟩
    · intro h
      exact ⟨⟨⟨h .axX,h .axY⟩,h .axDiagP⟩,h .axDiagM⟩

theorem inCone_iff_containsAt {r : Rule} (q : r false 0 = false) (B : ConeBox) (X : Config) :
    InCone r B X ↔ ∀ (t : Nat) (p : Point), evolve r t X p = true → B.containsAt t p = true := by
  unfold InCone
  by_cases he : B.isEmpty = true
  · rw [if_pos he]
    constructor
    · intro hX t p hp
      rw [hX,steady r emptyConfig (step_empty r q) t] at hp
      simp [emptyConfig] at hp
    · intro h
      funext p
      apply Bool.eq_false_iff.mpr
      intro hp
      have hc := h 0 p hp
      rw [containsAt_iff] at hc
      rw [he] at hc; exact Bool.noConfusion hc.1
  · have hne : B.isEmpty = false := Bool.eq_false_iff.mpr he
    rw [if_neg he]
    constructor
    · intro h t p hp
      exact (containsAt_iff B t p).mpr ⟨hne, h t p hp⟩
    · intro h t p hp ax
      exact ((containsAt_iff B t p).mp (h t p hp)).2 ax

theorem containsAt_empty (t : Nat) (p : Point) : empty.containsAt t p = false := by
  simp [containsAt,empty,mkOf]

theorem containsAt_translate (d : Point) (B : ConeBox) (t : Nat) (p : Point) :
    (B.translate d).containsAt t p = B.containsAt t (sub p d) := by
  apply Bool.eq_iff_iff.mpr
  rw [containsAt_iff,containsAt_iff]
  unfold translate
  by_cases he : B.isEmpty = true
  · rw [if_pos he]; simp [empty,mkOf,he]
  · have hne : B.isEmpty = false := Bool.eq_false_iff.mpr he
    rw [if_neg he]
    simp only [isEmpty_mkOf,denom_mkOf,loOf_mkOf,hiOf_mkOf,vLoOf_mkOf,vHiOf_mkOf,hne,true_and]
    constructor
    · intro h ax
      have h1 := h ax
      rw [ConeAxis.dot_sub,Int.mul_sub]
      omega
    · intro h ax
      have h1 := h ax
      rw [ConeAxis.dot_sub,Int.mul_sub] at h1
      omega

theorem containsAt_transform (f : Frame) (B : ConeBox) (t : Nat) (p : Point) :
    (B.transform f).containsAt t p = B.containsAt t (f.read p) := by
  apply Bool.eq_iff_iff.mpr
  rw [containsAt_iff,containsAt_iff]
  unfold transform
  by_cases he : B.isEmpty = true
  · rw [if_pos he]; simp [empty,mkOf,he]
  · have hne : B.isEmpty = false := Bool.eq_false_iff.mpr he
    rw [if_neg he]
    simp only [isEmpty_mkOf,denom_mkOf,loOf_mkOf,hiOf_mkOf,vLoOf_mkOf,vHiOf_mkOf,hne,true_and]
    constructor
    · intro h ax
      have hinv : ((ax.pullback (frameInv f)).2.pullback f) = ((ax.pullback (frameInv f)).1, ax) := by
        rcases f with ⟨s,a,b⟩; cases s <;> cases a <;> cases b <;> cases ax <;>
          simp [ConeAxis.pullback,ConeAxis.vec,frameInv,Frame.read]
      have h1 := h (ax.pullback (frameInv f)).2
      rw [hinv] at h1
      have hpb2 := ConeAxis.pullback_dot (frameInv f) ax (f.read p)
      rw [frameInv_frameRead] at hpb2
      cases hneg : (ax.pullback (frameInv f)).1
      · simp only [hneg,Bool.false_eq_true,ite_false] at h1 hpb2
        rw [hpb2]; exact h1
      · simp only [hneg,ite_true] at h1 hpb2
        rw [hpb2,Int.mul_neg]
        rw [Int.mul_neg,Int.mul_neg] at h1
        omega
    · intro h ax
      have hpb := ConeAxis.pullback_dot f ax p
      have h1 := h (ax.pullback f).2
      cases hneg : (ax.pullback f).1
      · simp only [hneg,Bool.false_eq_true,ite_false] at hpb ⊢
        rw [hpb]; exact h1
      · simp only [hneg,ite_true] at hpb ⊢
        rw [hpb,Int.mul_neg,Int.mul_neg,Int.mul_neg]
        omega

theorem containsAt_advance (dt : Nat) (B : ConeBox) (t : Nat) (p : Point) :
    (B.advance dt).containsAt t p = B.containsAt (dt + t) p := by
  apply Bool.eq_iff_iff.mpr
  rw [containsAt_iff,containsAt_iff]
  unfold advance
  by_cases he : B.isEmpty = true
  · rw [if_pos he]; simp [empty,mkOf,he]
  · have hne : B.isEmpty = false := Bool.eq_false_iff.mpr he
    rw [if_neg he]
    simp only [isEmpty_mkOf,denom_mkOf,loOf_mkOf,hiOf_mkOf,vLoOf_mkOf,vHiOf_mkOf,hne,true_and]
    constructor
    · intro h ax
      have h1 := h ax
      rw [Int.natCast_add,Int.add_mul,Int.add_mul]
      omega
    · intro h ax
      have h1 := h ax
      rw [Int.natCast_add,Int.add_mul,Int.add_mul] at h1
      omega

/-- Rewind a `ConeBox` anchored at local time `0` back by `T` ticks so that
    for every `t ≥ T`, `(B.rewindBy T).containsAt t p = B.containsAt (t - T) p`. -/
def rewindBy (T : Nat) (B : ConeBox) : ConeBox :=
  if B.isEmpty then empty
  else
    mkOf B.denom B.pos
      (fun ax => B.loOf ax - (T : Int) * B.vLoOf ax)
      (fun ax => B.hiOf ax - (T : Int) * B.vHiOf ax)
      B.vLoOf B.vHiOf false

theorem containsAt_rewindBy (T : Nat) (B : ConeBox) (t : Nat) (ht : T ≤ t) (p : Point) :
    (B.rewindBy T).containsAt t p = B.containsAt (t - T) p := by
  apply Bool.eq_iff_iff.mpr
  rw [containsAt_iff,containsAt_iff]
  unfold rewindBy
  by_cases he : B.isEmpty = true
  · rw [if_pos he]; simp [empty,mkOf,he]
  · have hne : B.isEmpty = false := Bool.eq_false_iff.mpr he
    rw [if_neg he]
    simp only [isEmpty_mkOf,denom_mkOf,loOf_mkOf,hiOf_mkOf,vLoOf_mkOf,vHiOf_mkOf,hne,true_and]
    have hsub : ((t - T : Nat) : Int) = (t : Int) - (T : Int) := by omega
    constructor
    · intro h ax
      have h1 := h ax
      rw [hsub,Int.sub_mul,Int.sub_mul]
      omega
    · intro h ax
      have h1 := h ax
      rw [hsub,Int.sub_mul,Int.sub_mul] at h1
      omega

private theorem containsAt_scale {B : ConeBox} {D : Nat} (hdvd : B.denom ∣ D)
    {t : Nat} {p : Point} (hc : B.containsAt t p = true) (ax : ConeAxis) :
    let s : Int := ((D / B.denom : Nat) : Int)
    s * B.loOf ax + (t : Int) * (s * B.vLoOf ax) ≤ (D : Int) * ax.dot p ∧
    (D : Int) * ax.dot p ≤ s * B.hiOf ax + (t : Int) * (s * B.vHiOf ax) := by
  have hb := ((containsAt_iff B t p).mp hc).2 ax
  have hmul : B.denom * (D / B.denom) = D := Nat.mul_div_cancel' hdvd
  have hs0 : (0 : Int) ≤ ((D / B.denom : Nat) : Int) := Int.ofNat_nonneg _
  have hlo := Int.mul_le_mul_of_nonneg_left hb.1 hs0
  have hhi := Int.mul_le_mul_of_nonneg_left hb.2 hs0
  rw [Int.mul_add] at hlo hhi
  have hDcast : ((D / B.denom : Nat) : Int) * ((B.denom : Int) * ax.dot p) = (D : Int) * ax.dot p := by
    rw [← Int.mul_assoc,Int.mul_comm ((D / B.denom : Nat) : Int) (B.denom : Int),
        ← Int.natCast_mul,hmul]
  have hvlo : ((D / B.denom : Nat) : Int) * ((t : Int) * B.vLoOf ax) =
      (t : Int) * (((D / B.denom : Nat) : Int) * B.vLoOf ax) := by
    rw [← Int.mul_assoc,Int.mul_comm ((D / B.denom : Nat) : Int) (t : Int),Int.mul_assoc]
  have hvhi : ((D / B.denom : Nat) : Int) * ((t : Int) * B.vHiOf ax) =
      (t : Int) * (((D / B.denom : Nat) : Int) * B.vHiOf ax) := by
    rw [← Int.mul_assoc,Int.mul_comm ((D / B.denom : Nat) : Int) (t : Int),Int.mul_assoc]
  dsimp only
  omega

theorem containsAt_union_left {A B : ConeBox} {t : Nat} {p : Point}
    (hA : A.containsAt t p = true) : (A.union B).containsAt t p = true := by
  have hAne : A.isEmpty = false := ((containsAt_iff A t p).mp hA).1
  unfold union
  simp only [hAne,Bool.false_eq_true,ite_false]
  by_cases hBe : B.isEmpty = true
  · rw [if_pos hBe]; exact hA
  · rw [if_neg hBe]
    rw [containsAt_iff]
    refine ⟨rfl, fun ax => ?_⟩
    have hsc := containsAt_scale (Nat.dvd_lcm_left A.denom B.denom) hA ax
    dsimp only at hsc
    simp only [denom_mkOf,loOf_mkOf,hiOf_mkOf,vLoOf_mkOf,vHiOf_mkOf]
    have ht0 : (0 : Int) ≤ (t : Int) := Int.ofNat_nonneg t
    have h1 := Int.mul_le_mul_of_nonneg_left
      (show min (((Nat.lcm A.denom B.denom / A.denom : Nat) : Int) * A.vLoOf ax)
                (((Nat.lcm A.denom B.denom / B.denom : Nat) : Int) * B.vLoOf ax) ≤
            (((Nat.lcm A.denom B.denom / A.denom : Nat) : Int) * A.vLoOf ax) by omega) ht0
    have h2 := Int.mul_le_mul_of_nonneg_left
      (show (((Nat.lcm A.denom B.denom / A.denom : Nat) : Int) * A.vHiOf ax) ≤
            max (((Nat.lcm A.denom B.denom / A.denom : Nat) : Int) * A.vHiOf ax)
                (((Nat.lcm A.denom B.denom / B.denom : Nat) : Int) * B.vHiOf ax) by omega) ht0
    omega

theorem containsAt_union_right {A B : ConeBox} {t : Nat} {p : Point}
    (hB : B.containsAt t p = true) : (A.union B).containsAt t p = true := by
  have hBne : B.isEmpty = false := ((containsAt_iff B t p).mp hB).1
  unfold union
  by_cases hAe : A.isEmpty = true
  · rw [if_pos hAe]; exact hB
  · rw [if_neg hAe]
    simp only [hBne,Bool.false_eq_true,ite_false]
    rw [containsAt_iff]
    refine ⟨rfl, fun ax => ?_⟩
    have hsc := containsAt_scale (Nat.dvd_lcm_right A.denom B.denom) hB ax
    dsimp only at hsc
    simp only [denom_mkOf,loOf_mkOf,hiOf_mkOf,vLoOf_mkOf,vHiOf_mkOf]
    have ht0 : (0 : Int) ≤ (t : Int) := Int.ofNat_nonneg t
    have h1 := Int.mul_le_mul_of_nonneg_left
      (show min (((Nat.lcm A.denom B.denom / A.denom : Nat) : Int) * A.vLoOf ax)
                (((Nat.lcm A.denom B.denom / B.denom : Nat) : Int) * B.vLoOf ax) ≤
            (((Nat.lcm A.denom B.denom / B.denom : Nat) : Int) * B.vLoOf ax) by omega) ht0
    have h2 := Int.mul_le_mul_of_nonneg_left
      (show (((Nat.lcm A.denom B.denom / B.denom : Nat) : Int) * B.vHiOf ax) ≤
            max (((Nat.lcm A.denom B.denom / A.denom : Nat) : Int) * A.vHiOf ax)
                (((Nat.lcm A.denom B.denom / B.denom : Nat) : Int) * B.vHiOf ax) by omega) ht0
    omega

/-- Static octagonal `ConeBox` (`v = 0`, `denom = 1`) from explicit 4-axis bounds. -/
def staticFromLoHi (lo hi : ConeAxis → Int) : ConeBox :=
  mkOf 1 Nat.zero_lt_one lo hi (fun _ => 0) (fun _ => 0) false

/-- Union of a list of `ConeBox`es. -/
def unionList : List ConeBox → ConeBox
  | [] => empty
  | B :: rest => B.union (unionList rest)

theorem containsAt_unionList {bs : List ConeBox} {B : ConeBox} (hmem : B ∈ bs)
    {t : Nat} {p : Point} (hc : B.containsAt t p = true) :
    (unionList bs).containsAt t p = true := by
  induction bs with
  | nil => simp at hmem
  | cons hd tl ih =>
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | htl
    · exact containsAt_union_left hc
    · exact containsAt_union_right (ih htl)

/-- Enlarge a `ConeBox` `V` (preserving `V`'s exact velocity interval `[vLo, vHi]`!)
    so that it ALSO encloses every point `p` satisfying `S.containsAt s p = true`
    at global time `t = tStart + s` for `0 ≤ s < dur`.
    When `V` is empty (e.g. post-annihilation), yields a static `v = 0` box covering `S`. -/
def encloseBefore (S : ConeBox) (tStart dur : Nat) (V : ConeBox) : ConeBox :=
  if S.isEmpty || dur == 0 then V
  else
    let sMax : Int := ((dur - 1 : Nat) : Int)
    if V.isEmpty then
      mkOf S.denom S.pos
        (fun ax => S.loOf ax + min 0 (sMax * S.vLoOf ax))
        (fun ax => S.hiOf ax + max 0 (sMax * S.vHiOf ax))
        (fun _ => 0) (fun _ => 0) false
    else
      let D := Nat.lcm S.denom V.denom
      have hD : 0 < D := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.ne_of_gt S.pos) (Nat.ne_of_gt V.pos))
      let sS : Int := ((D / S.denom : Nat) : Int)
      let sV : Int := ((D / V.denom : Nat) : Int)
      let t0 : Int := (tStart : Int)
      let t1 : Int := ((tStart + dur - 1 : Nat) : Int)
      mkOf D hD
        (fun ax =>
          let vL := sV * V.vLoOf ax
          let sLo := sS * (S.loOf ax + min 0 (sMax * S.vLoOf ax))
          min (sV * V.loOf ax) (sLo - max (t0 * vL) (t1 * vL)))
        (fun ax =>
          let vH := sV * V.vHiOf ax
          let sHi := sS * (S.hiOf ax + max 0 (sMax * S.vHiOf ax))
          max (sV * V.hiOf ax) (sHi - min (t0 * vH) (t1 * vH)))
        (fun ax => sV * V.vLoOf ax)
        (fun ax => sV * V.vHiOf ax)
        false

private theorem mul_le_max_endpoints (t t0 t1 v : Int) (h1 : t0 ≤ t) (h2 : t ≤ t1) :
    min (t0 * v) (t1 * v) ≤ t * v ∧ t * v ≤ max (t0 * v) (t1 * v) := by
  by_cases hv : 0 ≤ v
  · have a := Int.mul_le_mul_of_nonneg_right h1 hv
    have b := Int.mul_le_mul_of_nonneg_right h2 hv
    omega
  · have a := Int.mul_le_mul_of_nonneg_right h1 (by omega : 0 ≤ -v)
    have b := Int.mul_le_mul_of_nonneg_right h2 (by omega : 0 ≤ -v)
    rw [Int.mul_neg,Int.mul_neg] at a b
    omega

theorem containsAt_encloseBefore_post {S V : ConeBox} {tStart dur t : Nat} {p : Point}
    (hV : V.containsAt t p = true) :
    (encloseBefore S tStart dur V).containsAt t p = true := by
  have hVne : V.isEmpty = false := ((containsAt_iff V t p).mp hV).1
  unfold encloseBefore
  by_cases hskip : (S.isEmpty || dur == 0) = true
  · rw [if_pos hskip]; exact hV
  · rw [if_neg hskip]
    simp only [hVne,Bool.false_eq_true,ite_false]
    rw [containsAt_iff]
    refine ⟨rfl, fun ax => ?_⟩
    have hsc := containsAt_scale (Nat.dvd_lcm_right S.denom V.denom) hV ax
    dsimp only at hsc
    simp only [denom_mkOf,loOf_mkOf,hiOf_mkOf,vLoOf_mkOf,vHiOf_mkOf]
    omega

theorem containsAt_encloseBefore_pre {S V : ConeBox} {tStart dur s : Nat} {p : Point}
    (hs : s < dur) (hS : S.containsAt s p = true) :
    (encloseBefore S tStart dur V).containsAt (tStart + s) p = true := by
  have hSne : S.isEmpty = false := ((containsAt_iff S s p).mp hS).1
  have hdur0 : (dur == 0) = false := beq_false_of_ne (by omega)
  have hskip : (S.isEmpty || dur == 0) = false := by simp [hSne,hdur0]
  unfold encloseBefore
  rw [hskip]; simp only [Bool.false_eq_true,ite_false]
  have hs0 : (0 : Int) ≤ (s : Int) := Int.ofNat_nonneg s
  have hsle : (s : Int) ≤ ((dur - 1 : Nat) : Int) := by omega
  by_cases hVe : V.isEmpty = true
  · rw [if_pos hVe,containsAt_iff]
    refine ⟨rfl, fun ax => ?_⟩
    have hb := ((containsAt_iff S s p).mp hS).2 ax
    simp only [denom_mkOf,loOf_mkOf,hiOf_mkOf,vLoOf_mkOf,vHiOf_mkOf,Int.mul_zero,Int.add_zero]
    have h1 := mul_le_max_endpoints (s : Int) 0 ((dur - 1 : Nat) : Int) (S.vLoOf ax) hs0 hsle
    have h2 := mul_le_max_endpoints (s : Int) 0 ((dur - 1 : Nat) : Int) (S.vHiOf ax) hs0 hsle
    simp only [Int.zero_mul] at h1 h2
    omega
  · rw [if_neg hVe,containsAt_iff]
    refine ⟨rfl, fun ax => ?_⟩
    have hsc := containsAt_scale (Nat.dvd_lcm_left S.denom V.denom) hS ax
    dsimp only at hsc
    simp only [denom_mkOf,loOf_mkOf,hiOf_mkOf,vLoOf_mkOf,vHiOf_mkOf]
    let D := Nat.lcm S.denom V.denom
    let sS : Int := ((D / S.denom : Nat) : Int)
    let sV : Int := ((D / V.denom : Nat) : Int)
    have hsS0 : (0 : Int) ≤ sS := Int.ofNat_nonneg _
    have h1 := mul_le_max_endpoints (s : Int) 0 ((dur - 1 : Nat) : Int) (S.vLoOf ax) hs0 hsle
    have h2 := mul_le_max_endpoints (s : Int) 0 ((dur - 1 : Nat) : Int) (S.vHiOf ax) hs0 hsle
    simp only [Int.zero_mul] at h1 h2
    have hm1 := Int.mul_le_mul_of_nonneg_left h1.1 hsS0
    have hm2 := Int.mul_le_mul_of_nonneg_left h2.2 hsS0
    have hcomm1 : sS * ((s : Int) * S.vLoOf ax) = (s : Int) * (sS * S.vLoOf ax) := by
      rw [← Int.mul_assoc,Int.mul_comm sS (s : Int),Int.mul_assoc]
    have hcomm2 : sS * ((s : Int) * S.vHiOf ax) = (s : Int) * (sS * S.vHiOf ax) := by
      rw [← Int.mul_assoc,Int.mul_comm sS (s : Int),Int.mul_assoc]
    rw [hcomm1] at hm1
    rw [hcomm2] at hm2
    have ht1 : (tStart : Int) ≤ ((tStart + s : Nat) : Int) := by omega
    have ht2 : ((tStart + s : Nat) : Int) ≤ ((tStart + dur - 1 : Nat) : Int) := by omega
    have htvL := mul_le_max_endpoints ((tStart + s : Nat) : Int) (tStart : Int)
      ((tStart + dur - 1 : Nat) : Int) (sV * V.vLoOf ax) ht1 ht2
    have htvH := mul_le_max_endpoints ((tStart + s : Nat) : Int) (tStart : Int)
      ((tStart + dur - 1 : Nat) : Int) (sV * V.vHiOf ax) ht1 ht2
    have hdistL : sS * (S.loOf ax + min 0 (((dur - 1 : Nat) : Int) * S.vLoOf ax)) =
        sS * S.loOf ax + sS * min 0 (((dur - 1 : Nat) : Int) * S.vLoOf ax) := Int.mul_add ..
    have hdistH : sS * (S.hiOf ax + max 0 (((dur - 1 : Nat) : Int) * S.vHiOf ax)) =
        sS * S.hiOf ax + sS * max 0 (((dur - 1 : Nat) : Int) * S.vHiOf ax) := Int.mul_add ..
    change min (sV * V.loOf ax) (sS * (S.loOf ax + min 0 (((dur - 1 : Nat) : Int) * S.vLoOf ax)) -
          max ((tStart : Int) * (sV * V.vLoOf ax)) (((tStart + dur - 1 : Nat) : Int) * (sV * V.vLoOf ax))) +
        ((tStart + s : Nat) : Int) * (sV * V.vLoOf ax) ≤ (D : Int) * ax.dot p ∧
      (D : Int) * ax.dot p ≤
        max (sV * V.hiOf ax) (sS * (S.hiOf ax + max 0 (((dur - 1 : Nat) : Int) * S.vHiOf ax)) -
          min ((tStart : Int) * (sV * V.vHiOf ax)) (((tStart + dur - 1 : Nat) : Int) * (sV * V.vHiOf ax))) +
        ((tStart + s : Nat) : Int) * (sV * V.vHiOf ax)
    rw [hdistL,hdistH]
    dsimp only [D,sS,sV] at hm1 hm2 htvL htvH ⊢
    omega

end ConeBox

/-! ### Exact 4-Axis Finite Safe Horizon (`ConeBox.safeHorizon`) -/

/-- Extended-Nat maximum where `none` represents `∞`. -/
def optMax (a b : Option Nat) : Option Nat :=
  match a, b with
  | none, _ => none
  | _, none => none
  | some x, some y => some (max x y)

/-- Extended-Nat minimum where `none` represents `∞`. -/
def optMin (a b : Option Nat) : Option Nat :=
  match a, b with
  | none, y => y
  | x, none => x
  | some x, some y => some (min x y)

/-- Check `h ≤ o` in `ℕ ∪ {∞}` (`none = ∞`). -/
def optLe (h : Nat) : Option Nat → Bool
  | none => true
  | some m => decide (h ≤ m)

theorem optLe_of_optMax_left {h : Nat} {a b : Option Nat} (ha : optLe h a = true) :
    optLe h (optMax a b) = true := by
  cases a <;> cases b <;> simp [optMax,optLe] at ha ⊢ <;> omega

theorem optLe_of_optMax_right {h : Nat} {a b : Option Nat} (hb : optLe h b = true) :
    optLe h (optMax a b) = true := by
  cases a <;> cases b <;> simp [optMax,optLe] at hb ⊢ <;> omega

theorem optLe_optMax_iff (h : Nat) (a b : Option Nat) :
    optLe h (optMax a b) = true ↔ optLe h a = true ∨ optLe h b = true := by
  cases a <;> cases b <;> simp [optMax,optLe] <;> omega

theorem optLe_optMin_iff (h : Nat) (a b : Option Nat) :
    optLe h (optMin a b) = true ↔ optLe h a = true ∧ optLe h b = true := by
  cases a <;> cases b <;> simp [optMin,optLe] <;> omega

theorem optLe_mono {h1 h2 : Nat} {o : Option Nat} (hle : h1 ≤ h2) (ho : optLe h2 o = true) :
    optLe h1 o = true := by
  cases o <;> simp [optLe] at ho ⊢ <;> omega

/-- Exact safe horizon along directed axis `ax` (`A` strictly below `B` by `> 2 * ax.l1`).
    Returns `none` iff forever safe (`belowForeverAlong ax A B = true`), or `some H`
    certifying strict separation at every tick `t < H` in O(1) integer division! -/
def ConeBox.belowHorizonAlong (ax : ConeAxis) (A B : ConeBox) : Option Nat :=
  if A.isEmpty || B.isEmpty then none
  else
    let Da : Int := (A.denom : Int)
    let Db : Int := (B.denom : Int)
    let L : Int := Da * Db
    let gap : Int := Da * B.loOf ax - Db * A.hiOf ax - 2 * L * ax.l1
    let rate : Int := Db * A.vHiOf ax - Da * B.vLoOf ax
    if gap ≤ 0 then some 0
    else if rate ≤ 0 then none
    else some (((gap - 1) / rate + 1).toNat)

/-- Exact 4-axis symbolic safe horizon between two `ConeBox`es (`none` = forever safe,
    `some H` = strictly `Apart` for all `0 ≤ t < H`). -/
def ConeBox.safeHorizon (A B : ConeBox) : Option Nat :=
  if A.isEmpty || B.isEmpty then none
  else
    optMax
      (optMax (optMax (belowHorizonAlong .axX A B) (belowHorizonAlong .axX B A))
              (optMax (belowHorizonAlong .axY A B) (belowHorizonAlong .axY B A)))
      (optMax (optMax (belowHorizonAlong .axDiagP A B) (belowHorizonAlong .axDiagP B A))
              (optMax (belowHorizonAlong .axDiagM A B) (belowHorizonAlong .axDiagM B A)))

private theorem belowHorizonAlong_apart {ax : ConeAxis} {A B : ConeBox} {t : Nat} {p q : Point}
    (hp : A.containsAt t p = true) (hq : B.containsAt t q = true)
    (hsafe : optLe (t + 1) (ConeBox.belowHorizonAlong ax A B) = true) :
    ¬ within 2 p q := by
  have hA := (ConeBox.containsAt_iff A t p).mp hp
  have hB := (ConeBox.containsAt_iff B t q).mp hq
  unfold ConeBox.belowHorizonAlong at hsafe
  simp only [hA.1,hB.1,Bool.or_self,Bool.false_eq_true,ite_false] at hsafe
  let Da : Int := (A.denom : Int)
  let Db : Int := (B.denom : Int)
  let L : Int := Da * Db
  let gap : Int := Da * B.loOf ax - Db * A.hiOf ax - 2 * L * ax.l1
  let rate : Int := Db * A.vHiOf ax - Da * B.vLoOf ax
  have hDa0 : (0 : Int) < Da := by have := A.pos; omega
  have hDb0 : (0 : Int) < Db := by have := B.pos; omega
  have hL0 : (0 : Int) < L := Int.mul_pos hDa0 hDb0
  have hgapPos : 0 < gap := by
    by_cases hg : gap ≤ 0
    · change optLe (t + 1) (if gap ≤ 0 then some 0 else _) = true at hsafe
      rw [if_pos hg] at hsafe
      simp [optLe] at hsafe
    · omega
  have htrate : (t : Int) * rate < gap := by
    change optLe (t + 1) (if gap ≤ 0 then some 0 else if rate ≤ 0 then none else some (((gap - 1) / rate + 1).toNat)) = true at hsafe
    rw [if_neg (by omega : ¬ gap ≤ 0)] at hsafe
    by_cases hr : rate ≤ 0
    · have h0 : (t : Int) * rate ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos (Int.ofNat_nonneg t) hr
      omega
    · rw [if_neg hr] at hsafe
      simp only [optLe,decide_eq_true_eq] at hsafe
      have hrate0 : 0 < rate := by omega
      have hdiv0 : 0 ≤ (gap - 1) / rate := Int.ediv_nonneg (by omega) (by omega)
      have htle : (t : Int) ≤ (gap - 1) / rate := by omega
      have hmul := Int.mul_le_mul_of_nonneg_right htle (by omega : 0 ≤ rate)
      have hdm := Int.ediv_add_emod (gap - 1) rate
      have hrem := Int.emod_nonneg (gap - 1) (by omega : rate ≠ 0)
      have hcomm : rate * ((gap - 1) / rate) = ((gap - 1) / rate) * rate := Int.mul_comm ..
      omega
  have ha := (hA.2 ax).2
  have hb := (hB.2 ax).1
  have ha' := Int.mul_le_mul_of_nonneg_left ha (by omega : (0 : Int) ≤ Db)
  have hb' := Int.mul_le_mul_of_nonneg_left hb (by omega : (0 : Int) ≤ Da)
  rw [Int.mul_add] at ha' hb'
  have e1 : Db * (Da * ax.dot p) = L * ax.dot p := by
    dsimp only [L]; rw [← Int.mul_assoc,Int.mul_comm Db Da]
  have e2 : Da * (Db * ax.dot q) = L * ax.dot q := by
    dsimp only [L]; rw [← Int.mul_assoc]
  have e3 : Db * ((t : Int) * A.vHiOf ax) = (t : Int) * (Db * A.vHiOf ax) := by
    rw [← Int.mul_assoc,Int.mul_comm Db (t : Int),Int.mul_assoc]
  have e4 : Da * ((t : Int) * B.vLoOf ax) = (t : Int) * (Da * B.vLoOf ax) := by
    rw [← Int.mul_assoc,Int.mul_comm Da (t : Int),Int.mul_assoc]
  rw [e1,e3] at ha'
  rw [e2,e4] at hb'
  have htr : (t : Int) * rate = (t : Int) * (Db * A.vHiOf ax) - (t : Int) * (Da * B.vLoOf ax) :=
    Int.mul_sub ..
  have hwideL : L * (2 * ax.l1) < L * (ax.dot q - ax.dot p) := by
    rw [Int.mul_sub]
    have eL : L * (2 * ax.l1) = 2 * L * ax.l1 := by
      rw [← Int.mul_assoc,Int.mul_comm L 2]
    rw [eL]
    dsimp only [gap] at htrate
    omega
  have hwide : 2 * ax.l1 < ax.dot q - ax.dot p := by
    by_cases hlt : 2 * ax.l1 < ax.dot q - ax.dot p
    · exact hlt
    · have hmul := Int.mul_le_mul_of_nonneg_left (show ax.dot q - ax.dot p ≤ 2 * ax.l1 by omega)
        (by omega : (0 : Int) ≤ L)
      omega
  intro near
  exact ConeAxis.dot_apart ax p q hwide near

theorem ConeBox.safeHorizon_apart {A B : ConeBox} {t : Nat} {p q : Point}
    (hp : A.containsAt t p = true) (hq : B.containsAt t q = true)
    (hsafe : optLe (t + 1) (A.safeHorizon B) = true) :
    ¬ within 2 p q := by
  have hA := (ConeBox.containsAt_iff A t p).mp hp
  have hB := (ConeBox.containsAt_iff B t q).mp hq
  unfold ConeBox.safeHorizon at hsafe
  simp only [hA.1,hB.1,Bool.or_self,Bool.false_eq_true,ite_false,optLe_optMax_iff] at hsafe
  have symm {u v : Point} (h : ¬ within 2 v u) : ¬ within 2 u v := by
    intro near; exact h (by simp only [within] at near ⊢; omega)
  rcases hsafe with ((h | h) | (h | h)) | ((h | h) | (h | h))
  · exact belowHorizonAlong_apart hp hq h
  · exact symm (belowHorizonAlong_apart hq hp h)
  · exact belowHorizonAlong_apart hp hq h
  · exact symm (belowHorizonAlong_apart hq hp h)
  · exact belowHorizonAlong_apart hp hq h
  · exact symm (belowHorizonAlong_apart hq hp h)
  · exact belowHorizonAlong_apart hp hq h
  · exact symm (belowHorizonAlong_apart hq hp h)

/-- Prefix-merge evolution identity: if `X` and `Y` remain `Apart` for every `s < H`,
    then `evolve r t (merge X Y) = merge (evolve r t X) (evolve r t Y)` for ALL `t ≤ H`
    (including the boundary tick `t = H`!). -/
theorem merge_evolve_le (r : Rule) (q : r false 0 = false) (X Y : Config) (H : Nat)
    (hapart : ∀ s < H, Apart (evolve r s X) (evolve r s Y)) :
    ∀ t ≤ H, evolve r t (merge X Y) = merge (evolve r t X) (evolve r t Y) := by
  intro t ht
  exact merge_evolve r q X Y t (fun s hs => hapart s (Nat.lt_of_lt_of_le hs ht))

/-! ### Piecewise-in-Time Causal Envelopes (`TimeCone`) -/

/-- A piecewise-linear causal envelope over `[0, ∞)`:
    - `stages`: finite list of `(dur, boxes)` intervals covering `[T_i, T_i + dur)`
      in local time `s ∈ [0, dur)`,
    - `tail`: list of `ConeBox`es covering `[T_end, ∞)` in local time `s ∈ [0, ∞)`. -/
structure TimeCone where
  stages : List (Nat × List ConeBox)
  tail   : List ConeBox

namespace TimeCone

def empty : TimeCone := ⟨[], []⟩

def ofBox (B : ConeBox) : TimeCone :=
  if B.isEmpty then empty else ⟨[], [B]⟩

def ofBoxes (bs : List ConeBox) : TimeCone :=
  ⟨[], bs.filter (fun b => !b.isEmpty)⟩

private def boxesAtAux (t : Nat) : List (Nat × List ConeBox) → List ConeBox → Nat × List ConeBox
  | [], tail => (t, tail)
  | (dur, bs) :: rest, tail =>
    if t < dur then (t, bs) else boxesAtAux (t - dur) rest tail

/-- Active `(localTime, activeBoxes)` at global tick `t`. -/
def boxesAt (TC : TimeCone) (t : Nat) : Nat × List ConeBox :=
  boxesAtAux t TC.stages TC.tail

/-- Point containment check at global tick `t`. -/
def containsAt (TC : TimeCone) (t : Nat) (p : Point) : Bool :=
  let (lt, bs) := TC.boxesAt t
  bs.any (fun B => B.containsAt lt p)

theorem containsAt_iff (TC : TimeCone) (t : Nat) (p : Point) :
    TC.containsAt t p = true ↔
      ∃ B ∈ (TC.boxesAt t).2, B.containsAt (TC.boxesAt t).1 p = true := by
  simp [containsAt]

/-- Semantic invariant: `X` stays inside `TC` at every tick `t ∈ ℕ`. -/
def InTimeCone (r : Rule) (TC : TimeCone) (X : Config) : Prop :=
  ∀ (t : Nat) (p : Point), evolve r t X p = true → TC.containsAt t p = true

theorem inTimeCone_empty {r : Rule} (q : r false 0 = false) :
    InTimeCone r empty emptyConfig := by
  intro t p hp
  rw [steady r emptyConfig (step_empty r q) t] at hp
  simp [emptyConfig] at hp

theorem inTimeCone_emptyConfig {r : Rule} (q : r false 0 = false) (TC : TimeCone) :
    InTimeCone r TC emptyConfig := by
  intro t p hp
  rw [steady r emptyConfig (step_empty r q) t] at hp
  simp [emptyConfig] at hp

theorem inTimeCone_ofBox {r : Rule} (q : r false 0 = false) {B : ConeBox} {X : Config}
    (hB : ConeBox.InCone r B X) : InTimeCone r (ofBox B) X := by
  intro t p hp
  have hc := (ConeBox.inCone_iff_containsAt q B X).mp hB t p hp
  have hne : B.isEmpty = false := ((ConeBox.containsAt_iff B t p).mp hc).1
  unfold ofBox
  rw [hne]; simp only [Bool.false_eq_true,ite_false,containsAt_iff,boxesAt,boxesAtAux,List.mem_singleton]
  exact ⟨B, rfl, hc⟩

theorem containsAt_false_not_live {r : Rule} {TC : TimeCone} {X : Config}
    (hTC : InTimeCone r TC X) (t : Nat) (p : Point) (hf : TC.containsAt t p = false) :
    evolve r t X p = false := by
  apply Bool.eq_false_iff.mpr
  intro hp
  have := hTC t p hp
  rw [hf] at this; contradiction

/-- Spatial translation of a `TimeCone`. -/
def translate (d : Point) (TC : TimeCone) : TimeCone :=
  ⟨TC.stages.map (fun (dur, bs) => (dur, bs.map (ConeBox.translate d))),
   TC.tail.map (ConeBox.translate d)⟩

private theorem boxesAtAux_translate (d : Point) (t : Nat) (st : List (Nat × List ConeBox))
    (tl : List ConeBox) :
    boxesAtAux t (st.map fun (dur, bs) => (dur, bs.map (ConeBox.translate d))) (tl.map (ConeBox.translate d)) =
      let r := boxesAtAux t st tl
      (r.1, r.2.map (ConeBox.translate d)) := by
  induction st generalizing t with
  | nil => rfl
  | cons hd tlS ih =>
    rcases hd with ⟨dur,bs⟩
    dsimp only [List.map,boxesAtAux]
    split
    · rfl
    · exact ih (t - dur)

theorem containsAt_translate (d : Point) (TC : TimeCone) (t : Nat) (p : Point) :
    (TC.translate d).containsAt t p = TC.containsAt t (sub p d) := by
  apply Bool.eq_iff_iff.mpr
  simp only [containsAt_iff,translate,boxesAt,boxesAtAux_translate,List.mem_map]
  constructor
  · rintro ⟨_,⟨B,hmem,rfl⟩,hc⟩
    rw [ConeBox.containsAt_translate] at hc
    exact ⟨B,hmem,hc⟩
  · rintro ⟨B,hmem,hc⟩
    refine ⟨B.translate d, ⟨B,hmem,rfl⟩, ?_⟩
    rw [ConeBox.containsAt_translate]; exact hc

theorem inTimeCone_translate {r : Rule} (d : Point) {TC : TimeCone} {X : Config}
    (hTC : InTimeCone r TC X) : InTimeCone r (TC.translate d) (shift d X) := by
  intro t p hp
  rw [evolve_shift,shift] at hp
  rw [containsAt_translate]
  exact hTC t (sub p d) hp

/-- Exact $D_4$ transformation of a `TimeCone`. -/
def transform (f : Frame) (TC : TimeCone) : TimeCone :=
  ⟨TC.stages.map (fun (dur, bs) => (dur, bs.map (ConeBox.transform f))),
   TC.tail.map (ConeBox.transform f)⟩

private theorem boxesAtAux_transform (f : Frame) (t : Nat) (st : List (Nat × List ConeBox))
    (tl : List ConeBox) :
    boxesAtAux t (st.map fun (dur, bs) => (dur, bs.map (ConeBox.transform f))) (tl.map (ConeBox.transform f)) =
      let r := boxesAtAux t st tl
      (r.1, r.2.map (ConeBox.transform f)) := by
  induction st generalizing t with
  | nil => rfl
  | cons hd tlS ih =>
    rcases hd with ⟨dur,bs⟩
    dsimp only [List.map,boxesAtAux]
    split
    · rfl
    · exact ih (t - dur)

theorem containsAt_transform (f : Frame) (TC : TimeCone) (t : Nat) (p : Point) :
    (TC.transform f).containsAt t p = TC.containsAt t (f.read p) := by
  apply Bool.eq_iff_iff.mpr
  simp only [containsAt_iff,transform,boxesAt,boxesAtAux_transform,List.mem_map]
  constructor
  · rintro ⟨_,⟨B,hmem,rfl⟩,hc⟩
    rw [ConeBox.containsAt_transform] at hc
    exact ⟨B,hmem,hc⟩
  · rintro ⟨B,hmem,hc⟩
    refine ⟨B.transform f, ⟨B,hmem,rfl⟩, ?_⟩
    rw [ConeBox.containsAt_transform]; exact hc

theorem inTimeCone_transform {r : Rule} (f : Frame) {TC : TimeCone} {X : Config}
    (hTC : InTimeCone r TC X) : InTimeCone r (TC.transform f) (X ∘ f.read) := by
  intro t p hp
  rw [evolve_reindex r f.read (frameRead_add f) (frameRead_moore f)] at hp
  rw [containsAt_transform]
  exact hTC t (f.read p) hp

/-- Exact symbolic time advance of a `TimeCone` by arbitrary `dt : Nat`. -/
def advanceAux (dt : Nat) : List (Nat × List ConeBox) → List ConeBox → TimeCone
  | [], tail => ⟨[], tail.map (ConeBox.advance dt)⟩
  | (dur, bs) :: rest, tail =>
    if dt < dur then ⟨(dur - dt, bs.map (ConeBox.advance dt)) :: rest, tail⟩
    else advanceAux (dt - dur) rest tail

def advance (dt : Nat) (TC : TimeCone) : TimeCone :=
  advanceAux dt TC.stages TC.tail

theorem containsAt_advance (dt : Nat) (TC : TimeCone) (t : Nat) (p : Point) :
    (TC.advance dt).containsAt t p = TC.containsAt (dt + t) p := by
  rcases TC with ⟨st,tl⟩
  unfold advance
  induction st generalizing dt t with
  | nil =>
    apply Bool.eq_iff_iff.mpr
    simp only [advanceAux,containsAt_iff,boxesAt,boxesAtAux,List.mem_map]
    constructor
    · rintro ⟨_,⟨B,hmem,rfl⟩,hc⟩
      rw [ConeBox.containsAt_advance] at hc; exact ⟨B,hmem,hc⟩
    · rintro ⟨B,hmem,hc⟩
      exact ⟨B.advance dt, ⟨B,hmem,rfl⟩, by rw [ConeBox.containsAt_advance]; exact hc⟩
  | cons hd rest ih =>
    rcases hd with ⟨dur,bs⟩
    unfold advanceAux
    by_cases hlt : dt < dur
    · rw [if_pos hlt]
      by_cases ht : t < dur - dt
      · have hdt : dt + t < dur := by omega
        apply Bool.eq_iff_iff.mpr
        simp only [containsAt_iff,boxesAt,boxesAtAux,ht,hdt,ite_true,List.mem_map]
        constructor
        · rintro ⟨_,⟨B,hmem,rfl⟩,hc⟩
          rw [ConeBox.containsAt_advance] at hc; exact ⟨B,hmem,hc⟩
        · rintro ⟨B,hmem,hc⟩
          exact ⟨B.advance dt, ⟨B,hmem,rfl⟩, by rw [ConeBox.containsAt_advance]; exact hc⟩
      · have hdt : ¬ (dt + t < dur) := by omega
        have heq : t - (dur - dt) = dt + t - dur := by omega
        simp only [containsAt,boxesAt,boxesAtAux,ht,hdt,ite_false,heq]
    · rw [if_neg hlt]
      have hdt : ¬ (dt + t < dur) := by omega
      have heq : dt - dur + t = dt + t - dur := by omega
      have hrec := ih (dt - dur) t
      simp only [containsAt,boxesAt,boxesAtAux,hdt,ite_false] at hrec ⊢
      rw [← heq]; exact hrec

theorem inTimeCone_advance {r : Rule} (dt : Nat) {TC : TimeCone} {X : Config}
    (hTC : InTimeCone r TC X) : InTimeCone r (TC.advance dt) (evolve r dt X) := by
  intro t p hp
  rw [← evolve_add] at hp
  rw [containsAt_advance]
  exact hTC (dt + t) p hp

/-- Synchronize and merge two `TimeCone`s without merging individual `ConeBox`es into
    a coarse bounding box! -/
private def unionAux : List (Nat × List ConeBox) → List ConeBox →
    List (Nat × List ConeBox) → List ConeBox → TimeCone
  | [], tl1, [], tl2 => ⟨[], tl1 ++ tl2⟩
  | [], tl1, (d2, b2) :: r2, tl2 =>
    let rest := unionAux [] (tl1.map (ConeBox.advance d2)) r2 tl2
    ⟨(d2, tl1 ++ b2) :: rest.stages, rest.tail⟩
  | (d1, b1) :: r1, tl1, [], tl2 =>
    let rest := unionAux r1 tl1 [] (tl2.map (ConeBox.advance d1))
    ⟨(d1, b1 ++ tl2) :: rest.stages, rest.tail⟩
  | (d1, b1) :: r1, tl1, (d2, b2) :: r2, tl2 =>
    if d1 = d2 then
      let rest := unionAux r1 tl1 r2 tl2
      ⟨(d1, b1 ++ b2) :: rest.stages, rest.tail⟩
    else if d1 < d2 then
      let rest := unionAux r1 tl1 ((d2 - d1, b2.map (ConeBox.advance d1)) :: r2) tl2
      ⟨(d1, b1 ++ b2) :: rest.stages, rest.tail⟩
    else
      let rest := unionAux ((d1 - d2, b1.map (ConeBox.advance d2)) :: r1) tl1 r2 tl2
      ⟨(d2, b1 ++ b2) :: rest.stages, rest.tail⟩
termination_by s1 _ s2 _ => s1.length + s2.length

def union (TC1 TC2 : TimeCone) : TimeCone :=
  unionAux TC1.stages TC1.tail TC2.stages TC2.tail

private theorem containsAt_unionAux (s1 : List (Nat × List ConeBox)) (tl1 : List ConeBox)
    (s2 : List (Nat × List ConeBox)) (tl2 : List ConeBox) (t : Nat) (p : Point) :
    (unionAux s1 tl1 s2 tl2).containsAt t p =
      ((TimeCone.mk s1 tl1).containsAt t p || (TimeCone.mk s2 tl2).containsAt t p) := by
  induction n : s1.length + s2.length using Nat.strongRecOn generalizing s1 tl1 s2 tl2 t with
  | ind n ih =>
    match s1, s2 with
    | [], [] =>
      simp [unionAux,containsAt,boxesAt,boxesAtAux]
    | [], (d2, b2) :: r2 =>
      unfold unionAux; dsimp only
      by_cases ht : t < d2
      · simp [containsAt,boxesAt,boxesAtAux,ht]
      · simp only [containsAt,boxesAt,boxesAtAux,ht,ite_false]
        have hrec := ih (0 + r2.length) (by simp at n; omega) [] (tl1.map (ConeBox.advance d2)) r2 tl2 (t - d2) rfl
        have h1 : (TimeCone.mk [] (tl1.map (ConeBox.advance d2))).containsAt (t - d2) p =
            (TimeCone.mk [] tl1).containsAt t p := by
          have := containsAt_advance d2 ⟨[], tl1⟩ (t - d2) p
          simp only [advance,advanceAux] at this
          rw [this,show d2 + (t - d2) = t by omega]
        simp only [containsAt,boxesAt,boxesAtAux] at hrec h1
        rw [hrec,h1]
    | (d1, b1) :: r1, [] =>
      unfold unionAux; dsimp only
      by_cases ht : t < d1
      · simp [containsAt,boxesAt,boxesAtAux,ht]
      · simp only [containsAt,boxesAt,boxesAtAux,ht,ite_false]
        have hrec := ih (r1.length + 0) (by simp at n; omega) r1 tl1 [] (tl2.map (ConeBox.advance d1)) (t - d1) rfl
        have h2 : (TimeCone.mk [] (tl2.map (ConeBox.advance d1))).containsAt (t - d1) p =
            (TimeCone.mk [] tl2).containsAt t p := by
          have := containsAt_advance d1 ⟨[], tl2⟩ (t - d1) p
          simp only [advance,advanceAux] at this
          rw [this,show d1 + (t - d1) = t by omega]
        simp only [containsAt,boxesAt,boxesAtAux] at hrec h2
        rw [hrec,h2]
    | (d1, b1) :: r1, (d2, b2) :: r2 =>
      unfold unionAux
      by_cases heq : d1 = d2
      · rw [if_pos heq]; subst heq; dsimp only
        by_cases ht : t < d1
        · simp [containsAt,boxesAt,boxesAtAux,ht]
        · simp only [containsAt,boxesAt,boxesAtAux,ht,ite_false]
          exact ih (r1.length + r2.length) (by simp at n; omega) r1 tl1 r2 tl2 (t - d1) rfl
      · rw [if_neg heq]
        by_cases hlt : d1 < d2
        · rw [if_pos hlt]; dsimp only
          by_cases ht : t < d1
          · have ht2 : t < d2 := by omega
            simp [containsAt,boxesAt,boxesAtAux,ht,ht2]
          · simp only [containsAt,boxesAt,boxesAtAux,ht,ite_false]
            have hrec := ih (r1.length + (r2.length + 1)) (by simp at n; omega) r1 tl1
              ((d2 - d1, b2.map (ConeBox.advance d1)) :: r2) tl2 (t - d1) (by simp)
            have h2 : (TimeCone.mk ((d2 - d1, b2.map (ConeBox.advance d1)) :: r2) tl2).containsAt (t - d1) p =
                (TimeCone.mk ((d2, b2) :: r2) tl2).containsAt t p := by
              have := containsAt_advance d1 ⟨(d2, b2) :: r2, tl2⟩ (t - d1) p
              simp only [advance,advanceAux,hlt,ite_true] at this
              rw [this,show d1 + (t - d1) = t by omega]
            simp only [containsAt,boxesAt] at hrec h2
            rw [hrec,h2]; rfl
        · rw [if_neg hlt]; dsimp only
          have hgt : d2 < d1 := by omega
          by_cases ht : t < d2
          · have ht1 : t < d1 := by omega
            simp [containsAt,boxesAt,boxesAtAux,ht,ht1]
          · simp only [containsAt,boxesAt,boxesAtAux,ht,ite_false]
            have hrec := ih ((r1.length + 1) + r2.length) (by simp at n; omega)
              ((d1 - d2, b1.map (ConeBox.advance d2)) :: r1) tl1 r2 tl2 (t - d2) (by simp)
            have h1 : (TimeCone.mk ((d1 - d2, b1.map (ConeBox.advance d2)) :: r1) tl1).containsAt (t - d2) p =
                (TimeCone.mk ((d1, b1) :: r1) tl1).containsAt t p := by
              have := containsAt_advance d2 ⟨(d1, b1) :: r1, tl1⟩ (t - d2) p
              simp only [advance,advanceAux,hgt,ite_true] at this
              rw [this,show d2 + (t - d2) = t by omega]
            simp only [containsAt,boxesAt] at hrec h1
            rw [hrec,h1]; rfl

theorem containsAt_union (TC1 TC2 : TimeCone) (t : Nat) (p : Point) :
    (TC1.union TC2).containsAt t p = (TC1.containsAt t p || TC2.containsAt t p) :=
  containsAt_unionAux TC1.stages TC1.tail TC2.stages TC2.tail t p

theorem inTimeCone_union_left {r : Rule} {TC1 TC2 : TimeCone} {X : Config}
    (h1 : InTimeCone r TC1 X) : InTimeCone r (TC1.union TC2) X := by
  intro t p hp; rw [containsAt_union,h1 t p hp]; rfl

theorem inTimeCone_union_right {r : Rule} {TC1 TC2 : TimeCone} {X : Config}
    (h2 : InTimeCone r TC2 X) : InTimeCone r (TC1.union TC2) X := by
  intro t p hp; rw [containsAt_union,h2 t p hp]; simp

/-- Take the prefix of `TC` over `[0, rem)` and splice `post` starting at global time `rem`. -/
private def splicePrefix : Nat → List (Nat × List ConeBox) → List ConeBox → List (Nat × List ConeBox)
  | 0, _, _ => []
  | rem + 1, [], tl => [(rem + 1, tl)]
  | rem + 1, (dur, bs) :: rest, tl =>
    if rem + 1 ≤ dur then [(rem + 1, bs)]
    else (dur, bs) :: splicePrefix (rem + 1 - dur) rest tl

def spliceAt (tSplit : Nat) (pre post : TimeCone) : TimeCone :=
  ⟨splicePrefix tSplit pre.stages pre.tail ++ post.stages, post.tail⟩

private theorem boxesAtAux_append (a b : List (Nat × List ConeBox)) (tl : List ConeBox) (t : Nat) :
    boxesAtAux t (a ++ b) tl =
      if t < (a.map Prod.fst).sum then boxesAtAux t a tl
      else boxesAtAux (t - (a.map Prod.fst).sum) b tl := by
  induction a generalizing t with
  | nil => simp [boxesAtAux]
  | cons hd rest ih =>
    rcases hd with ⟨dur,bs⟩
    simp only [List.cons_append,List.map_cons,List.sum_cons,boxesAtAux]
    by_cases ht : t < dur
    · have hsum : t < dur + (rest.map Prod.fst).sum := by omega
      rw [if_pos ht,if_pos hsum,if_pos ht]
    · rw [if_neg ht,ih (t - dur)]
      by_cases hsum : t < dur + (rest.map Prod.fst).sum
      · have hsub : t - dur < (rest.map Prod.fst).sum := by omega
        rw [if_pos hsum,if_pos hsub,if_neg ht]
      · have hsub : ¬ (t - dur < (rest.map Prod.fst).sum) := by omega
        rw [if_neg hsum,if_neg hsub]
        have heq : t - dur - (rest.map Prod.fst).sum = t - (dur + (rest.map Prod.fst).sum) := by omega
        rw [heq]

private theorem splicePrefix_sum (rem : Nat) (st : List (Nat × List ConeBox)) (tl : List ConeBox) :
    ((splicePrefix rem st tl).map Prod.fst).sum = rem := by
  induction st generalizing rem with
  | nil =>
    cases rem <;> simp [splicePrefix]
  | cons hd rest ih =>
    rcases hd with ⟨dur,bs⟩
    cases rem with
    | zero => simp [splicePrefix]
    | succ r =>
      unfold splicePrefix
      by_cases hle : r + 1 ≤ dur
      · rw [if_pos hle]; simp
      · rw [if_neg hle]; simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem boxesAtAux_splicePrefix (rem : Nat) (st : List (Nat × List ConeBox))
    (tl1 tl2 : List ConeBox) (t : Nat) (ht : t < rem) :
    boxesAtAux t (splicePrefix rem st tl1) tl2 = boxesAtAux t st tl1 := by
  induction st generalizing rem t with
  | nil =>
    cases rem with
    | zero => omega
    | succ r => simp [splicePrefix,boxesAtAux,ht]
  | cons hd rest ih =>
    rcases hd with ⟨dur,bs⟩
    cases rem with
    | zero => omega
    | succ r =>
      unfold splicePrefix
      by_cases hle : r + 1 ≤ dur
      · rw [if_pos hle]
        have htd : t < dur := by omega
        simp [boxesAtAux,ht,htd]
      · rw [if_neg hle]
        simp only [boxesAtAux]
        by_cases htd : t < dur
        · rw [if_pos htd,if_pos htd]
        · rw [if_neg htd,if_neg htd]
          exact ih (r + 1 - dur) (t - dur) (by omega)

theorem containsAt_spliceAt (tSplit : Nat) (pre post : TimeCone) (t : Nat) (p : Point) :
    (spliceAt tSplit pre post).containsAt t p =
      if t < tSplit then pre.containsAt t p else post.containsAt (t - tSplit) p := by
  unfold spliceAt containsAt boxesAt
  rw [boxesAtAux_append,splicePrefix_sum]
  by_cases ht : t < tSplit
  · rw [if_pos ht,if_pos ht,boxesAtAux_splicePrefix tSplit pre.stages pre.tail post.tail t ht]
  · rw [if_neg ht,if_neg ht]

theorem inTimeCone_spliceAt {r : Rule} (tSplit : Nat) {pre post : TimeCone} {X Y : Config}
    (hpre : ∀ t < tSplit, ∀ p, evolve r t X p = true → pre.containsAt t p = true)
    (hpost : InTimeCone r post Y) (hlink : evolve r tSplit X = Y) :
    InTimeCone r (spliceAt tSplit pre post) X := by
  intro t p hp
  rw [containsAt_spliceAt]
  by_cases ht : t < tSplit
  · rw [if_pos ht]; exact hpre t ht p hp
  · rw [if_neg ht]
    have heq : t = tSplit + (t - tSplit) := by omega
    rw [heq,evolve_add,hlink] at hp
    exact hpost (t - tSplit) p hp

/-! ### Exact Multi-Stage `TimeCone.safeHorizon` -/

private def listSafeHorizon (bs1 bs2 : List ConeBox) : Option Nat :=
  bs1.foldl (fun acc b1 =>
    bs2.foldl (fun acc2 b2 => optMin acc2 (b1.safeHorizon b2)) acc) none

private theorem optLe_foldl_min {α : Type} (xs : List α) (f : α → Option Nat) (init : Option Nat) (h : Nat) :
    optLe h (xs.foldl (fun acc x => optMin acc (f x)) init) = true ↔
      optLe h init = true ∧ ∀ x ∈ xs, optLe h (f x) = true := by
  induction xs generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons,ih,optLe_optMin_iff,List.mem_cons,forall_eq_or_imp,and_assoc]

private theorem listSafeHorizon_apart {bs1 bs2 : List ConeBox} {t : Nat} {p q : Point}
    {b1 b2 : ConeBox} (h1 : b1 ∈ bs1) (h2 : b2 ∈ bs2)
    (hp : b1.containsAt t p = true) (hq : b2.containsAt t q = true)
    (hsafe : optLe (t + 1) (listSafeHorizon bs1 bs2) = true) :
    ¬ within 2 p q := by
  unfold listSafeHorizon at hsafe
  have houter : ∀ a ∈ bs1, ∀ b ∈ bs2, optLe (t + 1) (a.safeHorizon b) = true := by
    have step : ∀ (xs : List ConeBox) (init : Option Nat),
        optLe (t + 1) (xs.foldl (fun acc b1 => bs2.foldl (fun acc2 b2 => optMin acc2 (b1.safeHorizon b2)) acc) init) = true →
        ∀ a ∈ xs, ∀ b ∈ bs2, optLe (t + 1) (a.safeHorizon b) = true := by
      intro xs
      induction xs with
      | nil => intro _ _ _ h; simp at h
      | cons hd tl ih =>
        intro init hfold a ha b hb
        simp only [List.foldl_cons] at hfold
        simp only [List.mem_cons] at ha
        rcases ha with rfl | htl
        · have hpre : ∀ (ys : List ConeBox) (acc : Option Nat),
              optLe (t + 1) (ys.foldl (fun a b1 => bs2.foldl (fun a2 b2 => optMin a2 (b1.safeHorizon b2)) a) acc) = true →
              optLe (t + 1) acc = true := by
            intro ys
            induction ys with
            | nil => intro acc h; exact h
            | cons y yr ihy =>
              intro acc h
              simp only [List.foldl_cons] at h
              exact ((optLe_foldl_min bs2 _ acc (t + 1)).mp (ihy _ h)).1
          exact ((optLe_foldl_min bs2 _ init (t + 1)).mp (hpre tl _ hfold)).2 b hb
        · exact ih _ hfold a htl b hb
    exact step bs1 none hsafe
  exact ConeBox.safeHorizon_apart hp hq (houter b1 h1 b2 h2)

/-- Exact multi-stage safe horizon between two `TimeCone`s (`none` = forever disjoint,
    `some H` = strictly `Apart` for all `0 ≤ t < H`). -/
private def safeHorizonAux : List (Nat × List ConeBox) → List ConeBox →
    List (Nat × List ConeBox) → List ConeBox → Option Nat
  | [], tl1, [], tl2 => listSafeHorizon tl1 tl2
  | [], tl1, (d2, b2) :: r2, tl2 =>
    let seg := listSafeHorizon tl1 b2
    if optLe d2 seg then
      match safeHorizonAux [] (tl1.map (ConeBox.advance d2)) r2 tl2 with
      | none => none
      | some h => some (d2 + h)
    else seg
  | (d1, b1) :: r1, tl1, [], tl2 =>
    let seg := listSafeHorizon b1 tl2
    if optLe d1 seg then
      match safeHorizonAux r1 tl1 [] (tl2.map (ConeBox.advance d1)) with
      | none => none
      | some h => some (d1 + h)
    else seg
  | (d1, b1) :: r1, tl1, (d2, b2) :: r2, tl2 =>
    let d := min d1 d2
    let seg := listSafeHorizon b1 b2
    if optLe d seg then
      let next :=
        if d1 = d2 then safeHorizonAux r1 tl1 r2 tl2
        else if d1 < d2 then safeHorizonAux r1 tl1 ((d2 - d1, b2.map (ConeBox.advance d1)) :: r2) tl2
        else safeHorizonAux ((d1 - d2, b1.map (ConeBox.advance d2)) :: r1) tl1 r2 tl2
      match next with
      | none => none
      | some h => some (d + h)
    else seg
termination_by s1 _ s2 _ => s1.length + s2.length

def safeHorizon (TC1 TC2 : TimeCone) : Option Nat :=
  safeHorizonAux TC1.stages TC1.tail TC2.stages TC2.tail

def disjointForever (TC1 TC2 : TimeCone) : Bool :=
  (safeHorizon TC1 TC2).isNone

def safeAtLeast (h : Nat) (TC1 TC2 : TimeCone) : Bool :=
  optLe h (safeHorizon TC1 TC2)

private theorem safeHorizonAux_apart (s1 : List (Nat × List ConeBox)) (tl1 : List ConeBox)
    (s2 : List (Nat × List ConeBox)) (tl2 : List ConeBox) (t : Nat) (p q : Point)
    (hp : (TimeCone.mk s1 tl1).containsAt t p = true)
    (hq : (TimeCone.mk s2 tl2).containsAt t q = true)
    (hsafe : optLe (t + 1) (safeHorizonAux s1 tl1 s2 tl2) = true) :
    ¬ within 2 p q := by
  induction n : s1.length + s2.length using Nat.strongRecOn generalizing s1 tl1 s2 tl2 t with
  | ind n ih =>
    match s1, s2 with
    | [], [] =>
      unfold safeHorizonAux at hsafe
      rw [containsAt_iff] at hp hq
      rcases hp with ⟨b1,h1,hc1⟩
      rcases hq with ⟨b2,h2,hc2⟩
      exact listSafeHorizon_apart h1 h2 hc1 hc2 hsafe
    | [], (d2, b2) :: r2 =>
      unfold safeHorizonAux at hsafe
      dsimp only at hsafe
      by_cases hseg : optLe d2 (listSafeHorizon tl1 b2) = true
      · rw [if_pos hseg] at hsafe
        by_cases ht : t < d2
        · rw [containsAt_iff] at hp hq
          simp only [boxesAt,boxesAtAux,ht,ite_true] at hp hq
          rcases hp with ⟨b1,h1,hc1⟩
          rcases hq with ⟨bx,h2,hc2⟩
          exact listSafeHorizon_apart h1 h2 hc1 hc2 (optLe_mono (by omega) hseg)
        · have hrecSafe : optLe (t - d2 + 1) (safeHorizonAux [] (tl1.map (ConeBox.advance d2)) r2 tl2) = true := by
            cases hnxt : safeHorizonAux [] (tl1.map (ConeBox.advance d2)) r2 tl2 with
            | none => rfl
            | some h =>
              rw [hnxt] at hsafe
              simp only [optLe,decide_eq_true_eq] at hsafe ⊢; omega
          have hp' : (TimeCone.mk [] (tl1.map (ConeBox.advance d2))).containsAt (t - d2) p = true := by
            have := containsAt_advance d2 ⟨[], tl1⟩ (t - d2) p
            simp only [advance,advanceAux] at this
            rw [this,show d2 + (t - d2) = t by omega]; exact hp
          have hq' : (TimeCone.mk r2 tl2).containsAt (t - d2) q = true := by
            simp only [containsAt,boxesAt,boxesAtAux,ht,ite_false] at hq; exact hq
          exact ih (0 + r2.length) (by simp at n; omega) [] _ r2 tl2 (t - d2) hp' hq' hrecSafe rfl
      · rw [if_neg hseg] at hsafe
        have ht : t < d2 := by
          cases hls : listSafeHorizon tl1 b2 with
          | none => simp [hls,optLe] at hseg
          | some m =>
            rw [hls] at hseg hsafe
            simp only [optLe,decide_eq_true_eq,decide_eq_false_iff_not] at hseg hsafe
            omega
        rw [containsAt_iff] at hp hq
        simp only [boxesAt,boxesAtAux,ht,ite_true] at hp hq
        rcases hp with ⟨b1,h1,hc1⟩
        rcases hq with ⟨bx,h2,hc2⟩
        exact listSafeHorizon_apart h1 h2 hc1 hc2 hsafe
    | (d1, b1) :: r1, [] =>
      unfold safeHorizonAux at hsafe
      dsimp only at hsafe
      by_cases hseg : optLe d1 (listSafeHorizon b1 tl2) = true
      · rw [if_pos hseg] at hsafe
        by_cases ht : t < d1
        · rw [containsAt_iff] at hp hq
          simp only [boxesAt,boxesAtAux,ht,ite_true] at hp hq
          rcases hp with ⟨bx,h1,hc1⟩
          rcases hq with ⟨b2,h2,hc2⟩
          exact listSafeHorizon_apart h1 h2 hc1 hc2 (optLe_mono (by omega) hseg)
        · have hrecSafe : optLe (t - d1 + 1) (safeHorizonAux r1 tl1 [] (tl2.map (ConeBox.advance d1))) = true := by
            cases hnxt : safeHorizonAux r1 tl1 [] (tl2.map (ConeBox.advance d1)) with
            | none => rfl
            | some h =>
              rw [hnxt] at hsafe
              simp only [optLe,decide_eq_true_eq] at hsafe ⊢; omega
          have hp' : (TimeCone.mk r1 tl1).containsAt (t - d1) p = true := by
            simp only [containsAt,boxesAt,boxesAtAux,ht,ite_false] at hp; exact hp
          have hq' : (TimeCone.mk [] (tl2.map (ConeBox.advance d1))).containsAt (t - d1) q = true := by
            have := containsAt_advance d1 ⟨[], tl2⟩ (t - d1) q
            simp only [advance,advanceAux] at this
            rw [this,show d1 + (t - d1) = t by omega]; exact hq
          exact ih (r1.length + 0) (by simp at n; omega) r1 tl1 [] _ (t - d1) hp' hq' hrecSafe rfl
      · rw [if_neg hseg] at hsafe
        have ht : t < d1 := by
          cases hls : listSafeHorizon b1 tl2 with
          | none => simp [hls,optLe] at hseg
          | some m =>
            rw [hls] at hseg hsafe
            simp only [optLe,decide_eq_true_eq,decide_eq_false_iff_not] at hseg hsafe
            omega
        rw [containsAt_iff] at hp hq
        simp only [boxesAt,boxesAtAux,ht,ite_true] at hp hq
        rcases hp with ⟨bx,h1,hc1⟩
        rcases hq with ⟨b2,h2,hc2⟩
        exact listSafeHorizon_apart h1 h2 hc1 hc2 hsafe
    | (d1, b1) :: r1, (d2, b2) :: r2 =>
      unfold safeHorizonAux at hsafe
      dsimp only at hsafe
      by_cases hseg : optLe (min d1 d2) (listSafeHorizon b1 b2) = true
      · rw [if_pos hseg] at hsafe
        by_cases ht : t < min d1 d2
        · have ht1 : t < d1 := by omega
          have ht2 : t < d2 := by omega
          rw [containsAt_iff] at hp hq
          simp only [boxesAt,boxesAtAux,ht1,ht2,ite_true] at hp hq
          rcases hp with ⟨bx1,h1,hc1⟩
          rcases hq with ⟨bx2,h2,hc2⟩
          exact listSafeHorizon_apart h1 h2 hc1 hc2 (optLe_mono (by omega) hseg)
        · by_cases heq : d1 = d2
          · rw [if_pos heq] at hsafe
            have hmin : min d1 d2 = d1 := by omega
            have ht1 : ¬ (t < d1) := by omega
            have ht2 : ¬ (t < d2) := by omega
            have hrecSafe : optLe (t - d1 + 1) (safeHorizonAux r1 tl1 r2 tl2) = true := by
              cases hnxt : safeHorizonAux r1 tl1 r2 tl2 with
              | none => rfl
              | some h =>
                rw [hnxt,hmin] at hsafe
                simp only [optLe,decide_eq_true_eq] at hsafe ⊢; omega
            have hp' : (TimeCone.mk r1 tl1).containsAt (t - d1) p = true := by
              simp only [containsAt,boxesAt,boxesAtAux,ht1,ite_false] at hp; exact hp
            have hq' : (TimeCone.mk r2 tl2).containsAt (t - d1) q = true := by
              simp only [containsAt,boxesAt,boxesAtAux,ht2,ite_false] at hq; rw [heq]; exact hq
            exact ih (r1.length + r2.length) (by simp at n; omega) r1 tl1 r2 tl2 (t - d1) hp' hq' hrecSafe rfl
          · rw [if_neg heq] at hsafe
            by_cases hlt : d1 < d2
            · rw [if_pos hlt] at hsafe
              have hmin : min d1 d2 = d1 := by omega
              have ht1 : ¬ (t < d1) := by omega
              have hrecSafe : optLe (t - d1 + 1)
                  (safeHorizonAux r1 tl1 ((d2 - d1, b2.map (ConeBox.advance d1)) :: r2) tl2) = true := by
                cases hnxt : safeHorizonAux r1 tl1 ((d2 - d1, b2.map (ConeBox.advance d1)) :: r2) tl2 with
                | none => rfl
                | some h =>
                  rw [hnxt,hmin] at hsafe
                  simp only [optLe,decide_eq_true_eq] at hsafe ⊢; omega
              have hp' : (TimeCone.mk r1 tl1).containsAt (t - d1) p = true := by
                simp only [containsAt,boxesAt,boxesAtAux,ht1,ite_false] at hp; exact hp
              have hq' : (TimeCone.mk ((d2 - d1, b2.map (ConeBox.advance d1)) :: r2) tl2).containsAt (t - d1) q = true := by
                have := containsAt_advance d1 ⟨(d2, b2) :: r2, tl2⟩ (t - d1) q
                simp only [advance,advanceAux,hlt,ite_true] at this
                rw [this,show d1 + (t - d1) = t by omega]; exact hq
              exact ih (r1.length + (r2.length + 1)) (by simp at n; omega) r1 tl1 _ tl2 (t - d1) hp' hq' hrecSafe (by simp)
            · rw [if_neg hlt] at hsafe
              have hgt : d2 < d1 := by omega
              have hmin : min d1 d2 = d2 := by omega
              have ht2 : ¬ (t < d2) := by omega
              have hrecSafe : optLe (t - d2 + 1)
                  (safeHorizonAux ((d1 - d2, b1.map (ConeBox.advance d2)) :: r1) tl1 r2 tl2) = true := by
                cases hnxt : safeHorizonAux ((d1 - d2, b1.map (ConeBox.advance d2)) :: r1) tl1 r2 tl2 with
                | none => rfl
                | some h =>
                  rw [hnxt,hmin] at hsafe
                  simp only [optLe,decide_eq_true_eq] at hsafe ⊢; omega
              have hp' : (TimeCone.mk ((d1 - d2, b1.map (ConeBox.advance d2)) :: r1) tl1).containsAt (t - d2) p = true := by
                have := containsAt_advance d2 ⟨(d1, b1) :: r1, tl1⟩ (t - d2) p
                simp only [advance,advanceAux,hgt,ite_true] at this
                rw [this,show d2 + (t - d2) = t by omega]; exact hp
              have hq' : (TimeCone.mk r2 tl2).containsAt (t - d2) q = true := by
                simp only [containsAt,boxesAt,boxesAtAux,ht2,ite_false] at hq; exact hq
              exact ih ((r1.length + 1) + r2.length) (by simp at n; omega) _ tl1 r2 tl2 (t - d2) hp' hq' hrecSafe (by simp)
      · rw [if_neg hseg] at hsafe
        have ht : t < min d1 d2 := by
          cases hls : listSafeHorizon b1 b2 with
          | none => simp [hls,optLe] at hseg
          | some m =>
            rw [hls] at hseg hsafe
            simp only [optLe,decide_eq_true_eq,decide_eq_false_iff_not] at hseg hsafe
            omega
        have ht1 : t < d1 := by omega
        have ht2 : t < d2 := by omega
        rw [containsAt_iff] at hp hq
        simp only [boxesAt,boxesAtAux,ht1,ht2,ite_true] at hp hq
        rcases hp with ⟨bx1,h1,hc1⟩
        rcases hq with ⟨bx2,h2,hc2⟩
        exact listSafeHorizon_apart h1 h2 hc1 hc2 hsafe

theorem safeAtLeast_sound {r : Rule} (q : r false 0 = false)
    {TC1 TC2 : TimeCone} {X Y : Config} {H : Nat}
    (h1 : InTimeCone r TC1 X) (h2 : InTimeCone r TC2 Y)
    (hsafe : safeAtLeast H TC1 TC2 = true) :
    (∀ t < H, Apart (evolve r t X) (evolve r t Y)) ∧
    (∀ t ≤ H, evolve r t (merge X Y) = merge (evolve r t X) (evolve r t Y)) := by
  have hapart : ∀ t < H, Apart (evolve r t X) (evolve r t Y) := by
    intro t ht p p' hp hp'
    exact safeHorizonAux_apart TC1.stages TC1.tail TC2.stages TC2.tail t p p'
      (h1 t p hp) (h2 t p' hp') (optLe_mono (by omega) hsafe)
  exact ⟨hapart, merge_evolve_le r q X Y H hapart⟩

theorem disjointForever_sound {r : Rule} (q : r false 0 = false)
    {TC1 TC2 : TimeCone} {X Y : Config}
    (h1 : InTimeCone r TC1 X) (h2 : InTimeCone r TC2 Y)
    (hdisj : disjointForever TC1 TC2 = true) :
    (∀ t : Nat, Apart (evolve r t X) (evolve r t Y)) ∧
    (∀ t : Nat, evolve r t (merge X Y) = merge (evolve r t X) (evolve r t Y)) ∧
    InTimeCone r (TC1.union TC2) (merge X Y) := by
  have hnone : safeHorizon TC1 TC2 = none := Option.isNone_iff_eq_none.mp hdisj
  have hapart : ∀ t : Nat, Apart (evolve r t X) (evolve r t Y) := by
    intro t
    exact (safeAtLeast_sound q h1 h2 (by simp [safeAtLeast,hnone,optLe])).1 t (Nat.lt_succ_self t)
  have hev : ∀ t : Nat, evolve r t (merge X Y) = merge (evolve r t X) (evolve r t Y) :=
    fun t => merge_evolve r q X Y t (fun s _ => hapart s)
  have hU : InTimeCone r (TC1.union TC2) (merge X Y) := by
    intro t p hp
    rw [hev t,merge,Bool.or_eq_true] at hp
    rw [containsAt_union,Bool.or_eq_true]
    rcases hp with hp1 | hp2
    · exact Or.inl (h1 t p hp1)
    · exact Or.inr (h2 t p hp2)
  exact ⟨hapart,hev,hU⟩

theorem safeHorizon_some_sound {r : Rule} (q : r false 0 = false)
    {TC1 TC2 : TimeCone} {X Y : Config} {H : Nat}
    (h1 : InTimeCone r TC1 X) (h2 : InTimeCone r TC2 Y)
    (hsome : safeHorizon TC1 TC2 = some H) :
    (∀ t < H, Apart (evolve r t X) (evolve r t Y)) ∧
    (∀ t ≤ H, evolve r t (merge X Y) = merge (evolve r t X) (evolve r t Y)) :=
  safeAtLeast_sound q h1 h2 (by simp [safeAtLeast,hsome,optLe])

/-! ### Global Single-`ConeBox` Collapse & Guaranteed-Unclipped `windowAt` -/

private def globalConeAux (tOff : Nat) : List (Nat × List ConeBox) → List ConeBox → ConeBox
  | [], tail => (ConeBox.unionList tail).rewindBy tOff
  | (dur, bs) :: rest, tail =>
    let V := globalConeAux (tOff + dur) rest tail
    ConeBox.encloseBefore (ConeBox.unionList bs) tOff dur V

/-- Collapse a `TimeCone` into a single valid `ConeBox` covering ALL `t ≥ 0`
    while preserving the tail's asymptotic velocity interval `[vLo, vHi]`! -/
def globalCone (TC : TimeCone) : ConeBox :=
  globalConeAux 0 TC.stages TC.tail

private theorem containsAt_globalConeAux (tOff : Nat) (st : List (Nat × List ConeBox))
    (tl : List ConeBox) (t : Nat) (p : Point)
    (hc : (TimeCone.mk st tl).containsAt t p = true) :
    (globalConeAux tOff st tl).containsAt (tOff + t) p = true := by
  induction st generalizing tOff t with
  | nil =>
    unfold globalConeAux
    rw [ConeBox.containsAt_rewindBy tOff _ (tOff + t) (by omega),Nat.add_sub_cancel_left]
    rw [containsAt_iff] at hc
    rcases hc with ⟨B,hmem,hB⟩
    exact ConeBox.containsAt_unionList hmem hB
  | cons hd rest ih =>
    rcases hd with ⟨dur,bs⟩
    unfold globalConeAux
    by_cases ht : t < dur
    · rw [containsAt_iff] at hc
      simp only [boxesAt,boxesAtAux,ht,ite_true] at hc
      rcases hc with ⟨B,hmem,hB⟩
      exact ConeBox.containsAt_encloseBefore_pre ht (ConeBox.containsAt_unionList hmem hB)
    · have hc' : (TimeCone.mk rest tl).containsAt (t - dur) p = true := by
        simp only [containsAt,boxesAt,boxesAtAux,ht,ite_false] at hc; exact hc
      have hrec := ih (tOff + dur) (t - dur) hc'
      rw [show tOff + dur + (t - dur) = tOff + t by omega] at hrec
      exact ConeBox.containsAt_encloseBefore_post hrec

theorem inTimeCone_globalCone {r : Rule} (q : r false 0 = false) {TC : TimeCone} {X : Config}
    (hTC : InTimeCone r TC X) : ConeBox.InCone r TC.globalCone X := by
  rw [ConeBox.inCone_iff_containsAt q]
  intro t p hp
  have := containsAt_globalConeAux 0 TC.stages TC.tail t p (hTC t p hp)
  simpa using this

/-- Guaranteed-unclipped rectangular bounding box `(x0, y0, w, h)` covering EVERY point
    `p` with `TC.containsAt t p = true` at global tick `t` (even for `t ~ 10^50`!). -/
def windowAt (TC : TimeCone) (t : Nat) : Option (Int × Int × Nat × Nat) :=
  let (lt, bs) := TC.boxesAt t
  let B := ConeBox.unionList bs
  if B.isEmpty then none
  else
    let D : Int := (B.denom : Int)
    let xMin : Int := (B.loX + (lt : Int) * B.vxLo) / D - 1
    let xMax : Int := (B.hiX + (lt : Int) * B.vxHi) / D + 1
    let yMin : Int := (B.loY + (lt : Int) * B.vyLo) / D - 1
    let yMax : Int := (B.hiY + (lt : Int) * B.vyHi) / D + 1
    if xMin ≤ xMax && yMin ≤ yMax then
      some (xMin, yMin, (xMax - xMin + 1).toNat, (yMax - yMin + 1).toNat)
    else none

private theorem int_div_le_bound (a b d : Int) (hd : 0 < d) (h : a ≤ d * b) :
    a / d - 1 ≤ b := by
  have hdm := Int.ediv_add_emod a d
  have hm0 := Int.emod_nonneg a (by omega : d ≠ 0)
  have hm1 := Int.emod_lt_of_pos a hd
  by_cases hlt : b < a / d - 1
  · have hmul := Int.mul_le_mul_of_nonneg_left (show b + 2 ≤ a / d by omega) (by omega : 0 ≤ d)
    rw [Int.mul_add] at hmul; omega
  · omega

private theorem int_le_div_bound (a b d : Int) (hd : 0 < d) (h : d * b ≤ a) :
    b ≤ a / d + 1 := by
  have hdm := Int.ediv_add_emod a d
  have hm0 := Int.emod_nonneg a (by omega : d ≠ 0)
  have hm1 := Int.emod_lt_of_pos a hd
  by_cases hgt : a / d + 1 < b
  · have hmul := Int.mul_le_mul_of_nonneg_left (show a / d + 2 ≤ b by omega) (by omega : 0 ≤ d)
    rw [Int.mul_add] at hmul; omega
  · omega

theorem windowAt_covers {TC : TimeCone} {t : Nat} {p : Point}
    (hc : TC.containsAt t p = true) :
    ∃ x0 y0 w h, TC.windowAt t = some (x0, y0, w, h) ∧
      x0 ≤ p.1 ∧ p.1 < x0 + (w : Int) ∧ y0 ≤ p.2 ∧ p.2 < y0 + (h : Int) := by
  rw [containsAt_iff] at hc
  rcases hc with ⟨B0,hmem,hB0⟩
  have hU := ConeBox.containsAt_unionList hmem hB0
  have hUi := (ConeBox.containsAt_iff _ _ _).mp hU
  unfold windowAt
  dsimp only
  rw [hUi.1]; simp only [Bool.false_eq_true,ite_false]
  let U := ConeBox.unionList (TC.boxesAt t).2
  let lt := (TC.boxesAt t).1
  let D : Int := (U.denom : Int)
  have hD : 0 < D := by have := U.pos; omega
  have hx := hUi.2 .axX
  have hy := hUi.2 .axY
  simp only [ConeBox.loOf,ConeBox.hiOf,ConeBox.vLoOf,ConeBox.vHiOf,ConeAxis.dot] at hx hy
  have hx1 : (U.loX + (lt : Int) * U.vxLo) / D - 1 ≤ p.1 := int_div_le_bound _ _ D hD hx.1
  have hx2 : p.1 ≤ (U.hiX + (lt : Int) * U.vxHi) / D + 1 := int_le_div_bound _ _ D hD hx.2
  have hy1 : (U.loY + (lt : Int) * U.vyLo) / D - 1 ≤ p.2 := int_div_le_bound _ _ D hD hy.1
  have hy2 : p.2 ≤ (U.hiY + (lt : Int) * U.vyHi) / D + 1 := int_le_div_bound _ _ D hD hy.2
  have hok : ((U.loX + (lt : Int) * U.vxLo) / D - 1 ≤ (U.hiX + (lt : Int) * U.vxHi) / D + 1 &&
      (U.loY + (lt : Int) * U.vyLo) / D - 1 ≤ (U.hiY + (lt : Int) * U.vyHi) / D + 1) = true := by
    simp only [Bool.and_eq_true,decide_eq_true_eq]; omega
  refine ⟨(U.loX + (lt : Int) * U.vxLo) / D - 1,
          (U.loY + (lt : Int) * U.vyLo) / D - 1,
          ((U.hiX + (lt : Int) * U.vxHi) / D + 1 - ((U.loX + (lt : Int) * U.vxLo) / D - 1) + 1).toNat,
          ((U.hiY + (lt : Int) * U.vyHi) / D + 1 - ((U.loY + (lt : Int) * U.vyLo) / D - 1) + 1).toNat,
          ?_, hx1, by omega, hy1, by omega⟩
  change (if ((U.loX + (lt : Int) * U.vxLo) / D - 1 ≤ (U.hiX + (lt : Int) * U.vxHi) / D + 1 &&
      (U.loY + (lt : Int) * U.vyLo) / D - 1 ≤ (U.hiY + (lt : Int) * U.vyHi) / D + 1) then _ else none) = _
  simp only [hok,ite_true]; rfl

theorem windowAt_none_empty {TC : TimeCone} {t : Nat} (hnone : TC.windowAt t = none) (p : Point) :
    TC.containsAt t p = false := by
  apply Bool.eq_false_iff.mpr
  intro hc
  obtain ⟨_,_,_,_,hsome,_,_,_,_⟩ := windowAt_covers hc
  rw [hnone] at hsome; contradiction

end TimeCone

/-! ### Exact `array1D` Surgical Splitting Lemmas -/

theorem arrayConfig_zero (r : Rule) (step : Point) (phaseStep : Nat) (X : Config) :
    arrayConfig r 0 step phaseStep X = emptyConfig := by
  funext p; simp [arrayConfig,emptyConfig]

theorem arrayConfig_one (r : Rule) (step : Point) (phaseStep : Nat) (X : Config) :
    arrayConfig r 1 step phaseStep X = X := by
  funext p
  apply Bool.eq_iff_iff.mpr
  rw [arrayConfig_iff]
  constructor
  · rintro ⟨k,hk,hp⟩
    have : k = 0 := by omega
    subst this; simp [evolve,shift,sub] at hp; exact hp
  · intro hp
    exact ⟨0, Nat.zero_lt_one, by simp [evolve,shift,sub]; exact hp⟩

private theorem shift_shift_eq (d1 d2 : Point) (X : Config) :
    shift d1 (shift d2 X) = shift (d1.1 + d2.1, d1.2 + d2.2) X := by
  funext p
  simp only [shift]
  have : sub (sub p d1) d2 = sub p (d1.1 + d2.1, d1.2 + d2.2) := by
    apply Prod.ext <;> simp [sub] <;> omega
  rw [this]

theorem arrayConfig_split (r : Rule) (a b : Nat) (step : Point) (phaseStep : Nat) (X : Config) :
    arrayConfig r (a + b) step phaseStep X =
      merge (arrayConfig r a step phaseStep X)
        (arrayConfig r b step phaseStep
          (shift ((a : Int) * step.1, (a : Int) * step.2) (evolve r (a * phaseStep) X))) := by
  funext p
  apply Bool.eq_iff_iff.mpr
  rw [arrayConfig_iff,merge,Bool.or_eq_true,arrayConfig_iff,arrayConfig_iff]
  have hcopy (j : Nat) :
      evolve r (j * phaseStep)
        (shift ((j : Int) * step.1, (j : Int) * step.2)
          (shift ((a : Int) * step.1, (a : Int) * step.2) (evolve r (a * phaseStep) X))) =
      evolve r ((a + j) * phaseStep)
        (shift (((a + j : Nat) : Int) * step.1, ((a + j : Nat) : Int) * step.2) X) := by
    rw [shift_shift_eq,← evolve_shift,← evolve_add]
    have ht : a * phaseStep + j * phaseStep = (a + j) * phaseStep := by
      rw [Nat.add_mul]
    have hx : (j : Int) * step.1 + (a : Int) * step.1 = ((a + j : Nat) : Int) * step.1 := by
      rw [Int.natCast_add,Int.add_mul]; omega
    have hy : (j : Int) * step.2 + (a : Int) * step.2 = ((a + j : Nat) : Int) * step.2 := by
      rw [Int.natCast_add,Int.add_mul]; omega
    rw [ht,hx,hy]
  constructor
  · rintro ⟨k,hk,hp⟩
    by_cases hlt : k < a
    · exact Or.inl ⟨k,hlt,hp⟩
    · refine Or.inr ⟨k - a, by omega, ?_⟩
      rw [hcopy (k - a),show a + (k - a) = k by omega]
      exact hp
  · rintro (⟨k,hk,hp⟩ | ⟨j,hj,hp⟩)
    · exact ⟨k, by omega, hp⟩
    · rw [hcopy j] at hp
      exact ⟨a + j, by omega, hp⟩

/-- If `arrayAdmit` succeeds for length `n ≥ 2` and non-empty `B`, then the base
    velocity along `ax` is sharp (`vLo = vHi`) and `|stride| > minGap`. -/
theorem arrayAdmit_params {ax : ConeAxis} {n : Nat} {step : Point} {phaseStep : Nat}
    {B B' : ConeBox} (hn : 2 ≤ n) (hne : B.isEmpty = false)
    (hadm : ConeBox.arrayAdmit ax n step phaseStep B = some B') :
    B.vLoOf ax = B.vHiOf ax ∧
    ((0 < ConeBox.arrayStride ax step phaseStep B ∧
      (B.hiOf ax - B.loOf ax) + 2 * (B.denom : Int) * ax.l1 < ConeBox.arrayStride ax step phaseStep B) ∨
     (ConeBox.arrayStride ax step phaseStep B < 0 ∧
      (B.hiOf ax - B.loOf ax) + 2 * (B.denom : Int) * ax.l1 < -(ConeBox.arrayStride ax step phaseStep B))) := by
  unfold ConeBox.arrayAdmit at hadm
  have h0 : (n == 0 || B.isEmpty) = false := by
    simp [hne,beq_false_of_ne (by omega : n ≠ 0)]
  have h1 : (n == 1) = false := beq_false_of_ne (by omega : n ≠ 1)
  rw [h0,if_neg (by decide),h1,if_neg (by decide)] at hadm
  dsimp only at hadm
  split at hadm
  · rename_i hc
    simp only [Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,decide_eq_true_eq] at hc
    exact hc
  · contradiction

/-- Shifting and advancing `B` preserves `arrayAdmit` for any `m ≤ n`. -/
theorem arrayAdmit_shift_sub {ax : ConeAxis} {n m : Nat} {step : Point} {phaseStep : Nat}
    {B B' : ConeBox} (hm : m ≤ n) (d : Point) (dt : Nat)
    (hadm : ConeBox.arrayAdmit ax n step phaseStep B = some B') :
    (ConeBox.arrayAdmit ax m step phaseStep ((B.advance dt).translate d)).isSome = true := by
  by_cases hme : m = 0 ∨ B.isEmpty = true
  · rcases hme with rfl | hBe
    · unfold ConeBox.arrayAdmit; simp
    · unfold ConeBox.arrayAdmit ConeBox.translate ConeBox.advance
      simp [hBe,ConeBox.empty,ConeBox.mkOf]
  · have hmPos : 0 < m := by omega
    have hBne : B.isEmpty = false := by
      cases hb : B.isEmpty
      · rfl
      · exact False.elim (hme (Or.inr hb))
    by_cases hm1 : m = 1
    · subst hm1
      unfold ConeBox.arrayAdmit ConeBox.translate ConeBox.advance
      simp [hBne,ConeBox.isEmpty_mkOf]
    · have hn2 : 2 ≤ n := by omega
      have hpar := arrayAdmit_params hn2 hBne hadm
      let B2 := (B.advance dt).translate d
      have hB2ne : B2.isEmpty = false := by
        simp [B2,ConeBox.translate,ConeBox.advance,hBne,ConeBox.isEmpty_mkOf]
      have hB2d : B2.denom = B.denom := by
        simp [B2,ConeBox.translate,ConeBox.advance,hBne,ConeBox.isEmpty_mkOf,ConeBox.denom_mkOf]
      have hB2vL : B2.vLoOf ax = B.vLoOf ax := by
        simp [B2,ConeBox.translate,ConeBox.advance,hBne,ConeBox.isEmpty_mkOf,ConeBox.vLoOf_mkOf]
      have hB2vH : B2.vHiOf ax = B.vHiOf ax := by
        simp [B2,ConeBox.translate,ConeBox.advance,hBne,ConeBox.isEmpty_mkOf,ConeBox.vHiOf_mkOf]
      have hB2span : B2.hiOf ax - B2.loOf ax = B.hiOf ax - B.loOf ax := by
        simp only [B2,ConeBox.translate,ConeBox.advance,hBne,Bool.false_eq_true,ite_false,
          ConeBox.isEmpty_mkOf,ConeBox.denom_mkOf,ConeBox.loOf_mkOf,ConeBox.hiOf_mkOf,
          ConeBox.vLoOf_mkOf,ConeBox.vHiOf_mkOf,hpar.1]
        omega
      have hB2str : ConeBox.arrayStride ax step phaseStep B2 = ConeBox.arrayStride ax step phaseStep B := by
        unfold ConeBox.arrayStride; rw [hB2d,hB2vL]
      unfold ConeBox.arrayAdmit
      have hm0' : (m == 0 || B2.isEmpty) = false := by simp [hB2ne,beq_false_of_ne (by omega : m ≠ 0)]
      have hm1' : (m == 1) = false := beq_false_of_ne hm1
      rw [hm0',if_neg (by decide),hm1',if_neg (by decide)]
      dsimp only
      have hcond : ((B2.vLoOf ax == B2.vHiOf ax) &&
          ((decide (0 < ConeBox.arrayStride ax step phaseStep B2) &&
            decide ((B2.hiOf ax - B2.loOf ax) + 2 * (B2.denom : Int) * ax.l1 < ConeBox.arrayStride ax step phaseStep B2)) ||
           (decide (ConeBox.arrayStride ax step phaseStep B2 < 0) &&
            decide ((B2.hiOf ax - B2.loOf ax) + 2 * (B2.denom : Int) * ax.l1 < -(ConeBox.arrayStride ax step phaseStep B2))))) = true := by
        rw [hB2vL,hB2vH,hB2span,hB2d,hB2str]
        simp only [Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,decide_eq_true_eq]
        exact hpar
      rw [if_pos hcond]; rfl

end CVLab.PlanarCompose

