import CVLab.PlanarMemo

namespace CVLab.PlanarCompose

open CVLab PlanarSupport PlanarRaster PlanarIndex PlanarResidual PlanarSchedule

/-! ### Typed 2D Recursive Structural Expression Algebra & Causal Cone Admission

Realizes the compositional vision of `DESC.md` §§1.2–1.4 and the computational
expression extension on the full infinite 2D plane (`Life` and `HighLife`):

- `ConeAxis` / `ConeBox`: 4-axis octagonal linear velocity-cone interface
  `(x, y, x+y, x-y)` with rational denominator `denom ≥ 1` (combined via
  `Nat.lcm` so denominators remain small across deep trees/DAGs), closed under
  translation, $D_4$ dihedral symmetry (`ConeBox.transform`), time advance,
  union, and 1D/2D lattice repetition (`ConeBox.arrayAdmit`).
- `Reaction high`: first-class settled finite collision/methuselah primitive
  constructed directly from Round 5's `DynWorld.runMemoMask` settlement
  certificates (`Reaction.ofMemoSettled`), closed under $D_4$ symmetry
  (`Reaction.transform`), with exact post-settlement O(1) point query
  (`Reaction.query_exact`) and tight `ConeBox` bound (`Reaction.inCone`).
- `PlanarExpr high`: typed recursive 2D structural expressions supporting
  `empty`, `carrier`, `reaction`, `trans`, `sym`, `advance`, `par`,
  `array1D` (exponentially large phase-staggered 1D/2D lattices up to $10^{30}$
  elements in $O(1)$ nodes), and `cond (var : Nat)` (external Boolean input
  variables admitted universally across all $2^k$ environments).
- Exact algebraic rewrite calculus (`par` commutativity/associativity,
  `trans` addition, $D_4$ homomorphism, `advance` distribution across `trans`,
  `sym`, `cond`, admitted `par`, admitted `array1D`, and `carrier`), plus exact
  O(depth) point query via unique Euclidean index inversion
  (`PlanarExpr.query_exact`) and terminating finite-window decoding.
-/

/-! ### Four-axis octagonal separating geometry (`ConeAxis`) -/

inductive ConeAxis where
  | axX     -- (1, 0)
  | axY     -- (0, 1)
  | axDiagP -- (1, 1)
  | axDiagM -- (1, -1)
  deriving DecidableEq, Repr

namespace ConeAxis

def vec : ConeAxis → Point
  | .axX     => (1, 0)
  | .axY     => (0, 1)
  | .axDiagP => (1, 1)
  | .axDiagM => (1, -1)

def dot (ax : ConeAxis) (p : Point) : Int :=
  match ax with
  | .axX     => p.1
  | .axY     => p.2
  | .axDiagP => p.1 + p.2
  | .axDiagM => p.1 - p.2

def l1 : ConeAxis → Int
  | .axX     => 1
  | .axY     => 1
  | .axDiagP => 2
  | .axDiagM => 2

theorem dot_eq_vec (ax : ConeAxis) (p : Point) :
    ax.dot p = ax.vec.1 * p.1 + ax.vec.2 * p.2 := by
  cases ax <;> simp [dot,vec] <;> omega

theorem dot_add (ax : ConeAxis) (p q : Point) :
    ax.dot (add p q) = ax.dot p + ax.dot q := by
  cases ax <;> simp [dot,add] <;> omega

theorem dot_sub (ax : ConeAxis) (p q : Point) :
    ax.dot (sub p q) = ax.dot p - ax.dot q := by
  cases ax <;> simp [dot,sub] <;> omega

theorem dot_scale (ax : ConeAxis) (k : Int) (p : Point) :
    ax.dot (k * p.1, k * p.2) = k * ax.dot p := by
  cases ax <;> simp [dot,Int.mul_add,Int.mul_sub]

theorem dot_apart (ax : ConeAxis) (p q : Point)
    (wide : 2 * ax.l1 < ax.dot q - ax.dot p) :
    ¬ within 2 p q := by
  cases ax <;> simp [dot,l1,within] at wide ⊢ <;> omega

/-- Pull back a `ConeAxis` across a $D_4$ `Frame`: returns `(negated, ax')` such
    that `ax.dot p = (if negated then -1 else 1) * ax'.dot (f.read p)`. -/
def pullback (f : Frame) (ax : ConeAxis) : Bool × ConeAxis :=
  let v := ax.vec
  let r := f.read v
  if r == (1, 0) then (false, .axX)
  else if r == (-1, 0) then (true, .axX)
  else if r == (0, 1) then (false, .axY)
  else if r == (0, -1) then (true, .axY)
  else if r == (1, 1) then (false, .axDiagP)
  else if r == (-1, -1) then (true, .axDiagP)
  else if r == (1, -1) then (false, .axDiagM)
  else (true, .axDiagM)

theorem pullback_dot (f : Frame) (ax : ConeAxis) (p : Point) :
    ax.dot p = (if (ax.pullback f).1 then -(ax.pullback f).2.dot (f.read p)
                else (ax.pullback f).2.dot (f.read p)) := by
  rcases f with ⟨s,a,b⟩
  rcases p with ⟨x,y⟩
  cases s <;> cases a <;> cases b <;> cases ax <;>
    simp [pullback,vec,dot,Frame.read] <;> omega

theorem dirBudget_le_t (ax : ConeAxis) (t : Nat) :
    dirBudget ax.vec.1 ax.vec.2 t ≤ (t : Int) := by
  cases ax
  · change ((t / 2 : Nat) : Int) * two (dirP 1 0) (dirQ 1 0) + ((t % 2 : Nat) : Int) * one (dirP 1 0) (dirQ 1 0) ≤ (t : Int)
    rw [show two (dirP 1 0) (dirQ 1 0) = 2 by decide, show one (dirP 1 0) (dirQ 1 0) = 1 by decide]
    omega
  · change ((t / 2 : Nat) : Int) * two (dirP 0 1) (dirQ 0 1) + ((t % 2 : Nat) : Int) * one (dirP 0 1) (dirQ 0 1) ≤ (t : Int)
    rw [show two (dirP 0 1) (dirQ 0 1) = 2 by decide, show one (dirP 0 1) (dirQ 0 1) = 1 by decide]
    omega
  · change ((t / 2 : Nat) : Int) * two (dirP 1 1) (dirQ 1 1) + ((t % 2 : Nat) : Int) * one (dirP 1 1) (dirQ 1 1) ≤ (t : Int)
    rw [show two (dirP 1 1) (dirQ 1 1) = 1 by decide, show one (dirP 1 1) (dirQ 1 1) = 1 by decide]
    omega
  · change ((t / 2 : Nat) : Int) * two (dirP 1 (-1)) (dirQ 1 (-1)) + ((t % 2 : Nat) : Int) * one (dirP 1 (-1)) (dirQ 1 (-1)) ≤ (t : Int)
    rw [show two (dirP 1 (-1)) (dirQ 1 (-1)) = 1 by decide, show one (dirP 1 (-1)) (dirQ 1 (-1)) = 1 by decide]
    omega

end ConeAxis

/-! ### Four-axis linear velocity-cone interface (`ConeBox`) -/

/-- Octagonal linear velocity-cone envelope over all time `t ∈ ℕ`.
    When `isEmpty = false`, for every `t : Nat`, every live cell `p` of
    `evolve r t X`, and every `ax : ConeAxis`:
      `loOf ax + t * vLoOf ax ≤ denom * ax.dot p ≤ hiOf ax + t * vHiOf ax`. -/
structure ConeBox where
  denom : Nat
  pos : 0 < denom
  loX : Int
  hiX : Int
  vxLo : Int
  vxHi : Int
  loY : Int
  hiY : Int
  vyLo : Int
  vyHi : Int
  loP : Int
  hiP : Int
  vpLo : Int
  vpHi : Int
  loM : Int
  hiM : Int
  vmLo : Int
  vmHi : Int
  isEmpty : Bool := false
  deriving Repr

namespace ConeBox

def loOf (B : ConeBox) : ConeAxis → Int
  | .axX => B.loX | .axY => B.loY | .axDiagP => B.loP | .axDiagM => B.loM

def hiOf (B : ConeBox) : ConeAxis → Int
  | .axX => B.hiX | .axY => B.hiY | .axDiagP => B.hiP | .axDiagM => B.hiM

def vLoOf (B : ConeBox) : ConeAxis → Int
  | .axX => B.vxLo | .axY => B.vyLo | .axDiagP => B.vpLo | .axDiagM => B.vmLo

def vHiOf (B : ConeBox) : ConeAxis → Int
  | .axX => B.vxHi | .axY => B.vyHi | .axDiagP => B.vpHi | .axDiagM => B.vmHi

def mkOf (denom : Nat) (pos : 0 < denom)
    (lo hi vLo vHi : ConeAxis → Int) (isEmpty : Bool := false) : ConeBox where
  denom := denom
  pos := pos
  loX := lo .axX; hiX := hi .axX; vxLo := vLo .axX; vxHi := vHi .axX
  loY := lo .axY; hiY := hi .axY; vyLo := vLo .axY; vyHi := vHi .axY
  loP := lo .axDiagP; hiP := hi .axDiagP; vpLo := vLo .axDiagP; vpHi := vHi .axDiagP
  loM := lo .axDiagM; hiM := hi .axDiagM; vmLo := vLo .axDiagM; vmHi := vHi .axDiagM
  isEmpty := isEmpty

theorem isEmpty_mkOf (d : Nat) (pos : 0 < d) (lo hi vLo vHi : ConeAxis → Int) (e : Bool) :
    (mkOf d pos lo hi vLo vHi e).isEmpty = e := rfl

theorem denom_mkOf (d : Nat) (pos : 0 < d) (lo hi vLo vHi : ConeAxis → Int) (e : Bool) :
    (mkOf d pos lo hi vLo vHi e).denom = d := rfl

theorem loOf_mkOf (d : Nat) (pos : 0 < d) (lo hi vLo vHi : ConeAxis → Int) (e : Bool) (ax : ConeAxis) :
    (mkOf d pos lo hi vLo vHi e).loOf ax = lo ax := by cases ax <;> rfl

theorem hiOf_mkOf (d : Nat) (pos : 0 < d) (lo hi vLo vHi : ConeAxis → Int) (e : Bool) (ax : ConeAxis) :
    (mkOf d pos lo hi vLo vHi e).hiOf ax = hi ax := by cases ax <;> rfl

theorem vLoOf_mkOf (d : Nat) (pos : 0 < d) (lo hi vLo vHi : ConeAxis → Int) (e : Bool) (ax : ConeAxis) :
    (mkOf d pos lo hi vLo vHi e).vLoOf ax = vLo ax := by cases ax <;> rfl

theorem vHiOf_mkOf (d : Nat) (pos : 0 < d) (lo hi vLo vHi : ConeAxis → Int) (e : Bool) (ax : ConeAxis) :
    (mkOf d pos lo hi vLo vHi e).vHiOf ax = vHi ax := by cases ax <;> rfl

/-- Semantic invariant: `X` stays inside `B` for all time `t ∈ ℕ`. -/
def InCone (r : Rule) (B : ConeBox) (X : Config) : Prop :=
  if B.isEmpty then X = emptyConfig
  else ∀ (t : Nat) (p : Point), evolve r t X p = true →
    ∀ ax : ConeAxis,
      B.loOf ax + (t : Int) * B.vLoOf ax ≤ (B.denom : Int) * ax.dot p ∧
      (B.denom : Int) * ax.dot p ≤ B.hiOf ax + (t : Int) * B.vHiOf ax

def empty : ConeBox :=
  mkOf 1 Nat.zero_lt_one (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) true

theorem inCone_empty (r : Rule) : InCone r empty emptyConfig := by
  simp [InCone,empty,mkOf]

theorem inCone_emptyConfig {r : Rule} (q : r false 0 = false) (B : ConeBox) :
    InCone r B emptyConfig := by
  unfold InCone
  by_cases hempty : B.isEmpty = true
  · rw [if_pos hempty]
  · rw [if_neg hempty]
    intro t p hp
    rw [steady r emptyConfig (step_empty r q) t] at hp
    simp [emptyConfig] at hp

/-- O(1) point containment check against `B` at tick `t` (early-reject filter). -/
def containsAt (B : ConeBox) (t : Nat) (p : Point) : Bool :=
  if B.isEmpty then false
  else
    let D : Int := (B.denom : Int)
    let ti : Int := (t : Int)
    let check (ax : ConeAxis) : Bool :=
      let v := D * ax.dot p
      decide (B.loOf ax + ti * B.vLoOf ax ≤ v) && decide (v ≤ B.hiOf ax + ti * B.vHiOf ax)
    check .axX && check .axY && check .axDiagP && check .axDiagM

theorem containsAt_false_not_live {r : Rule} (q : r false 0 = false)
    {B : ConeBox} {X : Config} (hB : InCone r B X) (t : Nat) (p : Point)
    (hfalse : B.containsAt t p = false) : evolve r t X p = false := by
  apply Bool.eq_false_iff.mpr
  intro hlive
  unfold InCone at hB
  unfold containsAt at hfalse
  by_cases hempty : B.isEmpty = true
  · rw [if_pos hempty] at hB
    rw [hB,steady r emptyConfig (step_empty r q) t] at hlive
    simp [emptyConfig] at hlive
  · rw [if_neg hempty] at hB hfalse
    have hx := hB t p hlive .axX
    have hy := hB t p hlive .axY
    have hp := hB t p hlive .axDiagP
    have hm := hB t p hlive .axDiagM
    simp only [Bool.and_eq_false_iff,decide_eq_false_iff_not] at hfalse
    omega

/-- Translate a `ConeBox` by spatial offset `d : Point`. -/
def translate (d : Point) (B : ConeBox) : ConeBox :=
  if B.isEmpty then empty
  else
    mkOf B.denom B.pos
      (fun ax => B.loOf ax + (B.denom : Int) * ax.dot d)
      (fun ax => B.hiOf ax + (B.denom : Int) * ax.dot d)
      B.vLoOf B.vHiOf false

theorem inCone_translate {r : Rule} {B : ConeBox} {X : Config} (d : Point)
    (hB : InCone r B X) : InCone r (B.translate d) (shift d X) := by
  unfold InCone at hB ⊢
  unfold translate
  by_cases hempty : B.isEmpty = true
  · rw [if_pos hempty] at hB ⊢
    simp only [empty,mkOf,ite_true]
    rw [hB]; funext p; simp [shift,emptyConfig]
  · rw [if_neg hempty] at hB ⊢
    simp only [isEmpty_mkOf,ite_false,denom_mkOf]
    intro t p hp ax
    rw [evolve_shift,shift] at hp
    have hb := hB t (sub p d) hp ax
    rw [ConeAxis.dot_sub,Int.mul_sub] at hb
    rw [loOf_mkOf,hiOf_mkOf,vLoOf_mkOf,vHiOf_mkOf]
    omega

/-- Exact $D_4$ dihedral transformation of a `ConeBox` (zero precision loss). -/
def transform (f : Frame) (B : ConeBox) : ConeBox :=
  if B.isEmpty then empty
  else
    mkOf B.denom B.pos
      (fun ax => let (neg, ax') := ax.pullback f; if neg then -B.hiOf ax' else B.loOf ax')
      (fun ax => let (neg, ax') := ax.pullback f; if neg then -B.loOf ax' else B.hiOf ax')
      (fun ax => let (neg, ax') := ax.pullback f; if neg then -B.vHiOf ax' else B.vLoOf ax')
      (fun ax => let (neg, ax') := ax.pullback f; if neg then -B.vLoOf ax' else B.vHiOf ax')
      false

theorem inCone_transform {r : Rule} {B : ConeBox} {X : Config} (f : Frame)
    (hB : InCone r B X) : InCone r (B.transform f) (X ∘ f.read) := by
  unfold InCone at hB ⊢
  unfold transform
  by_cases hempty : B.isEmpty = true
  · rw [if_pos hempty] at hB ⊢
    simp only [empty,isEmpty_mkOf,ite_true]
    rw [hB]; funext p; simp [emptyConfig]
  · rw [if_neg hempty] at hB ⊢
    simp only [isEmpty_mkOf,ite_false,denom_mkOf]
    intro t p hp ax
    rw [evolve_reindex r f.read (frameRead_add f) (frameRead_moore f)] at hp
    have hpb := ConeAxis.pullback_dot f ax p
    have hb := hB t (f.read p) hp (ax.pullback f).2
    rw [loOf_mkOf,hiOf_mkOf,vLoOf_mkOf,vHiOf_mkOf]
    cases hneg : (ax.pullback f).1
    · simp only [hneg,Bool.false_eq_true,ite_false] at hpb ⊢
      rw [hpb]; exact hb
    · simp only [hneg,ite_true] at hpb ⊢
      rw [hpb,Int.mul_neg,Int.mul_neg,Int.mul_neg]
      omega

/-- Exact time advance of a `ConeBox` by arbitrary `dt : Nat`. -/
def advance (dt : Nat) (B : ConeBox) : ConeBox :=
  if B.isEmpty then empty
  else
    mkOf B.denom B.pos
      (fun ax => B.loOf ax + (dt : Int) * B.vLoOf ax)
      (fun ax => B.hiOf ax + (dt : Int) * B.vHiOf ax)
      B.vLoOf B.vHiOf false

theorem inCone_advance {r : Rule} (q : r false 0 = false) {B : ConeBox} {X : Config} (dt : Nat)
    (hB : InCone r B X) : InCone r (B.advance dt) (evolve r dt X) := by
  unfold InCone at hB ⊢
  unfold advance
  by_cases hempty : B.isEmpty = true
  · rw [if_pos hempty] at hB ⊢
    simp only [empty,isEmpty_mkOf,ite_true]
    rw [hB,steady r emptyConfig (step_empty r q) dt]
  · rw [if_neg hempty] at hB ⊢
    simp only [isEmpty_mkOf,ite_false,denom_mkOf]
    intro t p hp ax
    rw [← evolve_add] at hp
    have hb := hB (dt + t) p hp ax
    rw [loOf_mkOf,hiOf_mkOf,vLoOf_mkOf,vHiOf_mkOf]
    rw [Int.natCast_add,Int.add_mul,Int.add_mul] at hb
    omega

/-- LCM-scaled union of two `ConeBox`es (preserves tiny denominators across deep DAGs). -/
def union (A B : ConeBox) : ConeBox :=
  if A.isEmpty then B
  else if B.isEmpty then A
  else
    let D := Nat.lcm A.denom B.denom
    have hD : 0 < D := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.ne_of_gt A.pos) (Nat.ne_of_gt B.pos))
    let sA : Int := ((D / A.denom : Nat) : Int)
    let sB : Int := ((D / B.denom : Nat) : Int)
    mkOf D hD
      (fun ax => min (sA * A.loOf ax) (sB * B.loOf ax))
      (fun ax => max (sA * A.hiOf ax) (sB * B.hiOf ax))
      (fun ax => min (sA * A.vLoOf ax) (sB * B.vLoOf ax))
      (fun ax => max (sA * A.vHiOf ax) (sB * B.vHiOf ax))
      false

private theorem inCone_scale {r : Rule} {B : ConeBox} {X : Config} {D : Nat}
    (hdvd : B.denom ∣ D) (hB : InCone r B X) (hne : B.isEmpty = false)
    (t : Nat) (p : Point) (hp : evolve r t X p = true) (ax : ConeAxis) :
    let s : Int := ((D / B.denom : Nat) : Int)
    s * B.loOf ax + (t : Int) * (s * B.vLoOf ax) ≤ (D : Int) * ax.dot p ∧
    (D : Int) * ax.dot p ≤ s * B.hiOf ax + (t : Int) * (s * B.vHiOf ax) := by
  unfold InCone at hB
  simp only [hne,Bool.false_eq_true,ite_false] at hB
  have hb := hB t p hp ax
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

theorem inCone_union_left {r : Rule} (q : r false 0 = false) {A B : ConeBox} {X : Config}
    (hA : InCone r A X) : InCone r (A.union B) X := by
  unfold union
  by_cases hAe : A.isEmpty = true
  · rw [if_pos hAe]
    unfold InCone at hA
    rw [if_pos hAe] at hA
    rw [hA]
    exact inCone_emptyConfig q B
  · rw [if_neg hAe]
    by_cases hBe : B.isEmpty = true
    · rw [if_pos hBe]; exact hA
    · rw [if_neg hBe]
      unfold InCone
      simp only [isEmpty_mkOf,ite_false,denom_mkOf]
      intro t p hp ax
      have hsc := inCone_scale (Nat.dvd_lcm_left A.denom B.denom) hA
        (Bool.eq_false_iff.mpr hAe) t p hp ax
      dsimp only at hsc
      rw [loOf_mkOf,hiOf_mkOf,vLoOf_mkOf,vHiOf_mkOf]
      have ht0 : (0 : Int) ≤ (t : Int) := Int.ofNat_nonneg t
      have hminV : (t : Int) * min (((Nat.lcm A.denom B.denom / A.denom : Nat) : Int) * A.vLoOf ax)
          (((Nat.lcm A.denom B.denom / B.denom : Nat) : Int) * B.vLoOf ax) ≤
          (t : Int) * (((Nat.lcm A.denom B.denom / A.denom : Nat) : Int) * A.vLoOf ax) :=
        Int.mul_le_mul_of_nonneg_left (by omega) ht0
      have hmaxV : (t : Int) * (((Nat.lcm A.denom B.denom / A.denom : Nat) : Int) * A.vHiOf ax) ≤
          (t : Int) * max (((Nat.lcm A.denom B.denom / A.denom : Nat) : Int) * A.vHiOf ax)
          (((Nat.lcm A.denom B.denom / B.denom : Nat) : Int) * B.vHiOf ax) :=
        Int.mul_le_mul_of_nonneg_left (by omega) ht0
      omega

theorem inCone_union_right {r : Rule} (q : r false 0 = false) {A B : ConeBox} {X : Config}
    (hB : InCone r B X) : InCone r (A.union B) X := by
  unfold union
  by_cases hAe : A.isEmpty = true
  · rw [if_pos hAe]; exact hB
  · rw [if_neg hAe]
    by_cases hBe : B.isEmpty = true
    · rw [if_pos hBe]
      unfold InCone at hB
      rw [if_pos hBe] at hB
      rw [hB]
      exact inCone_emptyConfig q A
    · rw [if_neg hBe]
      unfold InCone
      simp only [isEmpty_mkOf,ite_false,denom_mkOf]
      intro t p hp ax
      have hsc := inCone_scale (Nat.dvd_lcm_right A.denom B.denom) hB
        (Bool.eq_false_iff.mpr hBe) t p hp ax
      dsimp only at hsc
      rw [loOf_mkOf,hiOf_mkOf,vLoOf_mkOf,vHiOf_mkOf]
      have ht0 : (0 : Int) ≤ (t : Int) := Int.ofNat_nonneg t
      have hminV : (t : Int) * min (((Nat.lcm A.denom B.denom / A.denom : Nat) : Int) * A.vLoOf ax)
          (((Nat.lcm A.denom B.denom / B.denom : Nat) : Int) * B.vLoOf ax) ≤
          (t : Int) * (((Nat.lcm A.denom B.denom / B.denom : Nat) : Int) * B.vLoOf ax) :=
        Int.mul_le_mul_of_nonneg_left (by omega) ht0
      have hmaxV : (t : Int) * (((Nat.lcm A.denom B.denom / B.denom : Nat) : Int) * B.vHiOf ax) ≤
          (t : Int) * max (((Nat.lcm A.denom B.denom / A.denom : Nat) : Int) * A.vHiOf ax)
          (((Nat.lcm A.denom B.denom / B.denom : Nat) : Int) * B.vHiOf ax) :=
        Int.mul_le_mul_of_nonneg_left (by omega) ht0
      omega

/-- Check whether `A` stays strictly below `B` by `> 2 * ax.l1` along `ax` for all `t ∈ ℕ`. -/
def belowForeverAlong (ax : ConeAxis) (A B : ConeBox) : Bool :=
  let Da : Int := (A.denom : Int)
  let Db : Int := (B.denom : Int)
  let L : Int := Da * Db
  decide (Db * A.hiOf ax + 2 * L * ax.l1 < Da * B.loOf ax) &&
  decide (Db * A.vHiOf ax ≤ Da * B.vLoOf ax)

/-- O(1) causal admission check: certifies `A` and `B` remain strictly `Apart` for all `t ∈ ℕ`. -/
def disjointForever (A B : ConeBox) : Bool :=
  if A.isEmpty || B.isEmpty then true
  else
    belowForeverAlong .axX A B || belowForeverAlong .axX B A ||
    belowForeverAlong .axY A B || belowForeverAlong .axY B A ||
    belowForeverAlong .axDiagP A B || belowForeverAlong .axDiagP B A ||
    belowForeverAlong .axDiagM A B || belowForeverAlong .axDiagM B A

private theorem belowForeverAlong_apart {r : Rule} {A B : ConeBox} {X Y : Config}
    (ax : ConeAxis) (hAe : A.isEmpty = false) (hBe : B.isEmpty = false)
    (hA : InCone r A X) (hB : InCone r B Y) (hok : belowForeverAlong ax A B = true) (t : Nat) :
    Apart (evolve r t X) (evolve r t Y) := by
  unfold belowForeverAlong at hok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hok
  obtain ⟨hgap,hvel⟩ := hok
  unfold InCone at hA hB
  simp only [hAe,hBe,Bool.false_eq_true,ite_false] at hA hB
  intro p q hp hq near
  have ha := (hA t p hp ax).2
  have hb := (hB t q hq ax).1
  have hDa0 : (0 : Int) < (A.denom : Int) := by have := A.pos; omega
  have hDb0 : (0 : Int) < (B.denom : Int) := by have := B.pos; omega
  have hL0 : (0 : Int) < (A.denom : Int) * (B.denom : Int) := Int.mul_pos hDa0 hDb0
  have ha' := Int.mul_le_mul_of_nonneg_left ha (by omega : (0 : Int) ≤ (B.denom : Int))
  have hb' := Int.mul_le_mul_of_nonneg_left hb (by omega : (0 : Int) ≤ (A.denom : Int))
  rw [Int.mul_add] at ha' hb'
  have ht0 : (0 : Int) ≤ (t : Int) := Int.ofNat_nonneg t
  have htv := Int.mul_le_mul_of_nonneg_left hvel ht0
  have e1 : (B.denom : Int) * ((A.denom : Int) * ax.dot p) = ((A.denom : Int) * (B.denom : Int)) * ax.dot p := by
    rw [← Int.mul_assoc,Int.mul_comm (B.denom : Int) (A.denom : Int)]
  have e2 : (A.denom : Int) * ((B.denom : Int) * ax.dot q) = ((A.denom : Int) * (B.denom : Int)) * ax.dot q := by
    rw [← Int.mul_assoc]
  have e3 : (B.denom : Int) * ((t : Int) * A.vHiOf ax) = (t : Int) * ((B.denom : Int) * A.vHiOf ax) := by
    rw [← Int.mul_assoc,Int.mul_comm (B.denom : Int) (t : Int),Int.mul_assoc]
  have e4 : (A.denom : Int) * ((t : Int) * B.vLoOf ax) = (t : Int) * ((A.denom : Int) * B.vLoOf ax) := by
    rw [← Int.mul_assoc,Int.mul_comm (A.denom : Int) (t : Int),Int.mul_assoc]
  rw [e1,e3] at ha'
  rw [e2,e4] at hb'
  have hwideL : ((A.denom : Int) * (B.denom : Int)) * (2 * ax.l1) <
      ((A.denom : Int) * (B.denom : Int)) * (ax.dot q - ax.dot p) := by
    rw [Int.mul_sub]
    have eL : ((A.denom : Int) * (B.denom : Int)) * (2 * ax.l1) =
        2 * ((A.denom : Int) * (B.denom : Int)) * ax.l1 := by
      rw [← Int.mul_assoc,Int.mul_comm ((A.denom : Int) * (B.denom : Int)) 2]
    rw [eL]
    omega
  have hwide : 2 * ax.l1 < ax.dot q - ax.dot p := by
    by_cases hlt : 2 * ax.l1 < ax.dot q - ax.dot p
    · exact hlt
    · have hle : ax.dot q - ax.dot p ≤ 2 * ax.l1 := by omega
      have hmul := Int.mul_le_mul_of_nonneg_left hle (by omega : (0 : Int) ≤ (A.denom : Int) * (B.denom : Int))
      omega
  exact ConeAxis.dot_apart ax p q hwide near

private theorem apart_symm {X Y : Config} (h : Apart X Y) : Apart Y X := by
  intro p q hp hq near
  exact h q p hq hp (by omega)

theorem disjointForever_sound {r : Rule} (q : r false 0 = false)
    {A B : ConeBox} {X Y : Config}
    (hA : InCone r A X) (hB : InCone r B Y) (hok : disjointForever A B = true) :
    (∀ t : Nat, Apart (evolve r t X) (evolve r t Y)) ∧
    (∀ t : Nat, evolve r t (merge X Y) = merge (evolve r t X) (evolve r t Y)) ∧
    InCone r (A.union B) (merge X Y) := by
  have hapart : ∀ t : Nat, Apart (evolve r t X) (evolve r t Y) := by
    intro t
    unfold disjointForever at hok
    by_cases hAe : A.isEmpty = true
    · unfold InCone at hA; rw [if_pos hAe] at hA
      rw [hA,steady r emptyConfig (step_empty r q) t]
      intro p _ hp; simp [emptyConfig] at hp
    · by_cases hBe : B.isEmpty = true
      · unfold InCone at hB; rw [if_pos hBe] at hB
        rw [hB,steady r emptyConfig (step_empty r q) t]
        intro _ p _ hp; simp [emptyConfig] at hp
      · have hAf : A.isEmpty = false := Bool.eq_false_iff.mpr hAe
        have hBf : B.isEmpty = false := Bool.eq_false_iff.mpr hBe
        simp only [hAf,hBf,Bool.or_self,Bool.false_eq_true,ite_false,Bool.or_eq_true] at hok
        rcases hok with ((((((h | h) | h) | h) | h) | h) | h) | h
        · exact belowForeverAlong_apart .axX hAf hBf hA hB h t
        · exact apart_symm (belowForeverAlong_apart .axX hBf hAf hB hA h t)
        · exact belowForeverAlong_apart .axY hAf hBf hA hB h t
        · exact apart_symm (belowForeverAlong_apart .axY hBf hAf hB hA h t)
        · exact belowForeverAlong_apart .axDiagP hAf hBf hA hB h t
        · exact apart_symm (belowForeverAlong_apart .axDiagP hBf hAf hB hA h t)
        · exact belowForeverAlong_apart .axDiagM hAf hBf hA hB h t
        · exact apart_symm (belowForeverAlong_apart .axDiagM hBf hAf hB hA h t)
  have hev : ∀ t : Nat, evolve r t (merge X Y) = merge (evolve r t X) (evolve r t Y) :=
    fun t => merge_evolve r q X Y t (fun s _ => hapart s)
  have hU : InCone r (A.union B) (merge X Y) := by
    have hUL := inCone_union_left q (B := B) hA
    have hUR := inCone_union_right q (A := A) hB
    unfold InCone at hUL hUR ⊢
    by_cases hUe : (A.union B).isEmpty = true
    · rw [if_pos hUe] at hUL hUR ⊢
      rw [hUL,hUR]; funext p; simp [merge,emptyConfig]
    · rw [if_neg hUe] at hUL hUR ⊢
      intro t p hp ax
      rw [hev t,merge,Bool.or_eq_true] at hp
      rcases hp with h1 | h2
      · exact hUL t p h1 ax
      · exact hUR t p h2 ax
  exact ⟨hapart,hev,hU⟩

/-! ### Exponential 1D lattice admission (`arrayAdmit`) and exact Euclidean index inversion -/

/-- Effective scaled stride along `ax` between consecutive copies `k` and `k + 1`
    in `array1D ax n step phaseStep`. -/
def arrayStride (ax : ConeAxis) (step : Point) (phaseStep : Nat) (B : ConeBox) : Int :=
  (B.denom : Int) * ax.dot step + (phaseStep : Int) * B.vLoOf ax

/-- Causal admission check for an `n`-element phase-staggered 1D lattice along `ax`.
    Certifies all `n` copies remain pairwise `Apart` forever in O(1) arithmetic
    (independent of `n`, supporting `n = 10^15` and nested `10^30` 2D lattices). -/
def arrayAdmit (ax : ConeAxis) (n : Nat) (step : Point) (phaseStep : Nat) (B : ConeBox) :
    Option ConeBox :=
  if n == 0 || B.isEmpty then some empty
  else if n == 1 then some B
  else
    let vwLo := B.vLoOf ax
    let vwHi := B.vHiOf ax
    let stride := arrayStride ax step phaseStep B
    let minGap := (B.hiOf ax - B.loOf ax) + 2 * (B.denom : Int) * ax.l1
    if (vwLo == vwHi) &&
        ((decide (0 < stride) && decide (minGap < stride)) ||
         (decide (stride < 0) && decide (minGap < -stride))) then
      let kMax : Int := ((n - 1 : Nat) : Int)
      some (mkOf B.denom B.pos
        (fun ax' =>
          let d := (B.denom : Int) * ax'.dot step + (phaseStep : Int) * B.vLoOf ax'
          B.loOf ax' + min 0 (kMax * d))
        (fun ax' =>
          let d := (B.denom : Int) * ax'.dot step + (phaseStep : Int) * B.vHiOf ax'
          B.hiOf ax' + max 0 (kMax * d))
        B.vLoOf B.vHiOf false)
    else
      none

/-- Semantics of an `n`-element phase-staggered 1D lattice of `X`. -/
def arrayConfig (r : Rule) (n : Nat) (step : Point) (phaseStep : Nat) (X : Config) : Config :=
  fun p => (List.range n).any fun k =>
    evolve r (k * phaseStep) (shift ((k : Int) * step.1, (k : Int) * step.2) X) p

theorem arrayConfig_iff (r : Rule) (n : Nat) (step : Point) (phaseStep : Nat) (X : Config) (p : Point) :
    arrayConfig r n step phaseStep X p = true ↔
      ∃ k < n, evolve r (k * phaseStep) (shift ((k : Int) * step.1, (k : Int) * step.2) X) p = true := by
  simp only [arrayConfig,List.any_eq_true,List.mem_range]

private theorem arrayConfig_succ (r : Rule) (n : Nat) (step : Point) (phaseStep : Nat) (X : Config) :
    arrayConfig r (n + 1) step phaseStep X =
      merge (arrayConfig r n step phaseStep X)
        (evolve r (n * phaseStep) (shift ((n : Int) * step.1, (n : Int) * step.2) X)) := by
  funext p
  apply Bool.eq_iff_iff.mpr
  simp only [merge,Bool.or_eq_true,arrayConfig_iff]
  constructor
  · rintro ⟨k,hk,hp⟩
    by_cases hlt : k < n
    · exact Or.inl ⟨k,hlt,hp⟩
    · have heq : k = n := by omega
      subst heq; exact Or.inr hp
  · rintro (⟨k,hk,hp⟩ | hp)
    · exact ⟨k,by omega,hp⟩
    · exact ⟨n,Nat.lt_succ_self n,hp⟩

private theorem arrayCopy_bound {r : Rule} {B : ConeBox} {X : Config}
    (hB : InCone r B X) (hne : B.isEmpty = false)
    (step : Point) (phaseStep k t : Nat) (p : Point)
    (hp : evolve r t (evolve r (k * phaseStep) (shift ((k : Int) * step.1, (k : Int) * step.2) X)) p = true)
    (ax : ConeAxis) :
    B.loOf ax + (k : Int) * ((B.denom : Int) * ax.dot step + (phaseStep : Int) * B.vLoOf ax) +
      (t : Int) * B.vLoOf ax ≤ (B.denom : Int) * ax.dot p ∧
    (B.denom : Int) * ax.dot p ≤
      B.hiOf ax + (k : Int) * ((B.denom : Int) * ax.dot step + (phaseStep : Int) * B.vHiOf ax) +
      (t : Int) * B.vHiOf ax := by
  unfold InCone at hB
  simp only [hne,Bool.false_eq_true,ite_false] at hB
  rw [← evolve_add,evolve_shift,shift] at hp
  have hb := hB (k * phaseStep + t) (sub p ((k : Int) * step.1, (k : Int) * step.2)) hp ax
  rw [ConeAxis.dot_sub,ConeAxis.dot_scale,Int.mul_sub,Int.natCast_add,Int.natCast_mul,
      Int.add_mul,Int.add_mul] at hb
  have e1 : (B.denom : Int) * ((k : Int) * ax.dot step) = (k : Int) * ((B.denom : Int) * ax.dot step) := by
    rw [← Int.mul_assoc,Int.mul_comm (B.denom : Int) (k : Int),Int.mul_assoc]
  have e2 : (k : Int) * (phaseStep : Int) * B.vLoOf ax = (k : Int) * ((phaseStep : Int) * B.vLoOf ax) :=
    Int.mul_assoc _ _ _
  have e3 : (k : Int) * (phaseStep : Int) * B.vHiOf ax = (k : Int) * ((phaseStep : Int) * B.vHiOf ax) :=
    Int.mul_assoc _ _ _
  rw [Int.mul_add,Int.mul_add]
  rw [e1,e2,e3] at hb
  omega

theorem arrayAdmit_sound {r : Rule} (q : r false 0 = false)
    (ax : ConeAxis) (n : Nat) (step : Point) (phaseStep : Nat)
    {B B' : ConeBox} {X : Config}
    (hB : InCone r B X) (hadmit : arrayAdmit ax n step phaseStep B = some B') :
    (∀ t : Nat,
      evolve r t (arrayConfig r n step phaseStep X) =
        arrayConfig r n step phaseStep (evolve r t X)) ∧
    InCone r B' (arrayConfig r n step phaseStep X) := by
  unfold arrayAdmit at hadmit
  by_cases h0 : (n == 0 || B.isEmpty) = true
  · rw [if_pos h0] at hadmit
    injection hadmit with hEq; subst hEq
    have hXempty : arrayConfig r n step phaseStep X = emptyConfig := by
      simp only [Bool.or_eq_true,beq_iff_eq] at h0
      rcases h0 with rfl | hBe
      · funext p; simp [arrayConfig,emptyConfig]
      · unfold InCone at hB; rw [if_pos hBe] at hB
        funext p
        apply Bool.eq_false_iff.mpr
        intro htrue
        rw [arrayConfig_iff] at htrue
        rcases htrue with ⟨k,_,hp⟩
        rw [hB,evolve_shift,steady r emptyConfig (step_empty r q)] at hp
        simp [shift,emptyConfig] at hp
    refine ⟨fun t => ?_,by rw [hXempty]; exact inCone_empty r⟩
    rw [hXempty,steady r emptyConfig (step_empty r q) t]
    simp only [Bool.or_eq_true,beq_iff_eq] at h0
    rcases h0 with rfl | hBe
    · funext p; simp [arrayConfig,emptyConfig]
    · unfold InCone at hB; rw [if_pos hBe] at hB
      funext p
      symm
      apply Bool.eq_false_iff.mpr
      intro htrue
      rw [arrayConfig_iff] at htrue
      rcases htrue with ⟨k,_,hp⟩
      rw [hB,steady r emptyConfig (step_empty r q),evolve_shift,steady r emptyConfig (step_empty r q)] at hp
      simp [shift,emptyConfig] at hp
  · rw [if_neg h0] at hadmit
    have hne : B.isEmpty = false := by
      by_cases hb : B.isEmpty = true
      · simp [hb] at h0
      · exact Bool.eq_false_iff.mpr hb
    have hn0 : n ≠ 0 := by
      intro hz; subst hz; simp at h0
    by_cases h1 : (n == 1) = true
    · rw [if_pos h1] at hadmit
      injection hadmit with hEq; subst hEq
      have hn1 : n = 1 := beq_iff_eq.mp h1
      subst hn1
      have hsingle (Z : Config) : arrayConfig r 1 step phaseStep Z = Z := by
        funext p
        apply Bool.eq_iff_iff.mpr
        rw [arrayConfig_iff]
        constructor
        · rintro ⟨k,hk,hp⟩
          have hk0 : k = 0 := by omega
          subst hk0; simp [evolve,shift,sub] at hp; exact hp
        · intro hp
          exact ⟨0,Nat.zero_lt_one,by simp [evolve,shift,sub]; exact hp⟩
      exact ⟨fun t => by rw [hsingle,hsingle], by rw [hsingle]; exact hB⟩
    · rw [if_neg h1] at hadmit
      dsimp only at hadmit
      split at hadmit
      · rename_i hcond
        injection hadmit with hEq; subst hEq
        simp only [Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,decide_eq_true_eq] at hcond
        obtain ⟨hveq,hgap⟩ := hcond
        have copyApart (j k : Nat) (hne_jk : j < k) (s : Nat) :
            Apart (evolve r s (evolve r (j * phaseStep) (shift ((j : Int) * step.1, (j : Int) * step.2) X)))
                  (evolve r s (evolve r (k * phaseStep) (shift ((k : Int) * step.1, (k : Int) * step.2) X))) := by
          intro p q hp hq near
          have hbJ := arrayCopy_bound hB hne step phaseStep j s p hp ax
          have hbK := arrayCopy_bound hB hne step phaseStep k s q hq ax
          rw [← hveq] at hbJ hbK
          have hDpos : (0 : Int) < (B.denom : Int) := by have := B.pos; omega
          have hkj : (1 : Int) ≤ (k : Int) - (j : Int) := by omega
          rcases hgap with ⟨hstrPos,hpos⟩ | ⟨hstrNeg,hneg⟩
          · have hstride0 : 0 ≤ arrayStride ax step phaseStep B := by omega
            have hstepMul : arrayStride ax step phaseStep B ≤
                ((k : Int) - (j : Int)) * arrayStride ax step phaseStep B := by
              have := Int.mul_le_mul_of_nonneg_right hkj hstride0
              simpa [Int.one_mul] using this
            rw [Int.sub_mul] at hstepMul
            have hwideD : (B.denom : Int) * (2 * ax.l1) < (B.denom : Int) * (ax.dot q - ax.dot p) := by
              rw [Int.mul_sub]
              have e2 : (B.denom : Int) * (2 * ax.l1) = 2 * (B.denom : Int) * ax.l1 := by
                rw [← Int.mul_assoc,Int.mul_comm (B.denom : Int) 2]
              rw [e2]
              unfold arrayStride at hpos hstepMul
              omega
            have hwide : 2 * ax.l1 < ax.dot q - ax.dot p := by
              by_cases hlt : 2 * ax.l1 < ax.dot q - ax.dot p
              · exact hlt
              · have := Int.mul_le_mul_of_nonneg_left (show ax.dot q - ax.dot p ≤ 2 * ax.l1 by omega) (by omega : (0 : Int) ≤ (B.denom : Int))
                omega
            exact ConeAxis.dot_apart ax p q hwide near
          · have hstride0 : 0 ≤ -arrayStride ax step phaseStep B := by omega
            have hstepMul : -arrayStride ax step phaseStep B ≤
                ((k : Int) - (j : Int)) * (-arrayStride ax step phaseStep B) := by
              have := Int.mul_le_mul_of_nonneg_right hkj hstride0
              simpa [Int.one_mul] using this
            rw [Int.sub_mul,Int.mul_neg,Int.mul_neg] at hstepMul
            have hwideD : (B.denom : Int) * (2 * ax.l1) < (B.denom : Int) * (ax.dot p - ax.dot q) := by
              rw [Int.mul_sub]
              have e2 : (B.denom : Int) * (2 * ax.l1) = 2 * (B.denom : Int) * ax.l1 := by
                rw [← Int.mul_assoc,Int.mul_comm (B.denom : Int) 2]
              rw [e2]
              unfold arrayStride at hneg hstepMul
              omega
            have hwide : 2 * ax.l1 < ax.dot p - ax.dot q := by
              by_cases hlt : 2 * ax.l1 < ax.dot p - ax.dot q
              · exact hlt
              · have := Int.mul_le_mul_of_nonneg_left (show ax.dot p - ax.dot q ≤ 2 * ax.l1 by omega) (by omega : (0 : Int) ≤ (B.denom : Int))
                omega
            exact ConeAxis.dot_apart ax q p hwide (by simp only [within] at near ⊢; omega)
        have hevPrefix : ∀ m ≤ n, ∀ t : Nat,
            evolve r t (arrayConfig r m step phaseStep X) =
              arrayConfig r m step phaseStep (evolve r t X) := by
          intro m hm
          induction m with
          | zero =>
            intro t
            have hnil (Z : Config) : arrayConfig r 0 step phaseStep Z = emptyConfig := by
              funext p; simp [arrayConfig,emptyConfig]
            rw [hnil,hnil,steady r emptyConfig (step_empty r q) t]
          | succ m ih =>
            intro t
            rw [arrayConfig_succ,arrayConfig_succ,merge_evolve r q,ih (by omega) t]
            · congr 1
              rw [← evolve_add,show m * phaseStep + t = t + m * phaseStep by omega,evolve_add,evolve_shift]
            · intro s _
              rw [ih (by omega) s]
              intro p q hp hq
              rw [arrayConfig_iff] at hp
              obtain ⟨j,hj,hjp⟩ := hp
              rw [← evolve_shift,← evolve_add,show s + j * phaseStep = j * phaseStep + s by omega,evolve_add] at hjp
              exact copyApart j m hj s p q hjp hq
        refine ⟨hevPrefix n (Nat.le_refl n),?_⟩
        unfold InCone
        simp only [isEmpty_mkOf,ite_false,denom_mkOf]
        intro t p hp ax'
        rw [hevPrefix n (Nat.le_refl n) t,arrayConfig_iff] at hp
        obtain ⟨k,hk,hkp⟩ := hp
        rw [← evolve_shift,← evolve_add,show t + k * phaseStep = k * phaseStep + t by omega,evolve_add] at hkp
        have hb := arrayCopy_bound hB hne step phaseStep k t p hkp ax'
        rw [loOf_mkOf,hiOf_mkOf,vLoOf_mkOf,vHiOf_mkOf]
        let dLo := (B.denom : Int) * ax'.dot step + (phaseStep : Int) * B.vLoOf ax'
        let dHi := (B.denom : Int) * ax'.dot step + (phaseStep : Int) * B.vHiOf ax'
        have hk0 : (0 : Int) ≤ (k : Int) := Int.ofNat_nonneg k
        have hkle : (k : Int) ≤ ((n - 1 : Nat) : Int) := by omega
        have hminLo : min 0 (((n - 1 : Nat) : Int) * dLo) ≤ (k : Int) * dLo := by
          by_cases hd : 0 ≤ dLo
          · have : 0 ≤ (k : Int) * dLo := Int.mul_nonneg hk0 hd
            omega
          · have hmul := Int.mul_le_mul_of_nonneg_right hkle (by omega : 0 ≤ -dLo)
            rw [Int.mul_neg,Int.mul_neg] at hmul
            omega
        have hmaxHi : (k : Int) * dHi ≤ max 0 (((n - 1 : Nat) : Int) * dHi) := by
          by_cases hd : 0 ≤ dHi
          · have hmul := Int.mul_le_mul_of_nonneg_right hkle hd
            omega
          · have hmul := Int.mul_nonneg hk0 (by omega : 0 ≤ -dHi)
            rw [Int.mul_neg] at hmul
            omega
        change B.loOf ax' + min 0 (((n - 1 : Nat) : Int) * dLo) + (t : Int) * B.vLoOf ax' ≤
            (B.denom : Int) * ax'.dot p ∧
          (B.denom : Int) * ax'.dot p ≤
            B.hiOf ax' + max 0 (((n - 1 : Nat) : Int) * dHi) + (t : Int) * B.vHiOf ax'
        change B.loOf ax' + (k : Int) * dLo + (t : Int) * B.vLoOf ax' ≤ (B.denom : Int) * ax'.dot p ∧
          (B.denom : Int) * ax'.dot p ≤ B.hiOf ax' + (k : Int) * dHi + (t : Int) * B.vHiOf ax' at hb
        omega
      · contradiction

/-- Exact O(1) Euclidean index inversion for an admitted `array1D`: returns the
    UNIQUE candidate index `k < n` whose copy could possibly be live at `(t, p)`. -/
def arrayInvertIndex (ax : ConeAxis) (n : Nat) (step : Point) (phaseStep : Nat)
    (B : ConeBox) (t : Nat) (p : Point) : Option Nat :=
  if n == 0 || B.isEmpty then none
  else if n == 1 then some 0
  else
    let stride := arrayStride ax step phaseStep B
    let vw := B.vLoOf ax
    let vP := (B.denom : Int) * ax.dot p
    if 0 < stride then
      let num := vP - (B.loOf ax + (t : Int) * vw)
      let k := num / stride
      if 0 ≤ k && k < (n : Int) then some k.toNat else none
    else if stride < 0 then
      let s := -stride
      let num := (B.hiOf ax + (t : Int) * vw) - vP
      let k := num / s
      if 0 ≤ k && k < (n : Int) then some k.toNat else none
    else none

private theorem unique_div_eq (num s k : Int) (hs : 0 < s)
    (hlo : k * s ≤ num) (hhi : num < (k + 1) * s) : num / s = k := by
  have hdm := Int.ediv_add_emod num s
  have hm0 := Int.emod_nonneg num (b := s) (by omega)
  have hm1 := Int.emod_lt_of_pos num hs
  have hcomm : s * (num / s) = (num / s) * s := Int.mul_comm s (num / s)
  by_cases hlt : num / s < k
  · have hmul := Int.mul_le_mul_of_nonneg_right (show num / s + 1 ≤ k by omega) (by omega : 0 ≤ s)
    rw [Int.add_mul,Int.one_mul] at hmul
    omega
  · by_cases hgt : k < num / s
    · have hmul := Int.mul_le_mul_of_nonneg_right (show k + 1 ≤ num / s by omega) (by omega : 0 ≤ s)
      omega
    · omega

theorem arrayInvertIndex_exact {r : Rule} (q : r false 0 = false)
    (ax : ConeAxis) (n : Nat) (step : Point) (phaseStep : Nat)
    {B B' : ConeBox} {X : Config}
    (hB : InCone r B X) (hadmit : arrayAdmit ax n step phaseStep B = some B')
    (t : Nat) (p : Point) :
    evolve r t (arrayConfig r n step phaseStep X) p =
      match arrayInvertIndex ax n step phaseStep B t p with
      | none => false
      | some k => evolve r (k * phaseStep + t) (shift ((k : Int) * step.1, (k : Int) * step.2) X) p := by
  have hev := (arrayAdmit_sound q ax n step phaseStep hB hadmit).1 t
  rw [hev]
  have hcopy (k : Nat) :
      evolve r (k * phaseStep) (shift ((k : Int) * step.1, (k : Int) * step.2) (evolve r t X)) p =
      evolve r (k * phaseStep + t) (shift ((k : Int) * step.1, (k : Int) * step.2) X) p := by
    rw [← evolve_shift,← evolve_add,show t + k * phaseStep = k * phaseStep + t by omega]
  unfold arrayAdmit at hadmit
  unfold arrayInvertIndex
  by_cases h0 : (n == 0 || B.isEmpty) = true
  · rw [if_pos h0]
    simp only [Bool.or_eq_true,beq_iff_eq] at h0
    apply Bool.eq_false_iff.mpr
    intro htrue
    rw [arrayConfig_iff] at htrue
    rcases htrue with ⟨k,hk,hp⟩
    rcases h0 with rfl | hBe
    · omega
    · unfold InCone at hB; rw [if_pos hBe] at hB
      rw [hB,steady r emptyConfig (step_empty r q),evolve_shift,steady r emptyConfig (step_empty r q)] at hp
      simp [shift,emptyConfig] at hp
  · rw [if_neg h0] at hadmit ⊢
    have hne : B.isEmpty = false := by
      by_cases hb : B.isEmpty = true
      · simp [hb] at h0
      · exact Bool.eq_false_iff.mpr hb
    by_cases h1 : (n == 1) = true
    · rw [if_pos h1]
      have hn1 : n = 1 := beq_iff_eq.mp h1
      subst hn1
      apply Bool.eq_iff_iff.mpr
      rw [arrayConfig_iff]
      constructor
      · rintro ⟨k,hk,hp⟩
        have hk0 : k = 0 := by omega
        subst hk0; rw [hcopy 0] at hp; exact hp
      · intro hp
        exact ⟨0,Nat.zero_lt_one,by rw [hcopy 0]; exact hp⟩
    · rw [if_neg h1] at hadmit ⊢
      dsimp only at hadmit ⊢
      split at hadmit
      · rename_i hcond
        simp only [Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,decide_eq_true_eq] at hcond
        obtain ⟨hveq,hgap⟩ := hcond
        have hDpos : (0 : Int) < (B.denom : Int) := by have := B.pos; omega
        have hl1 : 0 < ax.l1 := by cases ax <;> decide
        have h2Dl1 : 0 < 2 * (B.denom : Int) * ax.l1 := by
          have := Int.mul_pos (show (0 : Int) < 2 * (B.denom : Int) by omega) hl1; omega
        have hminGap : ∀ k < n,
            evolve r (k * phaseStep + t) (shift ((k : Int) * step.1, (k : Int) * step.2) X) p = true →
            B.loOf ax + (k : Int) * arrayStride ax step phaseStep B + (t : Int) * B.vLoOf ax ≤
              (B.denom : Int) * ax.dot p ∧
            (B.denom : Int) * ax.dot p ≤
              B.hiOf ax + (k : Int) * arrayStride ax step phaseStep B + (t : Int) * B.vLoOf ax := by
          intro k _ hkp
          rw [evolve_add] at hkp
          have hb := arrayCopy_bound hB hne step phaseStep k t p hkp ax
          rw [← hveq] at hb
          exact hb
        rcases hgap with ⟨hstrPos,hpos⟩ | ⟨hstrNeg,hneg⟩
        · rw [if_pos hstrPos]
          let stride := arrayStride ax step phaseStep B
          let num := (B.denom : Int) * ax.dot p - (B.loOf ax + (t : Int) * B.vLoOf ax)
          let kInt := num / stride
          apply Bool.eq_iff_iff.mpr
          rw [arrayConfig_iff]
          constructor
          · rintro ⟨k,hk,hkp⟩
            rw [hcopy k] at hkp
            have hb := hminGap k hk hkp
            have hlo : (k : Int) * stride ≤ num := by
              dsimp only [stride,num]; omega
            have hhi : num < ((k : Int) + 1) * stride := by
              rw [Int.add_mul,Int.one_mul]
              dsimp only [stride,num]; omega
            have hdiv : kInt = (k : Int) := unique_div_eq num stride (k : Int) hstrPos hlo hhi
            have hrange : (decide (0 ≤ kInt) && decide (kInt < (n : Int))) = true := by
              rw [hdiv]; simp only [Bool.and_eq_true,decide_eq_true_eq]; omega
            change (match (if (decide (0 ≤ kInt) && decide (kInt < (n : Int))) = true then some kInt.toNat else none) with
              | none => false
              | some j => evolve r (j * phaseStep + t) (shift ((j : Int) * step.1, (j : Int) * step.2) X) p) = true
            rw [if_pos hrange,hdiv,Int.toNat_ofNat]
            exact hkp
          · intro hrhs
            change (match (if (decide (0 ≤ kInt) && decide (kInt < (n : Int))) = true then some kInt.toNat else none) with
              | none => false
              | some j => evolve r (j * phaseStep + t) (shift ((j : Int) * step.1, (j : Int) * step.2) X) p) = true at hrhs
            by_cases hrange : (decide (0 ≤ kInt) && decide (kInt < (n : Int))) = true
            · rw [if_pos hrange] at hrhs
              simp only [Bool.and_eq_true,decide_eq_true_eq] at hrange
              refine ⟨kInt.toNat,by omega,?_⟩
              rw [hcopy]; exact hrhs
            · rw [if_neg hrange] at hrhs; contradiction
        · rw [if_neg (by omega),if_pos hstrNeg]
          let s := -arrayStride ax step phaseStep B
          let num := (B.hiOf ax + (t : Int) * B.vLoOf ax) - (B.denom : Int) * ax.dot p
          let kInt := num / s
          have hgapS : (B.hiOf ax - B.loOf ax) + 2 * (B.denom : Int) * ax.l1 < s := hneg
          apply Bool.eq_iff_iff.mpr
          rw [arrayConfig_iff]
          constructor
          · rintro ⟨k,hk,hkp⟩
            rw [hcopy k] at hkp
            have hb := hminGap k hk hkp
            have hnegMul : (k : Int) * arrayStride ax step phaseStep B = -((k : Int) * s) := by
              dsimp only [s]; rw [Int.mul_neg,Int.neg_neg]
            rw [hnegMul] at hb
            have hlo : (k : Int) * s ≤ num := by
              dsimp only [num]; omega
            have hhi : num < ((k : Int) + 1) * s := by
              rw [Int.add_mul,Int.one_mul]
              dsimp only [num]; omega
            have hdiv : kInt = (k : Int) := unique_div_eq num s (k : Int) (by dsimp only [s]; omega) hlo hhi
            have hrange : (decide (0 ≤ kInt) && decide (kInt < (n : Int))) = true := by
              rw [hdiv]; simp only [Bool.and_eq_true,decide_eq_true_eq]; omega
            change (match (if (decide (0 ≤ kInt) && decide (kInt < (n : Int))) = true then some kInt.toNat else none) with
              | none => false
              | some j => evolve r (j * phaseStep + t) (shift ((j : Int) * step.1, (j : Int) * step.2) X) p) = true
            rw [if_pos hrange,hdiv,Int.toNat_ofNat]
            exact hkp
          · intro hrhs
            change (match (if (decide (0 ≤ kInt) && decide (kInt < (n : Int))) = true then some kInt.toNat else none) with
              | none => false
              | some j => evolve r (j * phaseStep + t) (shift ((j : Int) * step.1, (j : Int) * step.2) X) p) = true at hrhs
            by_cases hrange : (decide (0 ≤ kInt) && decide (kInt < (n : Int))) = true
            · rw [if_pos hrange] at hrhs
              simp only [Bool.and_eq_true,decide_eq_true_eq] at hrange
              refine ⟨kInt.toNat,by omega,?_⟩
              rw [hcopy]; exact hrhs
            · rw [if_neg hrange] at hrhs; contradiction
      · contradiction

/-- Rewind a `ConeBox` backward in time by `t0 : Nat` without widening its
    velocity interval `[vLo, vHi]`. For any `t ≥ t0`, `(B.rewind t0)` at tick `t`
    has the exact same slice as `B` at tick `t - t0`. -/
def rewind (t0 : Nat) (B : ConeBox) : ConeBox :=
  if B.isEmpty then empty
  else
    mkOf B.denom B.pos
      (fun ax => B.loOf ax - (t0 : Int) * B.vLoOf ax)
      (fun ax => B.hiOf ax - (t0 : Int) * B.vHiOf ax)
      B.vLoOf B.vHiOf false

end ConeBox

export ConeBox (arrayConfig arrayConfig_iff)

/-! ### `DynPlaced` cone bounds, $D_4$ lifting, and exact point queries -/

def boxMinDot (ax : ConeAxis) (lo hi : Point) : Int :=
  match ax with
  | .axX     => lo.1
  | .axY     => lo.2
  | .axDiagP => lo.1 + lo.2
  | .axDiagM => lo.1 - hi.2

def boxMaxDot (ax : ConeAxis) (lo hi : Point) : Int :=
  match ax with
  | .axX     => hi.1
  | .axY     => hi.2
  | .axDiagP => hi.1 + hi.2
  | .axDiagM => hi.1 - lo.2

theorem boxDot_bound (ax : ConeAxis) (lo hi p : Point)
    (hx1 : lo.1 ≤ p.1) (hx2 : p.1 ≤ hi.1) (hy1 : lo.2 ≤ p.2) (hy2 : p.2 ≤ hi.2) :
    boxMinDot ax lo hi ≤ ax.dot p ∧ ax.dot p ≤ boxMaxDot ax lo hi := by
  cases ax <;> simp [boxMinDot,boxMaxDot,ConeAxis.dot] <;> omega

end CVLab.PlanarCompose

namespace CVLab.PlanarSchedule.DynPlaced

open CVLab PlanarSupport PlanarRaster PlanarIndex PlanarResidual PlanarSchedule PlanarCompose

/-- Lift a placed carrier across any $D_4$ planar symmetry `f : Frame`. -/
def transform {r : Rule} (f : Frame) (c : DynPlaced r) : DynPlaced r :=
  ⟨c.carrier.transform f, f.place c.origin, c.phase⟩

theorem eval_transform {r : Rule} (f : Frame) (c : DynPlaced r) :
    (c.transform f).eval = c.eval ∘ f.read := by
  unfold transform eval DynCarrier.place DynCarrier.transform
  dsimp only
  rw [maskTransform_eval,evolve_shift,evolve_shift,
      evolve_reindex r f.read (frameRead_add f) (frameRead_moore f)]
  funext p
  simp only [shift,Function.comp_apply,frameRead_sub,Frame.read_place]

/-- Tight 4-axis octagonal `ConeBox` of a placed carrier `c` with denominator
    `c.carrier.period` and exact single velocity `vLo = vHi = ax.dot vel`. -/
def coneBox {r : Rule} (c : DynPlaced r) : ConeBox :=
  let P := c.carrier.period
  let Pi : Int := (P : Int)
  let phi : Int := ((c.phase % P : Nat) : Int)
  let o := c.origin
  let bLo := c.carrier.boxMin
  let bHi := c.carrier.boxMax
  let vel := c.carrier.vel
  ConeBox.mkOf P c.carrier.pos
    (fun ax =>
      let v := ax.dot vel
      Pi * (ax.dot o + boxMinDot ax bLo bHi) + min ((phi - (Pi - 1)) * v) (phi * v))
    (fun ax =>
      let v := ax.dot vel
      Pi * (ax.dot o + boxMaxDot ax bLo bHi) + max ((phi - (Pi - 1)) * v) (phi * v))
    (fun ax => ax.dot vel)
    (fun ax => ax.dot vel)
    false

theorem inCone {r : Rule} (c : DynPlaced r) :
    ConeBox.InCone r c.coneBox c.eval := by
  unfold ConeBox.InCone coneBox
  simp only [ConeBox.isEmpty_mkOf,ite_false,ConeBox.denom_mkOf]
  intro t p hp ax
  rw [ConeBox.loOf_mkOf,ConeBox.hiOf_mkOf,ConeBox.vLoOf_mkOf,ConeBox.vHiOf_mkOf]
  unfold eval at hp
  rw [← evolve_add] at hp
  let P := c.carrier.period
  let tot := c.phase % P + t
  have hbb := c.carrier.box_bound c.origin tot p hp
  let qNat := tot / P
  let remNat := tot % P
  have hdiv : P * qNat + remNat = tot := Nat.div_add_mod tot P
  have hremLt : remNat < P := Nat.mod_lt tot c.carrier.pos
  have hPpos : (0 : Int) < (P : Int) := by have := c.carrier.pos; omega
  let base : Point := add c.origin ((qNat : Int) * c.carrier.vel.1, (qNat : Int) * c.carrier.vel.2)
  have hsub : c.carrier.boxMin.1 ≤ (sub p base).1 ∧ (sub p base).1 ≤ c.carrier.boxMax.1 ∧
      c.carrier.boxMin.2 ≤ (sub p base).2 ∧ (sub p base).2 ≤ c.carrier.boxMax.2 := by
    simp only [sub,base,add,Prod.fst,Prod.snd,qNat,P]; omega
  have hbd := boxDot_bound ax c.carrier.boxMin c.carrier.boxMax (sub p base)
    hsub.1 hsub.2.1 hsub.2.2.1 hsub.2.2.2
  rw [ConeAxis.dot_sub,ConeAxis.dot_add,ConeAxis.dot_scale] at hbd
  have hbdP1 := Int.mul_le_mul_of_nonneg_left hbd.1 (by omega : (0 : Int) ≤ (P : Int))
  have hbdP2 := Int.mul_le_mul_of_nonneg_left hbd.2 (by omega : (0 : Int) ≤ (P : Int))
  have hPqLo : ((c.phase % P : Nat) : Int) + (t : Int) - ((P : Int) - 1) ≤ (P : Int) * (qNat : Int) := by
    have : (P : Int) * (qNat : Int) + (remNat : Int) = ((c.phase % P : Nat) : Int) + (t : Int) := by
      have : ((P * qNat + remNat : Nat) : Int) = ((tot : Nat) : Int) := congrArg Nat.cast hdiv
      simp only [Int.natCast_add,Int.natCast_mul] at this
      dsimp only [tot] at this
      rw [Int.natCast_add] at this
      exact this
    omega
  have hPqHi : (P : Int) * (qNat : Int) ≤ ((c.phase % P : Nat) : Int) + (t : Int) := by
    have : (P : Int) * (qNat : Int) + (remNat : Int) = ((c.phase % P : Nat) : Int) + (t : Int) := by
      have : ((P * qNat + remNat : Nat) : Int) = ((tot : Nat) : Int) := congrArg Nat.cast hdiv
      simp only [Int.natCast_add,Int.natCast_mul] at this
      dsimp only [tot] at this
      rw [Int.natCast_add] at this
      exact this
    omega
  let v := ax.dot c.carrier.vel
  have hvBounds :
      min ((((c.phase % P : Nat) : Int) - ((P : Int) - 1)) * v) (((c.phase % P : Nat) : Int) * v) +
        (t : Int) * v ≤ (P : Int) * ((qNat : Int) * v) ∧
      (P : Int) * ((qNat : Int) * v) ≤
      max ((((c.phase % P : Nat) : Int) - ((P : Int) - 1)) * v) (((c.phase % P : Nat) : Int) * v) +
        (t : Int) * v := by
    rw [← Int.mul_assoc]
    by_cases hv : 0 ≤ v
    · have h1 := Int.mul_le_mul_of_nonneg_right hPqLo hv
      have h2 := Int.mul_le_mul_of_nonneg_right hPqHi hv
      have e1 : (((c.phase % P : Nat) : Int) + (t : Int) - ((P : Int) - 1)) * v =
          (((c.phase % P : Nat) : Int) - ((P : Int) - 1)) * v + (t : Int) * v := by
        rw [show ((c.phase % P : Nat) : Int) + (t : Int) - ((P : Int) - 1) =
            (((c.phase % P : Nat) : Int) - ((P : Int) - 1)) + (t : Int) by omega, Int.add_mul]
      rw [e1] at h1
      rw [Int.add_mul] at h2
      omega
    · have h1 := Int.mul_le_mul_of_nonneg_right hPqHi (by omega : 0 ≤ -v)
      have h2 := Int.mul_le_mul_of_nonneg_right hPqLo (by omega : 0 ≤ -v)
      rw [Int.mul_neg,Int.mul_neg,Int.add_mul] at h1
      have e2 : (((c.phase % P : Nat) : Int) + (t : Int) - ((P : Int) - 1)) * (-v) =
          -((((c.phase % P : Nat) : Int) - ((P : Int) - 1)) * v + (t : Int) * v) := by
        rw [show ((c.phase % P : Nat) : Int) + (t : Int) - ((P : Int) - 1) =
            (((c.phase % P : Nat) : Int) - ((P : Int) - 1)) + (t : Int) by omega,
            Int.add_mul,Int.mul_neg,Int.mul_neg]
        omega
      rw [e2,Int.mul_neg] at h2
      omega
  rw [Int.mul_sub,Int.mul_add] at hbdP1 hbdP2
  rw [Int.mul_add,Int.mul_add]
  dsimp only [P,v] at hvBounds hbdP1 hbdP2
  omega

/-- Direct allocation-free point query on a placed carrier (avoids `maskShift`
    and skips redundant `coneBox` recomputation when called from `AdmittedDAG`). -/
def queryDirect {r : Rule} (c : DynPlaced r) (t : Nat) (p : Point) : Bool :=
  let c' := c.jumpTicks t
  (evolveMask r (c'.phase % c'.carrier.period) c'.carrier.seed).contains (sub p c'.origin)

theorem queryDirect_exact {r : Rule} (q : r false 0 = false) (c : DynPlaced r) (t : Nat) (p : Point) :
    c.queryDirect t p = evolve r t c.eval p := by
  unfold queryDirect
  dsimp only
  rw [DynPlaced.eval_jumpTicks,DynPlaced.eval,DynCarrier.place,evolve_shift,shift]
  exact congrFun (evolveMask_exact r q ((c.jumpTicks t).phase % (c.jumpTicks t).carrier.period)
    (c.jumpTicks t).carrier.seed) (sub p (c.jumpTicks t).origin)

private def phaseFramesLoop {r : Rule} (q : r false 0 = false) (seed : Mask) :
    (rem t : Nat) → (cur : Mask) →
    (hcur : maskConfig cur = evolve r t (maskConfig seed)) →
    (acc : Array Mask) → (hsz : acc.size = t) →
    (hacc : ∀ (s : Nat) (hs : s < acc.size), maskConfig acc[s] = evolve r s (maskConfig seed)) →
    { arr : Array Mask // ∀ (s : Nat) (hs : s < arr.size), maskConfig arr[s] = evolve r s (maskConfig seed) }
  | 0, _, _, _, acc, _, hacc => ⟨acc, hacc⟩
  | rem + 1, t, cur, hcur, acc, hsz, hacc =>
    let acc' := acc.push cur
    have hsz' : acc'.size = t + 1 := by rw [Array.size_push,hsz]
    have hacc' : ∀ (s : Nat) (hs : s < acc'.size), maskConfig acc'[s] = evolve r s (maskConfig seed) := by
      intro s hs
      rw [Array.size_push] at hs
      by_cases hlt : s < acc.size
      · rw [Array.getElem_push_lt hlt]
        exact hacc s hlt
      · have heq : s = acc.size := by omega
        have hst : s = t := by omega
        subst heq
        rw [Array.getElem_push_eq,hcur,hst]
    let next := stepSparse r cur
    have hnext : maskConfig next = evolve r (t + 1) (maskConfig seed) := by
      rw [stepSparse_exact r q cur,hcur]
      exact (evolve_add r t 1 (maskConfig seed)).symm
    phaseFramesLoop q seed rem (t + 1) next hnext acc' hsz' hacc'

/-- Precompute all `P` phase masks `[seed, step seed, ..., evolve (P-1) seed]`
    once for O(1) per-pixel point queries. -/
def buildPhaseFrames {r : Rule} (q : r false 0 = false) (c : DynPlaced r) :
    { arr : Array Mask // ∀ (s : Nat) (hs : s < arr.size), maskConfig arr[s] = evolve r s (maskConfig c.carrier.seed) } :=
  phaseFramesLoop q c.carrier.seed c.carrier.period 0 c.carrier.seed rfl #[] rfl
    (fun _ hs => False.elim (Nat.not_lt_zero _ hs))

/-- O(1) point query on a placed carrier using precomputed phase masks `frames`. -/
def queryWithFrames {r : Rule} (frames : Array Mask) (c : DynPlaced r) (t : Nat) (p : Point) : Bool :=
  let c' := c.jumpTicks t
  let rem := c'.phase % c'.carrier.period
  if h : rem < frames.size then
    frames[rem].contains (sub p c'.origin)
  else
    (evolveMask r rem c'.carrier.seed).contains (sub p c'.origin)

theorem queryWithFrames_exact {r : Rule} (q : r false 0 = false) (frames : Array Mask)
    (c : DynPlaced r)
    (hfr : ∀ (s : Nat) (hs : s < frames.size), maskConfig frames[s] = evolve r s (maskConfig c.carrier.seed))
    (t : Nat) (p : Point) :
    c.queryWithFrames frames t p = evolve r t c.eval p := by
  unfold queryWithFrames
  dsimp only
  rw [DynPlaced.eval_jumpTicks,DynPlaced.eval,DynCarrier.place,evolve_shift,shift]
  by_cases hlt : (c.jumpTicks t).phase % (c.jumpTicks t).carrier.period < frames.size
  · rw [dif_pos hlt]
    exact congrFun (hfr _ hlt) (sub p (c.jumpTicks t).origin)
  · rw [dif_neg hlt]
    exact congrFun (evolveMask_exact r q ((c.jumpTicks t).phase % (c.jumpTicks t).carrier.period)
      (c.jumpTicks t).carrier.seed) (sub p (c.jumpTicks t).origin)

/-- Exact point query on a placed carrier at arbitrary tick `t : Nat`
    (with O(1) `ConeBox.containsAt` early-rejection filter). -/
def query {r : Rule} (c : DynPlaced r) (t : Nat) (p : Point) : Bool :=
  if c.coneBox.containsAt t p then c.queryDirect t p else false

theorem query_exact {r : Rule} (q : r false 0 = false) (c : DynPlaced r) (t : Nat) (p : Point) :
    c.query t p = evolve r t c.eval p := by
  unfold query
  cases hbox : c.coneBox.containsAt t p with
  | false =>
    exact (ConeBox.containsAt_false_not_live q c.inCone t p hbox).symm
  | true =>
    rw [if_pos rfl]
    exact c.queryDirect_exact q t p

end CVLab.PlanarSchedule.DynPlaced

namespace CVLab.PlanarCompose

open CVLab PlanarSupport PlanarRaster PlanarIndex PlanarResidual PlanarSchedule

/-! ### First-class settled finite reaction / methuselah primitive (`Reaction`) -/

/-- A first-class settled finite reaction / collision / methuselah primitive on
    the infinite 2D plane: starts from finite mask `init`, settles by tick
    `settleTicks` into forever-decoupled dynamic carriers `outputs`, and carries
    a verified octagonal pre-settlement sweep bound `[preLo, preHi]`. -/
structure Reaction (high : Bool) where
  init : Mask
  settleTicks : Nat
  outputs : List (DynPlaced (rasterRule high))
  settled : ∀ dt : Nat,
    evolve (rasterRule high) (settleTicks + dt) (maskConfig init) =
      PlanarIndex.layer (outputs.map (·.jumpTicks dt)) (fun c => c.eval)
  preLo : ConeAxis → Int
  preHi : ConeAxis → Int
  preBound : ∀ t < settleTicks, ∀ p, evolve (rasterRule high) t (maskConfig init) p = true →
    ∀ ax : ConeAxis, preLo ax ≤ ax.dot p ∧ ax.dot p ≤ preHi ax
  preFrames : Array Mask := #[]
  preFramesExact : ∀ (t : Nat) (ht : t < preFrames.size),
    maskConfig preFrames[t] = evolve (rasterRule high) t (maskConfig init)

namespace Reaction

def eval {high : Bool} (R : Reaction high) : Config :=
  maskConfig R.init

/-- Exact $D_4$ dihedral lifting of a `Reaction` at 0 rule probes. -/
def transform {high : Bool} (f : Frame) (R : Reaction high) : Reaction high where
  init := maskTransform f R.init
  settleTicks := R.settleTicks
  outputs := R.outputs.map (·.transform f)
  settled := by
    intro dt
    rw [maskTransform_eval,
        evolve_reindex (rasterRule high) f.read (frameRead_add f) (frameRead_moore f),
        R.settled dt]
    funext p
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,PlanarIndex.layer_iff,List.mem_map]
    constructor
    · rintro ⟨c,⟨c0,hc0,rfl⟩,hp⟩
      refine ⟨(c0.transform f).jumpTicks dt,⟨c0.transform f,⟨c0,hc0,rfl⟩,rfl⟩,?_⟩
      rw [← DynPlaced.eval_jumpTicks,DynPlaced.eval_transform,
          evolve_reindex (rasterRule high) f.read (frameRead_add f) (frameRead_moore f),
          Function.comp_apply,DynPlaced.eval_jumpTicks]
      exact hp
    · rintro ⟨c,⟨c1,⟨c0,hc0,rfl⟩,rfl⟩,hp⟩
      rw [← DynPlaced.eval_jumpTicks,DynPlaced.eval_transform,
          evolve_reindex (rasterRule high) f.read (frameRead_add f) (frameRead_moore f),
          Function.comp_apply,DynPlaced.eval_jumpTicks] at hp
      exact ⟨c0.jumpTicks dt,⟨c0,hc0,rfl⟩,hp⟩
  preLo := fun ax => let (neg, ax') := ax.pullback f; if neg then -R.preHi ax' else R.preLo ax'
  preHi := fun ax => let (neg, ax') := ax.pullback f; if neg then -R.preLo ax' else R.preHi ax'
  preBound := by
    intro t ht p hp ax
    rw [maskTransform_eval,
        evolve_reindex (rasterRule high) f.read (frameRead_add f) (frameRead_moore f)] at hp
    have hb := R.preBound t ht (f.read p) hp (ax.pullback f).2
    have hpb := ConeAxis.pullback_dot f ax p
    cases hneg : (ax.pullback f).1
    · simp only [hneg,Bool.false_eq_true,ite_false] at hpb ⊢
      rw [hpb]; exact hb
    · simp only [hneg,ite_true] at hpb ⊢
      rw [hpb]; omega
  preFrames := R.preFrames.map (maskTransform f)
  preFramesExact := by
    intro t ht
    rw [Array.size_map] at ht
    rw [Array.getElem_map,maskTransform_eval,R.preFramesExact t ht,maskTransform_eval,
        evolve_reindex (rasterRule high) f.read (frameRead_add f) (frameRead_moore f)]

private def unionRewind {high : Bool} (t0 : Nat) :
    List (DynPlaced (rasterRule high)) → ConeBox
  | [] => ConeBox.empty
  | c :: rest => (c.coneBox.rewind t0).union (unionRewind t0 rest)

private theorem unionRewind_nonempty {high : Bool} (t0 : Nat) (c : DynPlaced (rasterRule high))
    (rest : List (DynPlaced (rasterRule high))) :
    (unionRewind t0 (c :: rest)).isEmpty = false := by
  unfold unionRewind ConeBox.union
  have hce : (c.coneBox.rewind t0).isEmpty = false := rfl
  simp only [hce,Bool.false_eq_true,ite_false]
  cases hre : (unionRewind t0 rest).isEmpty
  · simp [ConeBox.isEmpty_mkOf]
  · exact hce

private theorem unionRewind_bound {high : Bool} (t0 : Nat)
    (cs : List (DynPlaced (rasterRule high))) (c : DynPlaced (rasterRule high))
    (hc : c ∈ cs) (dt : Nat) (p : Point) (hp : (c.jumpTicks dt).eval p = true) (ax : ConeAxis) :
    let B := unionRewind t0 cs
    B.isEmpty = false ∧
    B.loOf ax + ((t0 + dt : Nat) : Int) * B.vLoOf ax ≤ (B.denom : Int) * ax.dot p ∧
    (B.denom : Int) * ax.dot p ≤ B.hiOf ax + ((t0 + dt : Nat) : Int) * B.vHiOf ax := by
  induction cs with
  | nil => cases hc
  | cons a rest ih =>
    have hneAll : (unionRewind t0 (a :: rest)).isEmpty = false := unionRewind_nonempty t0 a rest
    refine ⟨hneAll,?_⟩
    have hA : ∀ (t : Nat) (q : Point), (a.jumpTicks t).eval q = true →
        let Ba := a.coneBox.rewind t0
        Ba.loOf ax + ((t0 + t : Nat) : Int) * Ba.vLoOf ax ≤ (Ba.denom : Int) * ax.dot q ∧
        (Ba.denom : Int) * ax.dot q ≤ Ba.hiOf ax + ((t0 + t : Nat) : Int) * Ba.vHiOf ax := by
      intro t q hq
      rw [← DynPlaced.eval_jumpTicks] at hq
      have hcb := a.inCone t q hq ax
      dsimp only [ConeBox.rewind]
      have hce : a.coneBox.isEmpty = false := rfl
      simp only [hce,Bool.false_eq_true,ite_false,ConeBox.denom_mkOf,ConeBox.loOf_mkOf,ConeBox.hiOf_mkOf,
        ConeBox.vLoOf_mkOf,ConeBox.vHiOf_mkOf,Int.natCast_add,Int.add_mul]
      omega
    rcases List.mem_cons.mp hc with rfl | hmem
    · have ha := hA dt p hp
      dsimp only [unionRewind,ConeBox.union]
      have hce : (c.coneBox.rewind t0).isEmpty = false := rfl
      simp only [hce,Bool.false_eq_true,ite_false]
      cases hre : (unionRewind t0 rest).isEmpty
      · simp only [Bool.false_eq_true,ite_false,ConeBox.denom_mkOf,ConeBox.loOf_mkOf,ConeBox.hiOf_mkOf,
          ConeBox.vLoOf_mkOf,ConeBox.vHiOf_mkOf]
        let Ba := c.coneBox.rewind t0
        let Br := unionRewind t0 rest
        let D := Nat.lcm Ba.denom Br.denom
        let sA : Int := ((D / Ba.denom : Nat) : Int)
        have hmul : Ba.denom * (D / Ba.denom) = D := Nat.mul_div_cancel' (Nat.dvd_lcm_left _ _)
        have hs0 : (0 : Int) ≤ sA := Int.ofNat_nonneg _
        have h1 := Int.mul_le_mul_of_nonneg_left ha.1 hs0
        have h2 := Int.mul_le_mul_of_nonneg_left ha.2 hs0
        rw [Int.mul_add] at h1 h2
        have eD : sA * ((Ba.denom : Int) * ax.dot p) = (D : Int) * ax.dot p := by
          rw [← Int.mul_assoc,Int.mul_comm sA (Ba.denom : Int),← Int.natCast_mul,hmul]
        have eLo : sA * (((t0 + dt : Nat) : Int) * Ba.vLoOf ax) =
            ((t0 + dt : Nat) : Int) * (sA * Ba.vLoOf ax) := by
          rw [← Int.mul_assoc,Int.mul_comm sA _,Int.mul_assoc]
        have eHi : sA * (((t0 + dt : Nat) : Int) * Ba.vHiOf ax) =
            ((t0 + dt : Nat) : Int) * (sA * Ba.vHiOf ax) := by
          rw [← Int.mul_assoc,Int.mul_comm sA _,Int.mul_assoc]
        change sA * Ba.loOf ax + sA * (((t0 + dt : Nat) : Int) * Ba.vLoOf ax) ≤
            sA * ((Ba.denom : Int) * ax.dot p) at h1
        change sA * ((Ba.denom : Int) * ax.dot p) ≤
            sA * Ba.hiOf ax + sA * (((t0 + dt : Nat) : Int) * Ba.vHiOf ax) at h2
        rw [eD,eLo] at h1
        rw [eD,eHi] at h2
        have ht0 : (0 : Int) ≤ ((t0 + dt : Nat) : Int) := Int.ofNat_nonneg _
        have hminV : ((t0 + dt : Nat) : Int) * min (sA * Ba.vLoOf ax) (((D / Br.denom : Nat) : Int) * Br.vLoOf ax) ≤
            ((t0 + dt : Nat) : Int) * (sA * Ba.vLoOf ax) :=
          Int.mul_le_mul_of_nonneg_left (by omega) ht0
        have hmaxV : ((t0 + dt : Nat) : Int) * (sA * Ba.vHiOf ax) ≤
            ((t0 + dt : Nat) : Int) * max (sA * Ba.vHiOf ax) (((D / Br.denom : Nat) : Int) * Br.vHiOf ax) :=
          Int.mul_le_mul_of_nonneg_left (by omega) ht0
        change min (sA * Ba.loOf ax) (((D / Br.denom : Nat) : Int) * Br.loOf ax) +
            ((t0 + dt : Nat) : Int) * min (sA * Ba.vLoOf ax) (((D / Br.denom : Nat) : Int) * Br.vLoOf ax) ≤
            (D : Int) * ax.dot p ∧
          (D : Int) * ax.dot p ≤
            max (sA * Ba.hiOf ax) (((D / Br.denom : Nat) : Int) * Br.hiOf ax) +
            ((t0 + dt : Nat) : Int) * max (sA * Ba.vHiOf ax) (((D / Br.denom : Nat) : Int) * Br.vHiOf ax)
        omega
      · simp only [ite_true]; exact ha
    · obtain ⟨hre,hr1,hr2⟩ := ih hmem
      dsimp only [unionRewind,ConeBox.union]
      have hce : (a.coneBox.rewind t0).isEmpty = false := rfl
      simp only [hce,hre,Bool.false_eq_true,ite_false,ConeBox.denom_mkOf,ConeBox.loOf_mkOf,ConeBox.hiOf_mkOf,
        ConeBox.vLoOf_mkOf,ConeBox.vHiOf_mkOf]
      let Ba := a.coneBox.rewind t0
      let Br := unionRewind t0 rest
      let D := Nat.lcm Ba.denom Br.denom
      let sB : Int := ((D / Br.denom : Nat) : Int)
      have hmul : Br.denom * (D / Br.denom) = D := Nat.mul_div_cancel' (Nat.dvd_lcm_right _ _)
      have hs0 : (0 : Int) ≤ sB := Int.ofNat_nonneg _
      have h1 := Int.mul_le_mul_of_nonneg_left hr1 hs0
      have h2 := Int.mul_le_mul_of_nonneg_left hr2 hs0
      rw [Int.mul_add] at h1 h2
      have eD : sB * ((Br.denom : Int) * ax.dot p) = (D : Int) * ax.dot p := by
        rw [← Int.mul_assoc,Int.mul_comm sB (Br.denom : Int),← Int.natCast_mul,hmul]
      have eLo : sB * (((t0 + dt : Nat) : Int) * Br.vLoOf ax) =
          ((t0 + dt : Nat) : Int) * (sB * Br.vLoOf ax) := by
        rw [← Int.mul_assoc,Int.mul_comm sB _,Int.mul_assoc]
      have eHi : sB * (((t0 + dt : Nat) : Int) * Br.vHiOf ax) =
          ((t0 + dt : Nat) : Int) * (sB * Br.vHiOf ax) := by
        rw [← Int.mul_assoc,Int.mul_comm sB _,Int.mul_assoc]
      change sB * Br.loOf ax + sB * (((t0 + dt : Nat) : Int) * Br.vLoOf ax) ≤
          sB * ((Br.denom : Int) * ax.dot p) at h1
      change sB * ((Br.denom : Int) * ax.dot p) ≤
          sB * Br.hiOf ax + sB * (((t0 + dt : Nat) : Int) * Br.vHiOf ax) at h2
      rw [eD,eLo] at h1
      rw [eD,eHi] at h2
      have ht0 : (0 : Int) ≤ ((t0 + dt : Nat) : Int) := Int.ofNat_nonneg _
      have hminV : ((t0 + dt : Nat) : Int) * min (((D / Ba.denom : Nat) : Int) * Ba.vLoOf ax) (sB * Br.vLoOf ax) ≤
          ((t0 + dt : Nat) : Int) * (sB * Br.vLoOf ax) :=
        Int.mul_le_mul_of_nonneg_left (by omega) ht0
      have hmaxV : ((t0 + dt : Nat) : Int) * (sB * Br.vHiOf ax) ≤
          ((t0 + dt : Nat) : Int) * max (((D / Ba.denom : Nat) : Int) * Ba.vHiOf ax) (sB * Br.vHiOf ax) :=
        Int.mul_le_mul_of_nonneg_left (by omega) ht0
      change min (((D / Ba.denom : Nat) : Int) * Ba.loOf ax) (sB * Br.loOf ax) +
          ((t0 + dt : Nat) : Int) * min (((D / Ba.denom : Nat) : Int) * Ba.vLoOf ax) (sB * Br.vLoOf ax) ≤
          (D : Int) * ax.dot p ∧
        (D : Int) * ax.dot p ≤
          max (((D / Ba.denom : Nat) : Int) * Ba.hiOf ax) (sB * Br.hiOf ax) +
          ((t0 + dt : Nat) : Int) * max (((D / Ba.denom : Nat) : Int) * Ba.vHiOf ax) (sB * Br.vHiOf ax)
      omega

/-- Exact 4-axis octagonal `ConeBox` of a settled `Reaction`, preserving the
    exact asymptotic velocity cone `[vLo, vHi]` of `outputs` (e.g., `vLo = vHi = 0`
    on all 4 axes for stationary-ash reactions, enabling $10^{30}$-reaction 2D lattices!). -/
def coneBox {high : Bool} (R : Reaction high) : ConeBox :=
  let Bout := unionRewind R.settleTicks R.outputs
  if Bout.isEmpty then
    ConeBox.mkOf 1 Nat.zero_lt_one R.preLo R.preHi (fun _ => 0) (fun _ => 0) false
  else
    let D : Int := (Bout.denom : Int)
    let t0 : Int := (R.settleTicks : Int)
    ConeBox.mkOf Bout.denom Bout.pos
      (fun ax => min (Bout.loOf ax) (D * R.preLo ax - max 0 (t0 * Bout.vLoOf ax)))
      (fun ax => max (Bout.hiOf ax) (D * R.preHi ax + max 0 (-(t0 * Bout.vHiOf ax))))
      Bout.vLoOf Bout.vHiOf false

theorem inCone {high : Bool} (R : Reaction high) :
    ConeBox.InCone (rasterRule high) R.coneBox R.eval := by
  unfold ConeBox.InCone coneBox eval
  let Bout := unionRewind R.settleTicks R.outputs
  by_cases hempty : Bout.isEmpty = true
  · simp only [Bout,hempty,ite_true,ConeBox.isEmpty_mkOf,ite_false,ConeBox.denom_mkOf]
    intro t p hp ax
    rw [ConeBox.loOf_mkOf,ConeBox.hiOf_mkOf,ConeBox.vLoOf_mkOf,ConeBox.vHiOf_mkOf]
    by_cases hlt : t < R.settleTicks
    · have hb := R.preBound t hlt p hp ax
      omega
    · have hge : R.settleTicks ≤ t := by omega
      have heq : t = R.settleTicks + (t - R.settleTicks) := by omega
      rw [heq,R.settled (t - R.settleTicks),PlanarIndex.layer_iff] at hp
      obtain ⟨c,hc,hcp⟩ := hp
      rw [List.mem_map] at hc
      obtain ⟨c0,hc0,rfl⟩ := hc
      have hne := (unionRewind_bound R.settleTicks R.outputs c0 hc0 (t - R.settleTicks) p hcp ax).1
      have : Bout.isEmpty = false := hne
      rw [hempty] at this; contradiction
  · have hBoutF : Bout.isEmpty = false := Bool.eq_false_iff.mpr hempty
    simp only [Bout,hBoutF,Bool.false_eq_true,ite_false,ConeBox.isEmpty_mkOf,ConeBox.denom_mkOf]
    intro t p hp ax
    rw [ConeBox.loOf_mkOf,ConeBox.hiOf_mkOf,ConeBox.vLoOf_mkOf,ConeBox.vHiOf_mkOf]
    by_cases hlt : t < R.settleTicks
    · have hb := R.preBound t hlt p hp ax
      have hD0 : (0 : Int) ≤ (Bout.denom : Int) := Int.ofNat_nonneg _
      have h1 := Int.mul_le_mul_of_nonneg_left hb.1 hD0
      have h2 := Int.mul_le_mul_of_nonneg_left hb.2 hD0
      have ht0 : (0 : Int) ≤ (t : Int) := Int.ofNat_nonneg t
      have htLe : (t : Int) ≤ (R.settleTicks : Int) := by omega
      have hvLo : (t : Int) * Bout.vLoOf ax ≤ max 0 ((R.settleTicks : Int) * Bout.vLoOf ax) := by
        by_cases hv : 0 ≤ Bout.vLoOf ax
        · have := Int.mul_le_mul_of_nonneg_right htLe hv; omega
        · have := Int.mul_nonneg ht0 (by omega : 0 ≤ -Bout.vLoOf ax)
          rw [Int.mul_neg] at this; omega
      have hvHi : -((t : Int) * Bout.vHiOf ax) ≤ max 0 (-((R.settleTicks : Int) * Bout.vHiOf ax)) := by
        by_cases hv : 0 ≤ Bout.vHiOf ax
        · have := Int.mul_nonneg ht0 hv; omega
        · have := Int.mul_le_mul_of_nonneg_right htLe (by omega : 0 ≤ -Bout.vHiOf ax)
          rw [Int.mul_neg,Int.mul_neg] at this; omega
      dsimp only [Bout] at h1 h2 hvLo hvHi
      omega
    · have hge : R.settleTicks ≤ t := by omega
      have heq : t = R.settleTicks + (t - R.settleTicks) := by omega
      rw [heq,R.settled (t - R.settleTicks),PlanarIndex.layer_iff] at hp
      obtain ⟨c,hc,hcp⟩ := hp
      rw [List.mem_map] at hc
      obtain ⟨c0,hc0,rfl⟩ := hc
      have hb := unionRewind_bound R.settleTicks R.outputs c0 hc0 (t - R.settleTicks) p hcp ax
      rw [← heq] at hb
      omega

/-- Direct point query on a `Reaction` at ANY tick `t : Nat` without
    recomputing `R.coneBox` (used inside `AdmittedDAG.queryAt` where the
    precomputed `ConeBox` has already been checked). -/
def queryDirect {high : Bool} (R : Reaction high) (t : Nat) (p : Point) : Bool :=
  if t < R.settleTicks then
    if h : t < R.preFrames.size then
      R.preFrames[t].contains p
    else
      (evolveMask (rasterRule high) t R.init).contains p
  else
    let dt := t - R.settleTicks
    R.outputs.any fun c => c.queryDirect dt p

theorem queryDirect_exact {high : Bool} (R : Reaction high) (t : Nat) (p : Point) :
    R.queryDirect t p = evolve (rasterRule high) t R.eval p := by
  unfold queryDirect
  by_cases hlt : t < R.settleTicks
  · rw [if_pos hlt]
    by_cases hfr : t < R.preFrames.size
    · rw [dif_pos hfr]
      exact congrFun (R.preFramesExact t hfr) p
    · rw [dif_neg hfr]
      have hev := evolveMask_exact (rasterRule high) (quiet high) t R.init
      exact congrFun hev p
  · rw [if_neg hlt]
    have heq : t = R.settleTicks + (t - R.settleTicks) := by omega
    unfold eval
    have hrhs : evolve (rasterRule high) t (maskConfig R.init) p =
        PlanarIndex.layer (R.outputs.map (·.jumpTicks (t - R.settleTicks))) (fun c => c.eval) p := by
      have h1 := R.settled (t - R.settleTicks)
      rw [← heq] at h1
      exact congrFun h1 p
    rw [hrhs]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,PlanarIndex.layer_iff,List.mem_map]
    constructor
    · rintro ⟨c,hc,hq⟩
      rw [DynPlaced.queryDirect_exact (quiet high) c (t - R.settleTicks) p,DynPlaced.eval_jumpTicks] at hq
      exact ⟨c.jumpTicks (t - R.settleTicks),⟨c,hc,rfl⟩,hq⟩
    · rintro ⟨c1,⟨c,hc,rfl⟩,hp⟩
      refine ⟨c,hc,?_⟩
      rw [DynPlaced.queryDirect_exact (quiet high) c (t - R.settleTicks) p,DynPlaced.eval_jumpTicks]
      exact hp

/-- Exact point query on a `Reaction` at ANY tick `t : Nat`:
    - O(1) early-reject via `ConeBox.containsAt`,
    - O(1) pre-settlement frame lookup via `preFrames` for `t < settleTicks`,
    - O(|outputs|) closed-form carrier query for ALL `t ≥ settleTicks` (up to $10^{50}$!). -/
def query {high : Bool} (R : Reaction high) (t : Nat) (p : Point) : Bool :=
  if R.coneBox.containsAt t p then R.queryDirect t p else false

theorem query_exact {high : Bool} (R : Reaction high) (t : Nat) (p : Point) :
    R.query t p = evolve (rasterRule high) t R.eval p := by
  unfold query
  cases hbox : R.coneBox.containsAt t p with
  | false =>
    exact (ConeBox.containsAt_false_not_live (quiet high) R.inCone t p hbox).symm
  | true =>
    rw [if_pos rfl]
    exact R.queryDirect_exact t p

private def maskAxisBounds (m : Mask) : (ConeAxis → Int) × (ConeAxis → Int) :=
  match maskBounds m with
  | none => (fun _ => 0, fun _ => 0)
  | some (lo, hi) => (fun ax => boxMinDot ax lo hi, fun ax => boxMaxDot ax lo hi)

private theorem maskAxisBounds_sound (m : Mask) (p : Point) (hp : maskConfig m p = true) (ax : ConeAxis) :
    (maskAxisBounds m).1 ax ≤ ax.dot p ∧ ax.dot p ≤ (maskAxisBounds m).2 ax := by
  unfold maskAxisBounds
  cases hb : maskBounds m with
  | none =>
    have hnone : ∀ q ∈ m.toList, False := by
      have hfold : ∀ (ps : List Point),
          ps.foldl (fun acc q =>
            match acc with
            | none => some (q, q)
            | some (l, u) => some ((min l.1 q.1, min l.2 q.2), (max u.1 q.1, max u.2 q.2))) none = none →
          ps = [] := by
        intro ps h
        cases ps with
        | nil => rfl
        | cons q rest =>
          exfalso
          have hsome : ∀ (rs : List Point) (lu : Point × Point),
              rs.foldl (fun acc r =>
                match acc with
                | none => some (r, r)
                | some (l, u) => some ((min l.1 r.1, min l.2 r.2), (max u.1 r.1, max u.2 r.2))) (some lu) ≠ none := by
            intro rs
            induction rs with
            | nil => intro lu h'; contradiction
            | cons r rs ih => intro lu; exact ih _
          exact hsome rest (q, q) h
      have hnil := hfold m.toList hb
      intro q hq; rw [hnil] at hq; cases hq
    exact False.elim (hnone p (Std.TreeSet.mem_toList.mpr hp))
  | some lh =>
    rcases lh with ⟨lo,hi⟩
    have hm := maskBounds_sound m lo hi hb p hp
    exact boxDot_bound ax lo hi p hm.1 hm.2.1 hm.2.2.1 hm.2.2.2

/-- Construct a `Reaction` directly from a settled Round 5 `DynWorld.runMemoMask`
    run using `PlanarSupport`'s signed directional horizon bounds (0 extra steps). -/
def ofMemoSettled (high : Bool) (maxP N : Nat) (init : Mask)
    (hEmpty : (DynWorld.runMemoMask high maxP N init).1.clusters = [])
    (hForever : dynAllPairsSafeTicks (DynWorld.runMemoMask high maxP N init).1.carriers = none) :
    Reaction high where
  init := init
  settleTicks := N
  outputs := (DynWorld.runMemoMask high maxP N init).1.carriers
  settled := by
    intro dt
    have h := DynWorld.memo_settled_forever high maxP N (DynWorld.fromMask high init) hEmpty hForever dt
    rw [DynWorld.eval_fromMask] at h
    exact h
  preLo := fun ax => (maskAxisBounds init).1 ax - dirBudget ax.vec.1 ax.vec.2 N
  preHi := fun ax => (maskAxisBounds init).2 ax + dirBudget ax.vec.1 ax.vec.2 N
  preBound := by
    intro t ht p hp ax
    have hsup : rasterRule high = life ∨ rasterRule high = highLife := by
      cases high <;> simp [rasterRule]
    have habove : SignedAbove ax.vec.1 ax.vec.2 ((maskAxisBounds init).1 ax) (maskConfig init) := by
      intro q hq
      rw [← ConeAxis.dot_eq_vec]
      exact (maskAxisBounds_sound init q hq ax).1
    have hbelow : SignedBelow ax.vec.1 ax.vec.2 ((maskAxisBounds init).2 ax) (maskConfig init) := by
      intro q hq
      rw [← ConeAxis.dot_eq_vec]
      exact (maskAxisBounds_sound init q hq ax).2
    have ha := signed_above_bound (rasterRule high) hsup ax.vec.1 ax.vec.2 _ _ habove t p hp
    have hb := signed_below_bound (rasterRule high) hsup ax.vec.1 ax.vec.2 _ _ hbelow t p hp
    have hmono := dirBudget_mono ax.vec.1 ax.vec.2 (show t ≤ N by omega)
    rw [← ConeAxis.dot_eq_vec] at ha hb
    omega
  preFrames := #[]
  preFramesExact := fun _ h => False.elim (Nat.not_lt_zero _ h)

private structure SweepRes (high : Bool) (cur_init : Mask) (bound : Nat) where
  lo : ConeAxis → Int
  hi : ConeAxis → Int
  frames : Array Mask
  hbound : ∀ s < bound, ∀ p, evolve (rasterRule high) s (maskConfig cur_init) p = true →
    ∀ ax, lo ax ≤ ax.dot p ∧ ax.dot p ≤ hi ax
  hframes : ∀ (s : Nat) (hs : s < frames.size),
    maskConfig frames[s] = evolve (rasterRule high) s (maskConfig cur_init)

private def sweepBoundsLoop (high : Bool) (cur_init : Mask) :
    (rem t : Nat) → (cur : Mask) →
    (hcur : maskConfig cur = evolve (rasterRule high) t (maskConfig cur_init)) →
    (lo hi : ConeAxis → Int) →
    (frames : Array Mask) → (hfsz : frames.size = t) →
    (hprev : ∀ s < t, ∀ p, evolve (rasterRule high) s (maskConfig cur_init) p = true →
      ∀ ax, lo ax ≤ ax.dot p ∧ ax.dot p ≤ hi ax) →
    (hfprev : ∀ (s : Nat) (hs : s < frames.size),
      maskConfig frames[s] = evolve (rasterRule high) s (maskConfig cur_init)) →
    SweepRes high cur_init (t + rem)
  | 0, t, _, _, lo, hi, frames, _, hprev, hfprev =>
    ⟨lo, hi, frames, by simpa [Nat.add_zero] using hprev, hfprev⟩
  | rem + 1, t, cur, hcur, lo, hi, frames, hfsz, hprev, hfprev =>
    let ab := maskAxisBounds cur
    let lX := min (lo .axX) (ab.1 .axX)
    let lY := min (lo .axY) (ab.1 .axY)
    let lP := min (lo .axDiagP) (ab.1 .axDiagP)
    let lM := min (lo .axDiagM) (ab.1 .axDiagM)
    let hX := max (hi .axX) (ab.2 .axX)
    let hY := max (hi .axY) (ab.2 .axY)
    let hP := max (hi .axDiagP) (ab.2 .axDiagP)
    let hM := max (hi .axDiagM) (ab.2 .axDiagM)
    let lo' : ConeAxis → Int := fun | .axX => lX | .axY => lY | .axDiagP => lP | .axDiagM => lM
    let hi' : ConeAxis → Int := fun | .axX => hX | .axY => hY | .axDiagP => hP | .axDiagM => hM
    have hprev' : ∀ s < t + 1, ∀ p, evolve (rasterRule high) s (maskConfig cur_init) p = true →
        ∀ ax, lo' ax ≤ ax.dot p ∧ ax.dot p ≤ hi' ax := by
      intro s hs p hp ax
      by_cases hlt : s < t
      · have h0 := hprev s hlt p hp ax
        cases ax <;> dsimp only [lo',hi',lX,lY,lP,lM,hX,hY,hP,hM] <;> omega
      · have heq : s = t := by omega
        subst heq
        rw [← hcur] at hp
        have h0 := maskAxisBounds_sound cur p hp ax
        cases ax <;> dsimp only [lo',hi',lX,lY,lP,lM,hX,hY,hP,hM,ab] <;> omega
    let frames' := frames.push cur
    have hfsz' : frames'.size = t + 1 := by rw [Array.size_push,hfsz]
    have hfprev' : ∀ (s : Nat) (hs : s < frames'.size),
        maskConfig frames'[s] = evolve (rasterRule high) s (maskConfig cur_init) := by
      intro s hs
      rw [Array.size_push] at hs
      by_cases hlt : s < frames.size
      · rw [Array.getElem_push_lt hlt]
        exact hfprev s hlt
      · have heq : s = frames.size := by omega
        have hst : s = t := by omega
        subst heq
        rw [Array.getElem_push_eq,hcur,hst]
    let next := stepSparse (rasterRule high) cur
    have hnext : maskConfig next = evolve (rasterRule high) (t + 1) (maskConfig cur_init) := by
      have h1 := stepSparse_exact (rasterRule high) (quiet high) cur
      rw [h1,hcur]
      exact (evolve_add (rasterRule high) t 1 (maskConfig cur_init)).symm
    let res := sweepBoundsLoop high cur_init rem (t + 1) next hnext lo' hi' frames' hfsz' hprev' hfprev'
    ⟨res.lo, res.hi, res.frames, fun s hs => res.hbound s (by omega), res.hframes⟩

/-- Construct a `Reaction` directly from a settled Round 5 `DynWorld.runMemoMask`
    run with an EXACT tight pre-settlement octagonal sweep bounding box AND
    verified O(1) pre-settlement frame cache over `0 ≤ t < N`. -/
def ofMemoSettledTight (high : Bool) (maxP N : Nat) (init : Mask)
    (hEmpty : (DynWorld.runMemoMask high maxP N init).1.clusters = [])
    (hForever : dynAllPairsSafeTicks (DynWorld.runMemoMask high maxP N init).1.carriers = none) :
    Reaction high :=
  let ab0 := maskAxisBounds init
  let sw := sweepBoundsLoop high init N 0 init rfl ab0.1 ab0.2 #[] rfl
    (fun _ hs => False.elim (Nat.not_lt_zero _ hs))
    (fun _ hs => False.elim (Nat.not_lt_zero _ hs))
  { init := init
    settleTicks := N
    outputs := (DynWorld.runMemoMask high maxP N init).1.carriers
    settled := by
      intro dt
      have h := DynWorld.memo_settled_forever high maxP N (DynWorld.fromMask high init) hEmpty hForever dt
      rw [DynWorld.eval_fromMask] at h
      exact h
    preLo := sw.lo
    preHi := sw.hi
    preBound := by
      have h := sw.hbound
      simpa [Nat.zero_add] using h
    preFrames := sw.frames
    preFramesExact := sw.hframes }

end Reaction

/-! ### Recursive 2D structural expression algebra (`PlanarExpr`) -/

/-- Recursive typed 2D structural expressions over the infinite plane. -/
inductive PlanarExpr (high : Bool) where
  | empty : PlanarExpr high
  | carrier : DynPlaced (rasterRule high) → PlanarExpr high
  | reaction : Reaction high → PlanarExpr high
  | trans : Point → PlanarExpr high → PlanarExpr high
  | sym : Frame → PlanarExpr high → PlanarExpr high
  | advance : Nat → PlanarExpr high → PlanarExpr high
  | par : PlanarExpr high → PlanarExpr high → PlanarExpr high
  | array1D : ConeAxis → Nat → Point → Nat → PlanarExpr high → PlanarExpr high
  | cond : Nat → PlanarExpr high → PlanarExpr high → PlanarExpr high

namespace PlanarExpr

/-- Total deterministic decoding of a `PlanarExpr` into a whole-plane `Config`
    parameterized by external Boolean input environment `env : Nat → Bool`. -/
def eval {high : Bool} (env : Nat → Bool) : PlanarExpr high → Config
  | .empty => emptyConfig
  | .carrier c => c.eval
  | .reaction R => R.eval
  | .trans d e => shift d (e.eval env)
  | .sym f e => (e.eval env) ∘ f.read
  | .advance dt e => evolve (rasterRule high) dt (e.eval env)
  | .par e1 e2 => merge (e1.eval env) (e2.eval env)
  | .array1D _ n step phaseStep e => ConeBox.arrayConfig (rasterRule high) n step phaseStep (e.eval env)
  | .cond v eT eF => if env v then eT.eval env else eF.eval env

/-- Explicit external Boolean variable support of a `PlanarExpr`. -/
def vars {high : Bool} : PlanarExpr high → List Nat
  | .empty | .carrier _ | .reaction _ => []
  | .trans _ e | .sym _ e | .advance _ e | .array1D _ _ _ _ e => e.vars
  | .par e1 e2 => e1.vars ++ e2.vars
  | .cond v eT eF => v :: (eT.vars ++ eF.vars)

/-- External input identity preservation: `eval` depends only on `env` values
    at variables listed in `e.vars`. -/
theorem eval_congr_vars {high : Bool} (e : PlanarExpr high) (env₁ env₂ : Nat → Bool)
    (h : ∀ v ∈ e.vars, env₁ v = env₂ v) :
    e.eval env₁ = e.eval env₂ := by
  induction e with
  | empty => rfl
  | carrier _ => rfl
  | reaction _ => rfl
  | trans d e ih =>
    simp only [eval]
    rw [ih h]
  | sym f e ih =>
    simp only [eval]
    rw [ih h]
  | advance dt e ih =>
    simp only [eval]
    rw [ih h]
  | par e1 e2 ih1 ih2 =>
    simp only [eval]
    rw [ih1 (fun v hv => h v (List.mem_append_left _ hv)),
        ih2 (fun v hv => h v (List.mem_append_right _ hv))]
  | array1D ax n step phaseStep e ih =>
    simp only [eval]
    rw [ih h]
  | cond v eT eF ihT ihF =>
    simp only [eval]
    have hv : env₁ v = env₂ v := h v List.mem_cons_self
    rw [hv]
    rw [ihT (fun u hu => h u (List.mem_cons_of_mem _ (List.mem_append_left _ hu))),
        ihF (fun u hu => h u (List.mem_cons_of_mem _ (List.mem_append_right _ hu)))]

/-- Symbolic causal admission checker: returns `some B` certifying that for ALL
    external environments `env : Nat → Bool`, every `par` and `array1D` inside
    the expression remains strictly `Apart` forever and the whole expression
    stays inside `ConeBox` `B` for all time `t ∈ ℕ`; returns `none` cleanly when
    causal isolation cannot be certified. -/
def admit {high : Bool} : PlanarExpr high → Option ConeBox
  | .empty => some ConeBox.empty
  | .carrier c => some c.coneBox
  | .reaction R => some R.coneBox
  | .trans d e => (e.admit).map (·.translate d)
  | .sym f e => (e.admit).map (·.transform f)
  | .advance dt e => (e.admit).map (·.advance dt)
  | .par e1 e2 =>
    match e1.admit, e2.admit with
    | some B1, some B2 =>
      if ConeBox.disjointForever B1 B2 then some (B1.union B2) else none
    | _, _ => none
  | .array1D ax n step phaseStep e =>
    match e.admit with
    | some B => ConeBox.arrayAdmit ax n step phaseStep B
    | none => none
  | .cond _ eT eF =>
    match eT.admit, eF.admit with
    | some BT, some BF => some (BT.union BF)
    | _, _ => none

theorem admit_inCone {high : Bool} (e : PlanarExpr high) {B : ConeBox}
    (h : e.admit = some B) (env : Nat → Bool) :
    ConeBox.InCone (rasterRule high) B (e.eval env) := by
  induction e generalizing B with
  | empty =>
    simp only [admit] at h; injection h with hEq; subst hEq
    exact ConeBox.inCone_empty (rasterRule high)
  | carrier c =>
    simp only [admit] at h; injection h with hEq; subst hEq
    exact c.inCone
  | reaction R =>
    simp only [admit] at h; injection h with hEq; subst hEq
    exact R.inCone
  | trans d e ih =>
    simp only [admit] at h
    cases h0 : e.admit with
    | none => rw [h0] at h; contradiction
    | some B0 =>
      rw [h0] at h; dsimp only [Option.map] at h
      injection h with hEq; subst hEq
      exact ConeBox.inCone_translate d (ih h0)
  | sym f e ih =>
    simp only [admit] at h
    cases h0 : e.admit with
    | none => rw [h0] at h; contradiction
    | some B0 =>
      rw [h0] at h; dsimp only [Option.map] at h
      injection h with hEq; subst hEq
      exact ConeBox.inCone_transform f (ih h0)
  | advance dt e ih =>
    simp only [admit] at h
    cases h0 : e.admit with
    | none => rw [h0] at h; contradiction
    | some B0 =>
      rw [h0] at h; dsimp only [Option.map] at h
      injection h with hEq; subst hEq
      exact ConeBox.inCone_advance (quiet high) dt (ih h0)
  | par e1 e2 ih1 ih2 =>
    simp only [admit] at h
    cases h1 : e1.admit with
    | none => rw [h1] at h; contradiction
    | some B1 =>
      cases h2 : e2.admit with
      | none => rw [h1,h2] at h; contradiction
      | some B2 =>
        rw [h1,h2] at h; dsimp only at h
        by_cases hd : ConeBox.disjointForever B1 B2 = true
        · rw [if_pos hd] at h; injection h with hEq; subst hEq
          exact (ConeBox.disjointForever_sound (quiet high) (ih1 h1) (ih2 h2) hd).2.2
        · rw [if_neg hd] at h; contradiction
  | array1D ax n step phaseStep e ih =>
    simp only [admit] at h
    cases h0 : e.admit with
    | none => rw [h0] at h; contradiction
    | some B0 =>
      rw [h0] at h; dsimp only at h
      exact (ConeBox.arrayAdmit_sound (quiet high) ax n step phaseStep (ih h0) h).2
  | cond v eT eF ihT ihF =>
    simp only [admit] at h
    cases hT : eT.admit with
    | none => rw [hT] at h; contradiction
    | some BT =>
      cases hF : eF.admit with
      | none => rw [hT,hF] at h; contradiction
      | some BF =>
        rw [hT,hF] at h; dsimp only at h; injection h with hEq; subst hEq
        simp only [eval]
        cases env v
        · exact ConeBox.inCone_union_right (quiet high) (ihF hF)
        · exact ConeBox.inCone_union_left (quiet high) (ihT hT)

/-! ### Algebraic rewrite soundness theorems -/

theorem rewrite_par_comm {high : Bool} (env : Nat → Bool) (e1 e2 : PlanarExpr high) :
    (par e1 e2).eval env = (par e2 e1).eval env := by
  funext p; simp [eval,merge,Bool.or_comm]

theorem rewrite_par_assoc {high : Bool} (env : Nat → Bool) (e1 e2 e3 : PlanarExpr high) :
    (par (par e1 e2) e3).eval env = (par e1 (par e2 e3)).eval env := by
  funext p; simp [eval,merge,Bool.or_assoc]

theorem rewrite_par_empty_left {high : Bool} (env : Nat → Bool) (e : PlanarExpr high) :
    (par empty e).eval env = e.eval env := by
  funext p; simp [eval,merge,emptyConfig]

theorem rewrite_par_empty_right {high : Bool} (env : Nat → Bool) (e : PlanarExpr high) :
    (par e empty).eval env = e.eval env := by
  funext p; simp [eval,merge,emptyConfig]

theorem rewrite_trans_zero {high : Bool} (env : Nat → Bool) (e : PlanarExpr high) :
    (trans (0, 0) e).eval env = e.eval env := by
  funext p; simp [eval,shift,sub]

theorem rewrite_trans_add {high : Bool} (env : Nat → Bool) (d1 d2 : Point) (e : PlanarExpr high) :
    (trans d1 (trans d2 e)).eval env = (trans (add d1 d2) e).eval env := by
  simp only [eval,← shift_add]

theorem rewrite_sym_trans {high : Bool} (env : Nat → Bool) (f : Frame) (d : Point) (e : PlanarExpr high) :
    (sym f (trans d e)).eval env = (trans (f.place d) (sym f e)).eval env := by
  funext p
  simp only [eval,shift,Function.comp_apply,frameRead_sub,Frame.read_place]

theorem rewrite_sym_par {high : Bool} (env : Nat → Bool) (f : Frame) (e1 e2 : PlanarExpr high) :
    (sym f (par e1 e2)).eval env = (par (sym f e1) (sym f e2)).eval env := by
  funext p; simp [eval,merge]

theorem rewrite_cond_same {high : Bool} (env : Nat → Bool) (v : Nat) (e : PlanarExpr high) :
    (cond v e e).eval env = e.eval env := by
  simp only [eval]; cases env v <;> rfl

theorem rewrite_advance_zero {high : Bool} (env : Nat → Bool) (e : PlanarExpr high) :
    (advance 0 e).eval env = e.eval env := by
  simp [eval,evolve]

theorem rewrite_advance_add {high : Bool} (env : Nat → Bool) (dt1 dt2 : Nat) (e : PlanarExpr high) :
    (advance dt1 (advance dt2 e)).eval env = (advance (dt1 + dt2) e).eval env := by
  simp only [eval,← evolve_add,Nat.add_comm dt2 dt1]

theorem rewrite_advance_trans {high : Bool} (env : Nat → Bool) (dt : Nat) (d : Point) (e : PlanarExpr high) :
    (advance dt (trans d e)).eval env = (trans d (advance dt e)).eval env := by
  simp only [eval,evolve_shift]

theorem rewrite_advance_sym {high : Bool} (env : Nat → Bool) (dt : Nat) (f : Frame) (e : PlanarExpr high) :
    (advance dt (sym f e)).eval env = (sym f (advance dt e)).eval env := by
  simp only [eval,evolve_reindex (rasterRule high) f.read (frameRead_add f) (frameRead_moore f)]

theorem rewrite_advance_cond {high : Bool} (env : Nat → Bool) (dt v : Nat) (eT eF : PlanarExpr high) :
    (advance dt (cond v eT eF)).eval env = (cond v (advance dt eT) (advance dt eF)).eval env := by
  simp only [eval]; cases env v <;> rfl

theorem rewrite_advance_carrier {high : Bool} (env : Nat → Bool) (dt : Nat)
    (c : DynPlaced (rasterRule high)) :
    (advance dt (carrier c)).eval env = (carrier (c.jumpTicks dt)).eval env := by
  simp only [eval,DynPlaced.eval_jumpTicks]

theorem rewrite_advance_par {high : Bool} (env : Nat → Bool) (dt : Nat)
    (e1 e2 : PlanarExpr high) {B : ConeBox} (hadmit : (par e1 e2).admit = some B) :
    (advance dt (par e1 e2)).eval env = (par (advance dt e1) (advance dt e2)).eval env := by
  simp only [admit] at hadmit
  cases h1 : e1.admit with
  | none => rw [h1] at hadmit; contradiction
  | some B1 =>
    cases h2 : e2.admit with
    | none => rw [h1,h2] at hadmit; contradiction
    | some B2 =>
      rw [h1,h2] at hadmit; dsimp only at hadmit
      by_cases hd : ConeBox.disjointForever B1 B2 = true
      · exact (ConeBox.disjointForever_sound (quiet high) (admit_inCone e1 h1 env)
          (admit_inCone e2 h2 env) hd).2.1 dt
      · rw [if_neg hd] at hadmit; contradiction

theorem rewrite_advance_array1D {high : Bool} (env : Nat → Bool) (dt : Nat)
    (ax : ConeAxis) (n : Nat) (step : Point) (phaseStep : Nat) (e : PlanarExpr high)
    {B : ConeBox} (hadmit : (array1D ax n step phaseStep e).admit = some B) :
    (advance dt (array1D ax n step phaseStep e)).eval env =
      (array1D ax n step phaseStep (advance dt e)).eval env := by
  simp only [admit] at hadmit
  cases h0 : e.admit with
  | none => rw [h0] at hadmit; contradiction
  | some B0 =>
    rw [h0] at hadmit; dsimp only at hadmit
    exact (ConeBox.arrayAdmit_sound (quiet high) ax n step phaseStep
      (admit_inCone e h0 env) hadmit).1 dt

end PlanarExpr

end CVLab.PlanarCompose
