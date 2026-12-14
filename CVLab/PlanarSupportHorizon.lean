import CVLab.PlanarSupportGate
import CVLab.PlanarIndexFlight
import CVLab.PlanarResidual

namespace CVLab.PlanarSchedule

open PlanarSupport PlanarIndex PlanarResidual

/-! ### Signed directional support bounds and certified safe-jump horizons

Lifts `PlanarSupport.bound` from the canonical octant `0 ≤ p ≤ q` to every
signed integer normal `(u, v) ∈ ℤ²`, giving an exact closed-form safe-jump
horizon between any two arbitrary (possibly chaotic or infinite) 2D
configurations in Life and HighLife.
-/

def dirP (u v : Int) : Int := min (u.natAbs : Int) (v.natAbs : Int)
def dirQ (u v : Int) : Int := max (u.natAbs : Int) (v.natAbs : Int)
def dirBudget (u v : Int) (t : Nat) : Int := budget (dirP u v) (dirQ u v) t

def SignedAbove (u v a : Int) (X : Config) : Prop :=
  ∀ p, X p = true → a ≤ u*p.1 + v*p.2

def SignedBelow (u v a : Int) (X : Config) : Prop :=
  ∀ p, X p = true → u*p.1 + v*p.2 ≤ a

theorem dirP_nonneg (u v : Int) : 0 ≤ dirP u v := by
  unfold dirP; omega

theorem dirP_le_dirQ (u v : Int) : dirP u v ≤ dirQ u v := by
  unfold dirP dirQ; omega

theorem dirP_neg (u v : Int) : dirP (-u) (-v) = dirP u v := by
  simp [dirP]

theorem dirQ_neg (u v : Int) : dirQ (-u) (-v) = dirQ u v := by
  simp [dirQ]

theorem dirBudget_neg (u v : Int) (t : Nat) : dirBudget (-u) (-v) t = dirBudget u v t := by
  simp [dirBudget,dirP_neg,dirQ_neg]

theorem dirP_add_dirQ (u v : Int) : dirP u v + dirQ u v = (u.natAbs : Int) + (v.natAbs : Int) := by
  unfold dirP dirQ; omega

theorem one_le_two {p q : Int} (pos : 0 ≤ p) (ord : p ≤ q) : one p q ≤ two p q := by
  unfold two; unfold one; omega

theorem one_nonneg {p q : Int} (pos : 0 ≤ p) (ord : p ≤ q) : 0 ≤ one p q := by
  unfold one; omega

theorem two_pos {p q : Int} (pos : 0 ≤ p) (ord : p ≤ q) (nz : 0 < q) : 0 < two p q := by
  unfold two; unfold one; omega

theorem budget_mono {p q : Int} (pos : 0 ≤ p) (ord : p ≤ q) {t₁ t₂ : Nat} (le : t₁ ≤ t₂) :
    budget p q t₁ ≤ budget p q t₂ := by
  have stepMono (t : Nat) : budget p q t ≤ budget p q (t+1) := by
    have h1 := one_nonneg pos ord
    have h2 := one_le_two pos ord
    unfold budget
    by_cases even : t % 2 = 0
    · have d1 : (t+1)/2 = t/2 := by omega
      have m1 : (t+1)%2 = 1 := by omega
      rw [even,d1,m1]
      simp only [Int.natCast_zero,Int.zero_mul,Int.add_zero,Int.natCast_one,Int.one_mul]
      omega
    · have m0 : t % 2 = 1 := by omega
      have d1 : (t+1)/2 = t/2 + 1 := by omega
      have m1 : (t+1)%2 = 0 := by omega
      rw [m0,d1,m1]
      simp only [Int.natCast_zero,Int.zero_mul,Int.add_zero,Int.natCast_one,Int.one_mul,
        Int.natCast_add,Int.add_mul]
      omega
  induction le with
  | refl => exact Int.le_refl _
  | step _ ih => exact Int.le_trans ih (stepMono _)

theorem dirBudget_mono (u v : Int) {t₁ t₂ : Nat} (le : t₁ ≤ t₂) :
    dirBudget u v t₁ ≤ dirBudget u v t₂ :=
  budget_mono (dirP_nonneg u v) (dirP_le_dirQ u v) le

/-- Explicit coordinate frame aligning `(u, v)` with `(dirP u v, dirQ u v)`. -/
def dirFrame (u v : Int) : Frame :=
  if (u.natAbs : Int) ≤ (v.natAbs : Int) then
    ⟨false, decide (u < 0), decide (v < 0)⟩
  else
    ⟨true, decide (v < 0), decide (u < 0)⟩

private theorem abs_mul_sign (u x : Int) :
    (u.natAbs : Int) * (if decide (u < 0) then -x else x) = u * x := by
  by_cases h : u < 0
  · have ha : (u.natAbs : Int) = -u := by omega
    simp [h,ha,Int.neg_mul,Int.mul_neg]
  · have ha : (u.natAbs : Int) = u := by omega
    simp [h,ha]

theorem dirFrame_potential (u v x y : Int) :
    dirP u v * ((dirFrame u v).read (x,y)).1 + dirQ u v * ((dirFrame u v).read (x,y)).2 =
      u * x + v * y := by
  unfold dirFrame dirP dirQ
  by_cases le : (u.natAbs : Int) ≤ (v.natAbs : Int)
  · have hmin : min (u.natAbs : Int) (v.natAbs : Int) = (u.natAbs : Int) := by omega
    have hmax : max (u.natAbs : Int) (v.natAbs : Int) = (v.natAbs : Int) := by omega
    simp only [le,ite_true,Frame.read,Bool.false_eq_true,ite_false,hmin,hmax]
    rw [abs_mul_sign u x,abs_mul_sign v y]
  · have hmin : min (u.natAbs : Int) (v.natAbs : Int) = (v.natAbs : Int) := by omega
    have hmax : max (u.natAbs : Int) (v.natAbs : Int) = (u.natAbs : Int) := by omega
    simp only [le,ite_false,Frame.read,ite_true,hmin,hmax]
    rw [abs_mul_sign v y,abs_mul_sign u x,Int.add_comm]

theorem signed_above_bound (r : Rule) (supported : r = life ∨ r = highLife)
    (u v a : Int) (X : Config) (h : SignedAbove u v a X) (t : Nat) :
    SignedAbove u v (a - dirBudget u v t) (evolve r t X) := by
  let f := dirFrame u v
  have rotated : Above (dirP u v) (dirQ u v) a (X ∘ f.place) := by
    intro x y lit
    have hp := h (f.place (x,y)) lit
    have eq := dirFrame_potential u v (f.place (x,y)).1 (f.place (x,y)).2
    have rd : f.read (f.place (x,y)) = (x,y) := Frame.read_place f (x,y)
    change dirP u v * (f.read (f.place (x,y))).1 + dirQ u v * (f.read (f.place (x,y))).2 = _ at eq
    rw [rd] at eq
    simp only [Prod.fst,Prod.snd] at eq
    omega
  have moved := bound r supported (dirP u v) (dirQ u v) (dirP_nonneg u v) (dirP_le_dirQ u v)
    a (X ∘ f.place) rotated t
  intro p lit
  have reind : evolve r t (X ∘ f.place) (f.read p) = true := by
    rw [evolve_reindex r f.place f.place_add f.moore,Function.comp_apply,Frame.place_read]
    exact lit
  have hb := moved (f.read p).1 (f.read p).2 reind
  have eq := dirFrame_potential u v p.1 p.2
  change dirP u v * (f.read p).1 + dirQ u v * (f.read p).2 = u * p.1 + v * p.2 at eq
  change a - budget (dirP u v) (dirQ u v) t ≤ u * p.1 + v * p.2
  omega

theorem signed_below_bound (r : Rule) (supported : r = life ∨ r = highLife)
    (u v a : Int) (X : Config) (h : SignedBelow u v a X) (t : Nat) :
    SignedBelow u v (a + dirBudget u v t) (evolve r t X) := by
  have above : SignedAbove (-u) (-v) (-a) X := by
    intro p lit
    have hp := h p lit
    simp only [Int.neg_mul]
    omega
  have moved := signed_above_bound r supported (-u) (-v) (-a) X above t
  rw [dirBudget_neg] at moved
  intro p lit
  have hp := moved p lit
  simp only [Int.neg_mul] at hp
  omega

private theorem mul_le_two_abs (u d : Int) (lo : -2 ≤ d) (hi : d ≤ 2) :
    u * d ≤ 2 * (u.natAbs : Int) := by
  by_cases hu : u < 0
  · have ha : (u.natAbs : Int) = -u := by omega
    have h2 : (-u) * (-d) ≤ (-u) * 2 :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [Int.neg_mul,Int.mul_neg,Int.neg_neg] at h2
    omega
  · have ha : (u.natAbs : Int) = u := by omega
    have h2 : u * d ≤ u * 2 :=
      Int.mul_le_mul_of_nonneg_left hi (by omega)
    omega

theorem directional_apart {u v a b : Int} {X Y : Config}
    (hX : SignedBelow u v a X) (hY : SignedAbove u v b Y)
    (wide : 2 * (dirP u v + dirQ u v) < b - a) : Apart X Y := by
  intro p q hp hq near
  have hx := hX p hp
  have hy := hY q hq
  have boundX := mul_le_two_abs u (q.1 - p.1) (by omega) (by omega)
  have boundY := mul_le_two_abs v (q.2 - p.2) (by omega) (by omega)
  have diffEq : (u*q.1 + v*q.2) - (u*p.1 + v*p.2) = u*(q.1 - p.1) + v*(q.2 - p.2) := by
    rw [Int.mul_sub,Int.mul_sub]; omega
  have sumAbs := dirP_add_dirQ u v
  omega

/-- Directional safe-horizon decoupling theorem for arbitrary 2D configurations. -/
theorem directional_safe_horizon (r : Rule) (supported : r = life ∨ r = highLife)
    (u v a b : Int) (X Y : Config)
    (hX : SignedBelow u v a X) (hY : SignedAbove u v b Y)
    (T : Nat) (safe : ∀ t < T, 2 * dirBudget u v t + 2 * (dirP u v + dirQ u v) < b - a) :
    (∀ t < T, Apart (evolve r t X) (evolve r t Y)) ∧
      evolve r T (merge X Y) = merge (evolve r T X) (evolve r T Y) := by
  have quiet : r false 0 = false := by rcases supported with rfl | rfl <;> rfl
  have apartAll : ∀ t < T, Apart (evolve r t X) (evolve r t Y) := by
    intro t lt
    exact directional_apart
      (signed_below_bound r supported u v a X hX t)
      (signed_above_bound r supported u v b Y hY t)
      (by have hs := safe t lt; omega)
  exact ⟨apartAll,merge_evolve r quiet X Y T apartAll⟩

/-- Exact closed-form maximum horizon T satisfying
    `∀ t < T, 2 * dirBudget u v t + 2 * (dirP u v + dirQ u v) < gap`. -/
def dirSafeHorizon (u v gap : Int) : Nat :=
  let p := dirP u v
  let q := dirQ u v
  let rem := gap - 2 * (p + q) - 1
  if q ≤ 0 ∨ rem < 0 then 0
  else
    let half := rem / 2
    let d := two p q
    let k := (half / d).toNat
    let leftover := half % d
    if one p q ≤ leftover then 2 * k + 2 else 2 * k + 1

theorem dirSafeHorizon_spec (u v gap : Int) (t : Nat) :
    t < dirSafeHorizon u v gap ↔
      0 < dirQ u v ∧ 2 * dirBudget u v t + 2 * (dirP u v + dirQ u v) < gap := by
  let p := dirP u v
  let q := dirQ u v
  have hp : 0 ≤ p := dirP_nonneg u v
  have hord : p ≤ q := dirP_le_dirQ u v
  have h1 : 0 ≤ one p q := one_nonneg hp hord
  have h12 : one p q ≤ two p q := one_le_two hp hord
  let rem := gap - 2 * (p + q) - 1
  unfold dirSafeHorizon
  change t < (if q ≤ 0 ∨ rem < 0 then 0 else
    let half := rem / 2
    let d := two p q
    let k := (half / d).toNat
    let leftover := half % d
    if one p q ≤ leftover then 2 * k + 2 else 2 * k + 1) ↔
    0 < q ∧ 2 * budget p q t + 2 * (p + q) < gap
  by_cases bad : q ≤ 0 ∨ rem < 0
  · rw [if_pos bad]
    constructor
    · intro h; omega
    · rintro ⟨hq,hg⟩
      have h0 : 0 ≤ budget p q t := by
        have := budget_mono hp hord (Nat.zero_le t)
        simpa [budget] using this
      rcases bad with hq0 | hr0 <;> omega
  · rw [if_neg bad]
    dsimp only
    have hq : 0 < q := by omega
    have hrem : 0 ≤ rem := by omega
    have hd : 0 < two p q := two_pos hp hord hq
    let half := rem / 2
    have hhalf : 0 ≤ half := Int.ediv_nonneg hrem (by decide)
    have hdiv : 0 ≤ half / two p q := Int.ediv_nonneg hhalf (by omega)
    let k := (half / two p q).toNat
    have hkCast : (k : Int) = half / two p q := Int.toNat_of_nonneg hdiv
    have hdm : two p q * (k : Int) + half % two p q = half := by
      rw [hkCast]
      exact Int.ediv_add_emod half (two p q)
    have hmod_lo : 0 ≤ half % two p q := Int.emod_nonneg half (by omega)
    have hmod_hi : half % two p q < two p q := Int.emod_lt_of_pos half hd
    have hbudget_iff : 2 * budget p q t + 2 * (p + q) < gap ↔ budget p q t ≤ half := by
      omega
    rw [hbudget_iff]
    change t < (if one p q ≤ half % two p q then 2 * k + 2 else 2 * k + 1) ↔
      0 < q ∧ budget p q t ≤ half
    constructor
    · intro hlt
      refine ⟨hq,?_⟩
      by_cases hleft : one p q ≤ half % two p q
      · rw [if_pos hleft] at hlt
        have hle : budget p q t ≤ budget p q (2*k + 1) := budget_mono hp hord (by omega)
        have eval : budget p q (2*k + 1) = (k : Int) * two p q + one p q := by
          unfold budget
          rw [show (2*k + 1) / 2 = k by omega,show (2*k + 1) % 2 = 1 by omega]
          simp
        rw [Int.mul_comm] at hdm
        omega
      · rw [if_neg hleft] at hlt
        have hle : budget p q t ≤ budget p q (2*k) := budget_mono hp hord (by omega)
        have eval : budget p q (2*k) = (k : Int) * two p q := by
          unfold budget
          rw [show (2*k) / 2 = k by omega,show (2*k) % 2 = 0 by omega]
          simp
        rw [Int.mul_comm] at hdm
        omega
    · rintro ⟨_,hb⟩
      by_cases hleft : one p q ≤ half % two p q
      · rw [if_pos hleft]
        apply Nat.lt_of_not_ge
        intro hge
        have hle : budget p q (2*k + 2) ≤ budget p q t := budget_mono hp hord hge
        have eval : budget p q (2*k + 2) = ((k : Int) + 1) * two p q := by
          unfold budget
          rw [show (2*k + 2) / 2 = k + 1 by omega,show (2*k + 2) % 2 = 0 by omega]
          simp [Int.natCast_add]
        rw [Int.add_mul,Int.one_mul] at eval
        rw [Int.mul_comm] at hdm
        omega
      · rw [if_neg hleft]
        apply Nat.lt_of_not_ge
        intro hge
        have hle : budget p q (2*k + 1) ≤ budget p q t := budget_mono hp hord hge
        have eval : budget p q (2*k + 1) = (k : Int) * two p q + one p q := by
          unfold budget
          rw [show (2*k + 1) / 2 = k by omega,show (2*k + 1) % 2 = 1 by omega]
          simp
        rw [Int.mul_comm] at hdm
        omega

/-- Sixteen canonical signed separating normals: axes, diagonals, and knight slopes. -/
def canonicalNormals : List Point :=
  [(1,0),(-1,0),(0,1),(0,-1),
   (1,1),(-1,-1),(1,-1),(-1,1),
   (1,2),(-1,-2),(2,1),(-2,-1),
   (1,-2),(-1,2),(2,-1),(-2,1)]

def maskConfig (s : Mask) : Config := fun p => s.contains p

def maxPotList (u v : Int) : List Point → Option Int
  | [] => none
  | p :: rest =>
    let val := u*p.1 + v*p.2
    match maxPotList u v rest with
    | none => some val
    | some m => some (max val m)

def minPotList (u v : Int) : List Point → Option Int
  | [] => none
  | p :: rest =>
    let val := u*p.1 + v*p.2
    match minPotList u v rest with
    | none => some val
    | some m => some (min val m)

theorem maxPotList_sound (u v : Int) (ps : List Point) (a : Int)
    (eq : maxPotList u v ps = some a) : ∀ p ∈ ps, u*p.1 + v*p.2 ≤ a := by
  induction ps generalizing a with
  | nil => simp [maxPotList] at eq
  | cons hd tl ih =>
    simp only [maxPotList] at eq
    cases h : maxPotList u v tl with
    | none =>
      rw [h] at eq
      injection eq with ha
      subst ha
      intro p hp
      rcases List.mem_cons.mp hp with rfl | htl
      · exact Int.le_refl _
      · exfalso
        cases tl with
        | nil => simp at htl
        | cons _ _ =>
          simp only [maxPotList] at h
          split at h <;> contradiction
    | some m =>
      rw [h] at eq
      injection eq with ha
      subst ha
      intro p hp
      rcases List.mem_cons.mp hp with rfl | htl
      · omega
      · have hm := ih m h p htl
        omega

theorem minPotList_sound (u v : Int) (ps : List Point) (b : Int)
    (eq : minPotList u v ps = some b) : ∀ p ∈ ps, b ≤ u*p.1 + v*p.2 := by
  induction ps generalizing b with
  | nil => simp [minPotList] at eq
  | cons hd tl ih =>
    simp only [minPotList] at eq
    cases h : minPotList u v tl with
    | none =>
      rw [h] at eq
      injection eq with hb
      subst hb
      intro p hp
      rcases List.mem_cons.mp hp with rfl | htl
      · exact Int.le_refl _
      · exfalso
        cases tl with
        | nil => simp at htl
        | cons _ _ =>
          simp only [minPotList] at h
          split at h <;> contradiction
    | some m =>
      rw [h] at eq
      injection eq with hb
      subst hb
      intro p hp
      rcases List.mem_cons.mp hp with rfl | htl
      · omega
      · have hm := ih m h p htl
        omega

/-- Safe jump horizon certified along a single signed normal `(u, v)`. -/
def maskDirHorizon (u v : Int) (A B : Mask) : Nat :=
  match maxPotList u v A.toList, minPotList u v B.toList with
  | some a, some b => dirSafeHorizon u v (b - a)
  | _, _ => 0

theorem maskDirHorizon_sound (r : Rule) (supported : r = life ∨ r = highLife)
    (u v : Int) (A B : Mask) (t : Nat) (le : t ≤ maskDirHorizon u v A B) :
    (∀ s < t, Apart (evolve r s (maskConfig A)) (evolve r s (maskConfig B))) ∧
      evolve r t (merge (maskConfig A) (maskConfig B)) =
        merge (evolve r t (maskConfig A)) (evolve r t (maskConfig B)) := by
  unfold maskDirHorizon at le
  cases hA : maxPotList u v A.toList with
  | none =>
    simp [hA] at le
    subst le
    exact ⟨fun _ h => False.elim (by omega),rfl⟩
  | some a =>
    cases hB : minPotList u v B.toList with
    | none =>
      simp [hA,hB] at le
      subst le
      exact ⟨fun _ h => False.elim (by omega),rfl⟩
    | some b =>
      simp only [hA,hB] at le
      have sA : SignedBelow u v a (maskConfig A) := by
        intro p hp
        exact maxPotList_sound u v A.toList a hA p (Std.TreeSet.mem_toList.mpr hp)
      have sB : SignedAbove u v b (maskConfig B) := by
        intro p hp
        exact minPotList_sound u v B.toList b hB p (Std.TreeSet.mem_toList.mpr hp)
      exact directional_safe_horizon r supported u v a b (maskConfig A) (maskConfig B) sA sB t
        fun s hs => ((dirSafeHorizon_spec u v (b - a) s).mp (by omega)).2

/-- Take the largest safe jump horizon certified across all 16 canonical
    directions (axes, diagonals, and knight slopes). -/
def maskSafeJump (A B : Mask) : Nat :=
  canonicalNormals.foldl (fun best d => max best (maskDirHorizon d.1 d.2 A B)) 0

theorem maskSafeJump_sound (r : Rule) (supported : r = life ∨ r = highLife)
    (A B : Mask) (t : Nat) (le : t ≤ maskSafeJump A B) :
    (∀ s < t, Apart (evolve r s (maskConfig A)) (evolve r s (maskConfig B))) ∧
      evolve r t (merge (maskConfig A) (maskConfig B)) =
        merge (evolve r t (maskConfig A)) (evolve r t (maskConfig B)) := by
  have foldMem : ∀ (ns : List Point) (acc : Nat),
      t ≤ ns.foldl (fun best d => max best (maskDirHorizon d.1 d.2 A B)) acc →
      t ≤ acc ∨ ∃ d ∈ ns, t ≤ maskDirHorizon d.1 d.2 A B := by
    intro ns
    induction ns with
    | nil => intro acc h; exact Or.inl h
    | cons d rest ih =>
      intro acc h
      rcases ih (max acc (maskDirHorizon d.1 d.2 A B)) h with h1 | ⟨d',hd',h2⟩
      · by_cases hle : acc ≤ maskDirHorizon d.1 d.2 A B
        · have hmax : max acc (maskDirHorizon d.1 d.2 A B) = maskDirHorizon d.1 d.2 A B := by omega
          rw [hmax] at h1
          exact Or.inr ⟨d,List.mem_cons_self,h1⟩
        · have hmax : max acc (maskDirHorizon d.1 d.2 A B) = acc := by omega
          rw [hmax] at h1
          exact Or.inl h1
      · exact Or.inr ⟨d',List.mem_cons_of_mem _ hd',h2⟩
  rcases foldMem canonicalNormals 0 le with h0 | ⟨d,_,hd⟩
  · have ht : t = 0 := by omega
    subst ht
    exact ⟨fun _ h => False.elim (by omega),rfl⟩
  · exact maskDirHorizon_sound r supported d.1 d.2 A B t hd

/-- Quantitative advantage over the naive Chebyshev light cone:
    for two points separated by (d, d) (Chebyshev distance d, naive safe
    horizon (d - 1) / 2), diagonal directional support certifies 2*d - 5
    ticks — asymptotically 4× longer. -/
theorem diagonal_beats_chebyshev (d : Nat) (wide : 4 ≤ d) :
    dirSafeHorizon 1 1 (2*(d : Int)) = 2*d - 5 ∧
      dirSafeHorizon 1 0 (d : Int) = (d - 1) / 2 := by
  have hdiag : dirP 1 1 = 1 ∧ dirQ 1 1 = 1 ∧ one 1 1 = 1 ∧ two 1 1 = 1 := by decide
  have horth : dirP 1 0 = 0 ∧ dirQ 1 0 = 1 ∧ one 0 1 = 1 ∧ two 0 1 = 2 := by decide
  constructor
  · unfold dirSafeHorizon
    dsimp only
    rw [hdiag.1,hdiag.2.1,hdiag.2.2.1,hdiag.2.2.2]
    have hnot : ¬ ((1 : Int) ≤ 0 ∨ 2*(d : Int) - 2*(1+1) - 1 < 0) := by omega
    rw [if_neg hnot]
    have hmod : (2*(d : Int) - 2*(1+1) - 1) / 2 % 1 = 0 := by omega
    rw [hmod]
    simp only [show ¬ (1 : Int) ≤ 0 by decide,ite_false]
    omega
  · unfold dirSafeHorizon
    dsimp only
    rw [horth.1,horth.2.1,horth.2.2.1,horth.2.2.2]
    have hnot : ¬ ((1 : Int) ≤ 0 ∨ (d : Int) - 2*(0+1) - 1 < 0) := by omega
    rw [if_neg hnot]
    split <;> omega

end CVLab.PlanarSchedule
