import CVLab.MovingBandSeamProfiles

namespace CVLab.CausalColumnSeam.ExteriorCut.MovingBand

def IsHalf (below : Bool) (cut y : Int) : Prop := if below then y < cut else cut < y

instance (below : Bool) (cut y : Int) : Decidable (IsHalf below cut y) :=
  inferInstanceAs (Decidable (if below then y < cut else cut < y))

def clampHalf (band : MovingBand width) (below : Bool) (cut : Int) : MovingBand width :=
  fun y x => if IsHalf below cut y then band y x else false

def forcedHalf (rule : Rule) (band : MovingBand width) (below : Bool) (cut : Int) : Nat → MovingBand width
  | 0 => clampHalf band below cut
  | t+1 => clampHalf ((forcedHalf rule band below cut t).advance rule) below cut

private theorem clamp_read (band : MovingBand width) (below : Bool) (cut y : Int) (x : Nat) :
    (clampHalf band below cut).read x y = if IsHalf below cut y then band.read x y else false := by
  by_cases inside : x < width+1 <;> by_cases half : IsHalf below cut y <;> simp [clampHalf,read,half,inside]

private theorem forced_off (rule : Rule) (band : MovingBand width) (below : Bool) (cut y : Int)
    (t x : Nat) (out : ¬ IsHalf below cut y) : (forcedHalf rule band below cut t).read x y = false := by
  cases t <;> simp only [forcedHalf,clamp_read,if_neg out]

private theorem nearby (below : Bool) (cut y z : Int) (side : IsHalf below cut y)
    (lo : y-1 ≤ z) (hi : z ≤ y+1) : IsHalf below cut z ∨ z = cut := by
  cases below <;> simp only [IsHalf,Bool.false_eq_true,if_false,if_true] at * <;> omega

theorem forcedHalf_eq (rule : Rule) (band : MovingBand width) (below : Bool) (cut : Int)
    (t : Nat) (quiet : ∀ u, u < t → (band.run rule u).QuietRow cut)
    (y : Int) (side : IsHalf below cut y) (x : Nat) :
    (forcedHalf rule band below cut t).read x y = (band.run rule t).read x y := by
  induction t generalizing x y with
  | zero => simp [forcedHalf,clamp_read,side,run]
  | succ t prior =>
    simp only [forcedHalf,clamp_read,if_pos side,run]
    apply advance_read_congr
    intro z lo hi col
    rcases nearby below cut y z side lo hi with inHalf|boundary
    · exact prior (fun u early => quiet u (by omega)) z inHalf col
    · subst z
      rw [forced_off rule band below cut cut t col (by cases below <;> simp [IsHalf]),
        quiet t (by omega) col]

def clippedPair (lo hi : MovingBand width) (cut : Int) : MovingBand width :=
  stitch cut (clampHalf lo true cut) (clampHalf hi false cut)

theorem initial_pair_half (lo hi : MovingBand width) (below : Bool) (cut y : Int)
    (inside : IsHalf below cut y) (x : Nat) :
    (clippedPair lo hi cut).read x y = (if below then lo else hi).read x y := by
  cases below with
  | false =>
    have later : cut < y := inside
    simp [clippedPair,stitch_read,clamp_read,inside,show ¬ y ≤ cut by omega]
  | true =>
    have earlier : y < cut := inside
    simp [clippedPair,stitch_read,clamp_read,inside,show y ≤ cut by omega]

theorem forcedHalf_seed_congr (rule : Rule) (a b : MovingBand width) (below : Bool) (cut : Int)
    (same : ∀ y, IsHalf below cut y → ∀ x, a.read x y = b.read x y) (t : Nat) :
    forcedHalf rule a below cut t = forcedHalf rule b below cut t := by
  induction t with
  | zero =>
    funext y x
    have ea := @clamp_read width a below cut y x.val
    have eb := @clamp_read width b below cut y x.val
    rw [read,dif_pos x.isLt] at ea eb
    rw [forcedHalf,forcedHalf,ea,eb]
    by_cases side : IsHalf below cut y
    · rw [if_pos side,if_pos side,same y side]
    · rw [if_neg side,if_neg side]
  | succ t prior => rw [forcedHalf,forcedHalf,prior]

/-- The two half-traces are prepared independently. Their birth tests are
    precisely the obstruction to realizing them as one permanent quiet band. -/
theorem clippedPair_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (lo hi : MovingBand width) (cut : Int) :
    (clippedPair lo hi cut).PermanentlyQuiet rule cut ↔
      ∀ t, t < separatorHorizon width → ∀ x : Fin (width+1),
        rule false ((forcedHalf rule lo true cut t).contribution (cut-1) x.val +
          (forcedHalf rule hi false cut t).contribution (cut+1) x.val) = false := by
  let joined := clippedPair lo hi cut
  have sameLow (t : Nat) :
      forcedHalf rule joined true cut t = forcedHalf rule lo true cut t :=
    forcedHalf_seed_congr rule _ _ true cut (fun y s x => initial_pair_half lo hi true cut y s x) t
  have sameHigh (t : Nat) :
      forcedHalf rule joined false cut t = forcedHalf rule hi false cut t :=
    forcedHalf_seed_congr rule _ _ false cut (fun y s x => initial_pair_half lo hi false cut y s x) t
  have stepTest (t : Nat) (quiet : ∀ u, u ≤ t → (joined.run rule u).QuietRow cut)
      (x : Fin (width+1)) :
      (joined.run rule (t+1)) cut x =
        rule false ((forcedHalf rule lo true cut t).contribution (cut-1) x.val +
          (forcedHalf rule hi false cut t).contribution (cut+1) x.val) := by
    have close (c : Nat) : (joined.run rule t).read c cut = false := quiet t (Nat.le_refl _) c
    have toLow (c : Nat) : (joined.run rule t).read c (cut-1) =
          (forcedHalf rule lo true cut t).read c (cut-1) := by
      rw [←sameLow]
      exact (forcedHalf_eq rule joined true cut t (fun u l => quiet u (by omega)) (cut-1)
        (by change cut-1 < cut; omega) c).symm
    have toHigh (c : Nat) : (joined.run rule t).read c (cut+1) =
          (forcedHalf rule hi false cut t).read c (cut+1) := by
      rw [←sameHigh]
      exact (forcedHalf_eq rule joined false cut t (fun u l => quiet u (by omega)) (cut+1)
        (by change cut < cut+1; omega) c).symm
    change rule ((joined.run rule t).read (x.val+1) cut)
      (verticalCount ((joined.run rule t).read x.val) cut+
        sideCount ((joined.run rule t).read (x.val+1)) cut+
        verticalCount ((joined.run rule t).read (x.val+2)) cut) = _
    simp only [verticalCount,sideCount,close,toLow,toHigh,contribution,tripleCount,bit,
      Bool.false_eq_true,if_false,Nat.add_zero]
    ac_rfl
  constructor
  · intro quiet t _ x
    have reading := quiet (t+1) x.val
    rw [read,dif_pos x.isLt,stepTest t (fun u _ => quiet u)] at reading
    exact reading
  · intro checks
    apply (quiet_forever_iff_prefix rule supported joined cut).mpr
    intro t fits
    induction t using Nat.strongRecOn with
    | ind t prior =>
      intro x
      cases t with
      | zero =>
        simp [run,joined,clippedPair,stitch_read,clamp_read,IsHalf]
      | succ t =>
        by_cases inside : x < width+1
        · rw [read,dif_pos inside,stepTest t (fun u le => prior u (by omega) (by omega))]
          exact checks t (by omega) ⟨x,inside⟩
        · exact dif_neg inside


theorem forcedHalf_local (rule : Rule) (a b : MovingBand width) (below : Bool) (cut : Int)
    (t : Nat) (y : Int) (x : Nat)
    (same : ∀ z, y-(t : Int) ≤ z → z ≤ y+(t : Int) → IsHalf below cut z →
      ∀ col, a.read col z = b.read col z) :
    (forcedHalf rule a below cut t).read x y = (forcedHalf rule b below cut t).read x y := by
  induction t generalizing y x with
  | zero =>
    simp only [forcedHalf,clamp_read]
    split
    · exact same y (by omega) (by omega) (by assumption) x
    · rfl
  | succ t prior =>
    simp only [forcedHalf,clamp_read]
    split
    · apply advance_read_congr
      intro z lo hi col
      apply prior z col
      intro row a b half c
      exact same row (by omega) (by omega) half c
    · rfl

end CVLab.CausalColumnSeam.ExteriorCut.MovingBand
