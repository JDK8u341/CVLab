import CVLab.PeriodicFrontBand

namespace CVLab.PlanarDimer

open PeriodicColumns (beforeFront frontOfHalfPlane trailStep step_trail)

abbrev Line := Int → Bool

/-- A site is paired when it belongs to an equal adjacent pair. Both
    00 and 11 qualify. A completely alternating line has no such site. -/
def paired (row : Line) (x : Int) : Bool :=
  row (x-1) == row x || row x == row (x+1)

private def tickBit (b p : Bool) : Bool := if p then !b else b

def tick (row : Line) (x : Int) : Bool := tickBit (row x) (paired row x)

def replay (row : Line) : Nat → Line
  | 0 => row
  | t+1 => tick (replay row t)

/-- With a solid leading frontier this is precisely the anti-majority
    rule on the next line. The five visible neighbors cannot trigger B6. -/
private theorem law (front row : Line) (x : Int)
    (l : front (x-1) = true) (c : front x = true) (r : front (x+1) = true) :
    trailStep front row x = tick row x := by
  rw [trailStep,l,c,r,tick,paired]
  cases row (x-1) <;> cases row x <;> cases row (x+1) <;> rfl

/-- Pair membership evolves by Boolean dilation, even though the bits
    themselves need not grow monotonically. -/
theorem spread (row : Line) (x : Int) :
    paired (tick row) x = (paired row (x-1) || paired row x || paired row (x+1)) := by
  simp only [paired,tick,Int.sub_add_cancel,Int.add_sub_cancel]
  cases row (x-1-1) <;> cases row (x-1) <;> cases row x <;> cases row (x+1) <;>
    cases row (x+1+1) <;> rfl

theorem spread_iff (row : Line) (t : Nat) (x : Int) :
    paired (replay row t) x = true ↔
      ∃ z : Int, x-t ≤ z ∧ z ≤ x+t ∧ paired row z = true := by
  induction t generalizing x with
  | zero =>
    simp only [replay,Int.natCast_zero,Int.sub_zero,Int.add_zero]
    exact ⟨fun h => ⟨x,by omega,by omega,h⟩,fun ⟨z,l,r,h⟩ => (show z=x by omega) ▸ h⟩
  | succ t ih =>
    simp only [replay,spread,Bool.or_eq_true,ih]
    constructor
    · rintro ((⟨z,l,r,h⟩|⟨z,l,r,h⟩)|⟨z,l,r,h⟩) <;> exact ⟨z,by omega,by omega,h⟩
    · rintro ⟨z,l,r,h⟩
      by_cases left : z < x
      · exact Or.inl (Or.inl ⟨z,by omega,by omega,h⟩)
      by_cases right : x < z
      · exact Or.inr ⟨z,by omega,by omega,h⟩
      exact Or.inl (Or.inr ⟨z,by omega,by omega,h⟩)

/-- Distance to the nearest paired site, capped at the requested age.
    When d=t, no information outside [x-t,x+t] is required. -/
structure Delay (row : Line) (x : Int) (t d : Nat) : Prop where
  within : d ≤ t
  clear : ∀ z : Int, x-d < z → z < x+d → paired row z = false
  hit : d < t → paired row (x-d) = true ∨ paired row (x+d) = true

def jump (bit : Bool) (t d : Nat) : Bool :=
  if (t-d)%2 = 0 then bit else !bit

theorem Delay.active {row : Line} {x : Int} {t d : Nat} (a : Delay row x t d)
    (i : Nat) (lt : i < t) : paired (replay row i) x = true ↔ d ≤ i := by
  rw [spread_iff]
  constructor
  · rintro ⟨z,l,r,h⟩
    by_cases small : i < d
    · rw [a.clear z (by omega) (by omega)] at h
      contradiction
    omega
  · intro le
    rcases a.hit (by omega) with h | h
    · exact ⟨x-d,by omega,by omega,h⟩
    · exact ⟨x+d,by omega,by omega,h⟩

theorem Delay.value {row : Line} {x : Int} {t d : Nat} (a : Delay row x t d)
    (i : Nat) (le : i ≤ t) : replay row i x = jump (row x) i d := by
  induction i with
  | zero => simp [replay,jump]
  | succ i ih =>
    rw [replay,tick,tickBit]
    simp only [a.active i (by omega),ih (by omega),jump]
    split <;> split <;> split <;> first | omega | simp_all

/-- The physical statement first with a globally empty exterior. There is
    no assumption on any row strictly behind the leading one. -/
theorem physical (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (initial : Config) (origin : Int) (empty : ∀ site, site.2 < origin → initial site = false)
    (x : Int) (t : Nat)
    (solid : ∀ z : Int, x-t ≤ z → z ≤ x+t → initial (z,origin) = true) :
    evolve rule t initial (x,origin-t+1) =
      replay (fun z => initial (z,origin+1)) t x := by
  have quiet : rule false 0 = false := by rcases supported with rfl|rfl <;> rfl
  induction t generalizing x with
  | zero => simp [evolve,replay]
  | succ t ih =>
    let f : Line := fun z => evolve rule t initial (z,origin-t)
    let b : Line := fun z => evolve rule t initial (z,origin-t+1)
    let q : Line := replay (fun z => initial (z,origin+1)) t
    have alive (z : Int) (lo : x-1 ≤ z) (hi : z ≤ x+1) : f z = true :=
      (frontOfHalfPlane rule supported origin initial empty t z).mpr
        (fun i l r => solid i (by omega) (by omega))
    have back (z : Int) (lo : x-1 ≤ z) (hi : z ≤ x+1) : b z = q z :=
      ih z fun i l r => solid i (by omega) (by omega)
    have air (z : Int) : evolve rule t initial (z,origin-t-1) = false :=
      beforeFront rule quiet origin initial empty t _ (by change origin-t-1 < origin-t; omega)
    rw [show origin-((t+1 : Nat) : Int)+1 = origin-t by omega,evolve,step_trail rule supported _ _ _ air,
      replay]
    change trailStep f b x = tick q x
    rw [law _ _ _ (alive _ (by omega) (by omega)) (alive _ (by omega) (by omega))
      (alive _ (by omega) (by omega))]
    simp only [tick,paired,back (x-1) (by omega) (by omega),back x (by omega) (by omega),
      back (x+1) (by omega) (by omega)]

/-- Only the finite part of the exterior lying in this output's backward
    cone has to be blank. Both the next row and every deeper row are free. -/
theorem jump_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (initial : Config) (origin x : Int) (t d : Nat)
    (empty : ∀ i j : Int, x-t ≤ i → i ≤ x+t → origin+1-2*t ≤ j → j < origin →
      initial (i,j) = false)
    (solid : ∀ z : Int, x-t ≤ z → z ≤ x+t → initial (z,origin) = true)
    (near : Delay (fun z => initial (z,origin+1)) x t d) :
    evolve rule t initial (x,origin-t+1) = jump (initial (x,origin+1)) t d := by
  let half : Config := fun p => if p.2 < origin then false else initial p
  have same : agreeWithin t (x,origin-t+1) initial half := by
    rintro ⟨i,j⟩ close
    change initial (i,j) = if j < origin then false else initial (i,j)
    split
    · exact empty i j (by omega) (by omega) (by omega) (by omega)
    · rfl
  have vac (site : Point) (lo : site.2 < origin) : half site = false := if_pos lo
  have line (z : Int) (lo : x-t ≤ z) (hi : z ≤ x+t) : half (z,origin) = true :=
    (if_neg (by omega : ¬ origin < origin)).trans (solid z lo hi)
  rw [evolve_local rule t same,physical rule supported half origin vac x t line]
  have row : (fun z => half (z,origin+1)) = (fun z => initial (z,origin+1)) := by
    funext z
    exact if_neg (by omega : ¬ origin+1 < origin)
  rw [row]
  exact near.value t (by omega)

/-- A local witness to sharpness. Start with an alternating line and
    change only the rightmost bit in the cone. -/
def striped (z : Int) : Bool := decide (z%2 = 0)

private theorem stripe_clear (z : Int) : paired striped z = false := by
  unfold paired striped
  have next : (z+1)%2 = 0 ↔ ¬ z%2 = 0 := by omega
  have prev : (z-1)%2 = 0 ↔ ¬ z%2 = 0 := by omega
  by_cases atZ : z%2 = 0 <;> simp [atZ,next,prev]

def puncture (t : Nat) (z : Int) : Bool :=
  if z = (t : Int)+1 then !striped z else striped z

theorem right_endpoint (t : Nat) :
    replay striped (t+1) 0 = true ∧ replay (puncture t) (t+1) 0 = false ∧
      ∀ z : Int, z ≠ (t : Int)+1 → striped z = puncture t z := by
  have quiet : Delay striped 0 (t+1) (t+1) :=
    ⟨by omega,fun z _ _ => stripe_clear z,fun h => False.elim (by omega)⟩
  have wake : Delay (puncture t) 0 (t+1) t := by
    refine ⟨by omega,?_,?_⟩
    · intro z lo hi
      rw [paired,puncture,puncture,puncture,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
      exact stripe_clear z
    · intro _
      right
      rw [Int.zero_add,paired]
      have h : puncture t (t : Int) = puncture t ((t : Int)+1) := by
        simp only [puncture,if_neg (by omega : (t : Int) ≠ t+1),if_true,striped]
        apply Bool.eq_iff_iff.mpr
        simp
        omega
      simp [h]
  rw [quiet.value _ (by omega),wake.value _ (by omega)]
  refine ⟨by simp [jump,striped],?_,fun z h => by simp [puncture,h]⟩
  simp [jump,striped,puncture,show (0 : Int) ≠ t+1 by omega]
  omega

end CVLab.PlanarDimer
