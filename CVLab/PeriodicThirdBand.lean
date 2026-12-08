import CVLab.PeriodicTrailRuns

namespace CVLab.PeriodicColumns

/-- The third moving row updates at the previous second row's height.
All eight neighbors can occur in the three stored rows. -/
def innerCount (front trail inner : Int → Bool) (x : Int) : Nat :=
  bit (front (x-1)) + bit (front x) + bit (front (x+1)) +
  bit (trail (x-1)) + bit (trail (x+1)) +
  bit (inner (x-1)) + bit (inner x) + bit (inner (x+1))

def innerStep (rule : Rule) (front trail inner : Int → Bool) (x : Int) : Bool :=
  rule (trail x) (innerCount front trail inner x)

theorem innerStep_planar (rule : Rule) (config : Config) (height x : Int) :
    innerStep rule (fun z => config (z,height-1)) (fun z => config (z,height))
      (fun z => config (z,height+1)) x = step rule config (x,height) := by
  unfold innerStep step
  congr 1
  unfold neighborCount
  rw [← List.countP_eq_length_filter]
  simp only [innerCount,moore,add,Prod.fst,Prod.snd,List.countP_cons,List.countP_nil,
    Int.add_zero,Int.add_neg_eq_sub,bit]
  omega

theorem innerStep_diff (front trail inner : Int → Bool) (x : Int) :
    innerStep life front trail inner x ≠ innerStep highLife front trail inner x ↔
      trail x = false ∧ innerCount front trail inner x = 6 := by
  unfold innerStep
  cases center : trail x
  · by_cases six : innerCount front trail inner x = 6
    · simp [life,highLife,six]
    · simp [life,highLife,beq_eq_false_iff_ne.mpr six,six]
  · simp [life,highLife]

abbrev InnerRows := MovingRows × (Int → Bool)

def innerTick (rule : Rule) (band : InnerRows) : InnerRows :=
  (movingTick band.1,innerStep rule band.1.1 band.1.2 band.2)

def innerReplay (rule : Rule) (row : Int → Bool) (t : Nat) : InnerRows :=
  iterate (innerTick rule) t (movingSeed row,fun _ => false)

theorem innerReplay_pair (rule : Rule) (row : Int → Bool) (t : Nat) :
    (innerReplay rule row t).1 = movingReplay row t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change movingTick (innerReplay rule row t).1 = movingTick (movingReplay row t)
    rw [ih]

theorem innerReplay_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int → Bool) (origin : Int) (t : Nat) (x : Int) :
    (innerReplay rule row t).2 x = evolve rule t (rowSeed origin row) (x,origin-t+2) := by
  induction t generalizing x with
  | zero =>
    have different : origin+2 ≠ origin := by omega
    simp [innerReplay,iterate,evolve,rowSeed,beq_eq_false_iff_ne.mpr different]
  | succ t ih =>
    change innerStep rule (innerReplay rule row t).1.1 (innerReplay rule row t).1.2
      (innerReplay rule row t).2 x = _
    rw [innerReplay_pair, funext (moving_front_seed rule supported row origin t),
      funext (moving_trail_seed rule supported row origin t),funext ih]
    have edge : origin-((t+1 : Nat) : Int)+2 = origin-t+1 := by omega
    rw [edge,evolve,← innerStep_planar]
    rw [show origin-(t : Int)+1-1 = origin-t by omega,
      show origin-(t : Int)+1+1 = origin-t+2 by omega]

theorem innerReplay_above (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int → Bool) (origin : Int) (t : Nat) (x : Int) :
    (innerReplay rule row t).2 x = evolve rule t (rowSeed origin row) (x,origin+t-2) := by
  rw [rowSeed_evolve_reflect rule origin _ t (x,origin+t-2)]
  change _ = evolve rule t (rowSeed (-origin) _) (x,-(origin+(t : Int)-2))
  rw [show -(origin+(t : Int)-2) = -origin-(t : Int)+2 by omega]
  exact innerReplay_exact rule supported row (-origin) t x

theorem inner_full (rule : Rule) (supported : rule = life ∨ rule = highLife) (t : Nat) :
    innerReplay rule (fun _ => true) t =
      ((fun _ => true,fun _ => t%2 == 1),fun _ => t%2 == 1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change innerTick rule (innerReplay rule (fun _ => true) t) = _
    rw [ih]
    by_cases odd : t%2 = 1
    · have even : (t+1)%2 = 0 := by omega
      rcases supported with rfl | rfl <;>
        simp only [odd,even] <;> rfl
    · have even : t%2 = 0 := by omega
      have next : (t+1)%2 = 1 := by omega
      rcases supported with rfl | rfl <;>
        simp only [even,next] <;> rfl

private theorem innerStep_blank (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (front inner : Int → Bool) (x : Int)
    (fL : front (x-1) = false) (f0 : front x = false) (fR : front (x+1) = false)
    (i0 : inner x = false) :
    innerStep rule front (fun _ => false) inner x = false := by
  rcases supported with rfl | rfl <;>
    simp only [innerStep,innerCount,fL,f0,fR,i0] <;>
    cases inner (x-1) <;> cases inner (x+1) <;> decide

theorem inner_first (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int → Bool) :
    innerReplay rule row 1 = ((rowErode row,rowErode row),rowErode row) := by
  change ((rowErode row,trailStep row (fun _ => false)),
    innerStep rule row (fun _ => false) (fun _ => false)) = _
  rw [blankBack_trailStep]
  refine Prod.ext rfl (funext fun x => ?_)
  rcases supported with rfl | rfl <;>
    simp only [innerStep,innerCount,rowErode] <;>
    cases row (x-1) <;> cases row x <;> cases row (x+1) <;> decide

/-- An initial hole stays empty on the third moving row as well. Once
the outer two rows have cleared its neighbors, only two inner neighbors
can contribute to a possible birth. -/
theorem inner_dead (rule : Rule) (supported : rule = life ∨ rule = highLife) (row : Int → Bool)
    (z : Int) (hole : row z = false) (t : Nat) :
    (innerReplay rule row t).2 z = false := by
  induction t with
  | zero => rfl
  | succ t ih =>
    cases t with
    | zero => simp [inner_first rule supported,rowErode,hole]
    | succ t =>
      let front := (movingReplay row (t+1)).1
      let trail := (movingReplay row (t+1)).2
      let inner := (innerReplay rule row (t+1)).2
      obtain ⟨fL,bL⟩ := moving_near_dead row z hole t (z-1) (by omega) (by omega)
      obtain ⟨f0,b0⟩ := moving_near_dead row z hole t z (by omega) (by omega)
      obtain ⟨fR,bR⟩ := moving_near_dead row z hole t (z+1) (by omega) (by omega)
      change innerStep rule (innerReplay rule row (t+1)).1.1 (innerReplay rule row (t+1)).1.2 inner z = false
      rw [innerReplay_pair]
      have same :
          innerStep rule front trail inner z = innerStep rule front (fun _ => false) inner z := by
        simp only [innerStep,innerCount,trail,bL,b0,bR]
      rw [same]
      exact innerStep_blank rule supported front inner z fL f0 fR ih

/-- A live run bounded by two holes can be evaluated in isolation on the
third line, with no assumptions on the rest of its seed row. -/
theorem inner_isolate (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int → Bool) (a b : Int)
    (live : ∀ x, a ≤ x → x ≤ b → row x = true)
    (left : row (a-1) = false) (right : row (b+1) = false)
    (t : Nat) (x : Int) (lo : a ≤ x) (hi : x ≤ b) :
    (innerReplay rule row t).2 x = (innerReplay rule (liveInterval a b) t).2 x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    let run := liveInterval a b
    have agrees (z : Int) (l : a-1 ≤ z) (r : z ≤ b+1) :
        (movingReplay row t).1 z = (movingReplay run t).1 z ∧
        (movingReplay row t).2 z = (movingReplay run t).2 z ∧
        (innerReplay rule row t).2 z = (innerReplay rule run t).2 z := by
      by_cases within : a ≤ z ∧ z ≤ b
      · obtain ⟨f,g⟩ := moving_isolate row a b live left right t z within.1 within.2
        exact ⟨f,g,ih z within.1 within.2⟩
      · have edge : z = a-1 ∨ z = b+1 := by omega
        have dead : row z = false := by rcases edge with rfl | rfl <;> assumption
        have noRun : run z = false := by simp [run,liveInterval,within]
        obtain ⟨f,g⟩ := moving_dead row z dead t
        obtain ⟨f',g'⟩ := moving_dead run z noRun t
        exact ⟨f.trans f'.symm,g.trans g'.symm,
          (inner_dead rule supported row z dead t).trans (inner_dead rule supported run z noRun t).symm⟩
    obtain ⟨fL,bL,iL⟩ := agrees (x-1) (by omega) (by omega)
    obtain ⟨f0,b0,i0⟩ := agrees x (by omega) (by omega)
    obtain ⟨fR,bR,iR⟩ := agrees (x+1) (by omega) (by omega)
    change innerStep rule (innerReplay rule row t).1.1 (innerReplay rule row t).1.2 (innerReplay rule row t).2 x =
      innerStep rule (innerReplay rule run t).1.1 (innerReplay rule run t).1.2 (innerReplay rule run t).2 x
    simp only [innerReplay_pair,innerStep,innerCount,fL,f0,fR,bL,b0,bR,iL,i0,iR]

/-- A common dead column separates a half-line even without a second
endpoint. -/
theorem inner_right_agrees (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b : Int → Bool) (edge : Int) (pastA : a (edge-1) = false) (pastB : b (edge-1) = false)
    (same : ∀ x, edge ≤ x → a x = b x) (t : Nat) (x : Int) (inside : edge ≤ x) :
    (movingReplay a t).1 x = (movingReplay b t).1 x ∧
      (movingReplay a t).2 x = (movingReplay b t).2 x ∧
      (innerReplay rule a t).2 x = (innerReplay rule b t).2 x := by
  induction t generalizing x with
  | zero => exact ⟨same x inside,rfl,rfl⟩
  | succ t ih =>
    have compare (z : Int) (valid : edge-1 ≤ z) :
        (movingReplay a t).1 z = (movingReplay b t).1 z ∧
          (movingReplay a t).2 z = (movingReplay b t).2 z ∧
          (innerReplay rule a t).2 z = (innerReplay rule b t).2 z := by
      by_cases before : z = edge-1
      · subst z
        have left := moving_dead a (edge-1) pastA t
        have right := moving_dead b (edge-1) pastB t
        exact ⟨left.1.trans right.1.symm,left.2.trans right.2.symm,
          (inner_dead rule supported a (edge-1) pastA t).trans (inner_dead rule supported b (edge-1) pastB t).symm⟩
      · exact ih z (by omega)
    have ⟨fL,bL,iL⟩ := compare (x-1) (by omega)
    have ⟨f0,b0,i0⟩ := compare x (by omega)
    have ⟨fR,bR,iR⟩ := compare (x+1) (by omega)
    change rowErode (movingReplay a t).1 x = rowErode (movingReplay b t).1 x ∧
      trailStep (movingReplay a t).1 (movingReplay a t).2 x =
        trailStep (movingReplay b t).1 (movingReplay b t).2 x ∧
      innerStep rule (innerReplay rule a t).1.1 (innerReplay rule a t).1.2 (innerReplay rule a t).2 x =
        innerStep rule (innerReplay rule b t).1.1 (innerReplay rule b t).1.2 (innerReplay rule b t).2 x
    simp only [innerReplay_pair,rowErode,trailStep,innerStep,innerCount,fL,f0,fR,bL,b0,bR,iL,i0,iR,and_self]

/-- With two populated seed rows a birth on six neighbors can already
distinguish the third moving line after one tick. -/
theorem inner_halfPlane_diff :
    let initial : Config := fun z => (z.2 == 0) || (z.2 == 2)
    (∀ site, site.2 < 0 → initial site = false) ∧
    step life initial (0,1) = false ∧ step highLife initial (0,1) = true := by
  dsimp only
  refine ⟨?_,by decide +kernel,by decide +kernel⟩
  intro z below
  simp [beq_eq_false_iff_ne.mpr (by omega : z.2 ≠ 0),
    beq_eq_false_iff_ne.mpr (by omega : z.2 ≠ 2)]

end CVLab.PeriodicColumns
