import CVLab.PeriodicFront

namespace CVLab.PeriodicColumns

/-- Update the row immediately behind the moving boundary. The new center
lies on the previous boundary, with three guaranteed empty neighbors. -/
def trailStep (front back : Int → Bool) (x : Int) : Bool :=
  life (front x) (bit (front (x-1)) + bit (front (x+1)) +
    bit (back (x-1)) + bit (back x) + bit (back (x+1)))

theorem step_trail (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (config : Config) (edge x : Int) (outside : ∀ z, config (z,edge-1) = false) :
    step rule config (x,edge) =
      trailStep (fun z => config (z,edge)) (fun z => config (z,edge+1)) x := by
  let count := bit (config (x-1,edge)) + bit (config (x+1,edge)) +
    bit (config (x-1,edge+1)) + bit (config (x,edge+1)) + bit (config (x+1,edge+1))
  have counts : neighborCount config (x,edge) = count := by
    unfold neighborCount
    rw [← List.countP_eq_length_filter]
    simp only [moore,add,Prod.fst,Prod.snd,List.countP_cons,List.countP_nil,
      Int.add_zero,Int.add_neg_eq_sub,outside,Bool.false_eq_true,if_false,bit,count]
    omega
  change rule (config (x,edge)) (neighborCount config (x,edge)) = life (config (x,edge)) count
  rw [counts]
  rcases supported with rfl | rfl
  · rfl
  · have bitBound (b : Bool) : bit b ≤ 1 := by cases b <;> decide
    have small : count ≠ 6 := by
      unfold count
      have a := bitBound (config (x-1,edge))
      have b := bitBound (config (x+1,edge))
      have c := bitBound (config (x-1,edge+1))
      have d := bitBound (config (x,edge+1))
      have e := bitBound (config (x+1,edge+1))
      omega
    simp [highLife,beq_eq_false_iff_ne.mpr small]

/-- The second moving row has a closed recurrence driven by the explicit
leading row. Its initial value is the row directly above the seed. -/
def trailingRow {p : Nat} (row : Row p) (nextRow : Int → Bool) : Nat → Int → Bool
  | 0 => nextRow
  | t+1 => trailStep (leadingRow row t) (trailingRow row nextRow t)

theorem trailingRow_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {p : Nat} (row : Row p) (origin : Int) (initial : Config)
    (blank : ∀ site, site.2 < origin → initial site = false)
    (boundary : ∀ x, initial (x,origin) = row (residue p x)) (t : Nat) (x : Int) :
    trailingRow row (fun z => initial (z,origin+1)) t x =
      evolve rule t initial (x,origin-t+1) := by
  have quiet : rule false 0 = false := by rcases supported with rfl | rfl <;> rfl
  induction t generalizing x with
  | zero => simp [trailingRow,evolve]
  | succ t ih =>
    have front : ∀ z, leadingRow row t z = evolve rule t initial (z,origin-t) := by
      intro z
      apply Bool.eq_iff_iff.mpr
      rw [leadingRow_iff,frontOfHalfPlane rule supported origin initial blank]
      simp only [boundary]
    have edge : origin-((t+1 : Nat) : Int)+1 = origin-(t : Int) := by omega
    rw [edge,evolve,step_trail rule supported]
    · rw [trailingRow,funext front,funext ih]
    · intro z
      exact beforeFront rule quiet origin initial blank t (z,origin-t-1) (by change origin-t-1 < origin-t; omega)

theorem trailingRow_seed (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {p : Nat} (row : Row p) (origin : Int) (t : Nat) (x : Int) :
    trailingRow row (fun _ => false) t x =
      evolve rule t (rowSeed origin (fun z => row (residue p z))) (x,origin-t+1) := by
  let initial := rowSeed origin (fun z => row (residue p z))
  have blank (site : Point) (outside : site.2 < origin) : initial site = false := by
    simp [initial,rowSeed,beq_eq_false_iff_ne.mpr (by omega : site.2 ≠ origin)]
  have adjacent : (fun z => initial (z,origin+1)) = fun _ => false := by
    funext z
    simp [initial,rowSeed,beq_eq_false_iff_ne.mpr (by omega : origin+1 ≠ origin)]
  have boundary (z : Int) : initial (z,origin) = row (residue p z) := by
    simp [initial,rowSeed]
  simpa only [adjacent] using trailingRow_exact rule supported row origin initial blank boundary t x

theorem trailingRow_seed_above (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {p : Nat} (row : Row p) (origin : Int) (t : Nat) (x : Int) :
    trailingRow row (fun _ => false) t x =
      evolve rule t (rowSeed origin (fun z => row (residue p z))) (x,origin+t-1) := by
  rw [rowSeed_evolve_reflect rule origin _ t (x,origin+t-1)]
  change _ = evolve rule t (rowSeed (-origin) _) (x,-(origin+(t : Int)-1))
  rw [show -(origin+(t : Int)-1) = -origin-(t : Int)+1 by omega]
  exact trailingRow_seed rule supported row (-origin) t x

theorem blankFront_trailStep (back : Int → Bool) :
    trailStep (fun _ => false) back = rowErode back := by
  funext x
  unfold trailStep rowErode
  cases back (x-1) <;> cases back x <;> cases back (x+1) <;> rfl

theorem blankBack_trailStep (front : Int → Bool) :
    trailStep front (fun _ => false) = rowErode front := by
  funext x
  unfold trailStep rowErode
  cases front (x-1) <;> cases front x <;> cases front (x+1) <;> rfl

/-- Once any dead cell has crossed the whole periodic leading row, the
trailing row itself follows exact erosion at every later step. -/
theorem trailingRow_after_dark {p : Nat} (row : Row p) (nextRow : Int → Bool)
    (firstTime : Nat) (full : p+1 ≤ 2*firstTime+1) (hole : ∃ i, row i = false) (delta : Nat) :
    trailingRow row nextRow (firstTime+delta) = iterate rowErode delta (trailingRow row nextRow firstTime) := by
  obtain ⟨hole,dead⟩ := hole
  have first (t : Nat) (later : firstTime ≤ t) : leadingRow row t = fun _ => false := by
    funext x
    rw [leadingRow_saturated row t x (by omega)]
    apply Bool.eq_false_iff.mpr
    intro all
    have live := List.all_eq_true.mp all hole (mem_finRange hole)
    simp [dead] at live
  induction delta with
  | zero => rw [Nat.add_zero]; rfl
  | succ t ih =>
    rw [Nat.add_succ,trailingRow,first (firstTime+t) (by omega),blankFront_trailStep,ih]
    rfl

/-- A certified periodic snapshot of the trailing row can reuse the same
cyclic range reader for all times after a dark leading row. -/
theorem trailingRow_after_dark_snapshot {p : Nat} (row saved : Row p) (nextRow : Int → Bool)
    (firstTime : Nat) (full : p+1 ≤ 2*firstTime+1) (hole : ∃ i, row i = false)
    (agrees : ∀ x, trailingRow row nextRow firstTime x = saved (residue p x))
    (delta : Nat) (x : Int) :
    trailingRow row nextRow (firstTime+delta) x = leadingRow saved delta x := by
  rw [trailingRow_after_dark row nextRow firstTime full hole delta,funext agrees]
  exact Bool.eq_iff_iff.mpr ((iterate_rowErode delta _ x).trans (leadingRow_iff saved delta x).symm)

end CVLab.PeriodicColumns
