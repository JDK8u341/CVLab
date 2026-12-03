import CVLab.IndependentGliderQueries

namespace CVLab.ThresholdSeamClosure

open HighLifeRowBlocks HighLifeRowBlocks.Clause

variable {m : Nat} {widths : Fin m → Nat}

/-- The seam `source ⇒ target` refers to two actual marker names. -/
structure Seam (widths : Fin m → Nat) where
  src : Fin m
  trigger : Fin (widths src)
  dst : Fin m
  target : Fin (widths dst)

def Seam.clause (e : Seam widths) : Clause (Σ i : Fin m, Fin (widths i)) :=
  .arrow ⟨e.src,e.trigger⟩ ⟨e.dst,e.target⟩

def Seam.fits (e : Seam widths) (cuts : Fin m → Nat) : Prop :=
  cuts e.src ≤ e.trigger.val → cuts e.dst ≤ e.target.val

theorem Seam.clause_exact (e : Seam widths) (cuts : (i : Fin m) → Fin (widths i+1)) :
    eval (fun name => Chain.bits (cuts name.1) name.2) e.clause = true ↔
      e.fits (fun i => (cuts i).val) := by
  simp [Seam.clause,Seam.fits,eval,Chain.bits]
  omega

private def applySeam (upper : Fin m → Nat) (bounds : Vector Nat m) (e : Seam widths) : Vector Nat m :=
  if upper e.src ≤ e.trigger.val then bounds.set e.dst (min (bounds.get e.dst) e.target.val) else bounds

/-- One synchronous scan lowers precisely the bounds implied by currently active seams. -/
def tighten (seams : List (Seam widths)) (upper : Fin m → Nat) : Vector Nat m :=
  seams.foldl (applySeam upper) (Vector.ofFn upper)

private theorem foldScan_exact (seams : List (Seam widths)) (upper : Fin m → Nat)
    (base : Vector Nat m) (lane : Fin m) (value : Nat) :
    value ≤ (seams.foldl (applySeam upper) base).get lane ↔ value ≤ base.get lane ∧
      ∀ e ∈ seams, e.dst = lane → upper e.src ≤ e.trigger.val → value ≤ e.target.val := by
  induction seams generalizing base with
  | nil => simp
  | cons e rest ih =>
    have updates : (applySeam upper base e).get lane =
        if e.dst = lane ∧ upper e.src ≤ e.trigger.val then min (base.get lane) e.target.val else base.get lane := by
      by_cases hit : upper e.src ≤ e.trigger.val
      · by_cases same : e.dst = lane
        · subst lane
          simp [applySeam,hit,Vector.get]
        · have ne : e.dst.val ≠ lane.val := fun eq => same (Fin.ext eq)
          simp [applySeam,hit,same,Vector.get,Vector.getElem_set,ne]
      · simp [applySeam,hit]
    rw [List.foldl_cons,ih,updates]
    by_cases affected : e.dst = lane ∧ upper e.src ≤ e.trigger.val
    · simp [affected,affected.1,affected.2,Nat.le_min,and_assoc]
    · have pass : e.dst = lane → upper e.src ≤ e.trigger.val → value ≤ e.target.val :=
        fun same hit => (affected ⟨same,hit⟩).elim
      simpa [affected] using (fun (_ : value ≤ base.get lane)
        (_ : ∀ e ∈ rest, e.dst = lane → upper e.src ≤ e.trigger.val → value ≤ e.target.val) => pass)

theorem tighten_exact (seams : List (Seam widths)) (upper : Fin m → Nat) (lane : Fin m) (value : Nat) :
    value ≤ (tighten seams upper).get lane ↔ value ≤ upper lane ∧
      ∀ e ∈ seams, e.dst = lane → upper e.src ≤ e.trigger.val → value ≤ e.target.val := by
  simpa [tighten,Vector.get] using foldScan_exact seams upper (Vector.ofFn upper) lane value

theorem tightens (seams : List (Seam widths)) (upper : Fin m → Nat) (lane : Fin m) :
    (tighten seams upper).get lane ≤ upper lane := ((tighten_exact seams upper lane _).mp (Nat.le_refl _)).1

theorem tighten_preserves (seams : List (Seam widths)) (upper cuts : Fin m → Nat)
    (fits : ∀ e ∈ seams, e.fits cuts) (bounded : ∀ i, cuts i ≤ upper i) :
    ∀ i, cuts i ≤ (tighten seams upper).get i := by
  intro i
  apply (tighten_exact seams upper i _).mpr
  refine ⟨bounded i,fun e mem dst active => ?_⟩
  rw [← dst]
  exact fits e mem (Nat.le_trans (bounded e.src) active)

private def iterate (seams : List (Seam widths)) : Nat → Vector Nat m → Vector Nat m
  | 0, upper => upper
  | fuel+1, upper => tighten seams (iterate seams fuel upper).get

private theorem iter_decreases (seams : List (Seam widths)) (upper : Vector Nat m) (a b : Nat)
    (le : a ≤ b) (lane : Fin m) : (iterate seams b upper).get lane ≤ (iterate seams a upper).get lane := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans (tightens seams _ lane) ih

private def Active (seams : List (Seam widths)) (cuts : Fin m → Nat) : List (Seam widths) :=
  seams.filter (fun edge => decide (cuts edge.src ≤ edge.trigger.val))

private theorem active_monotone (seams : List (Seam widths)) (upper : Vector Nat m) (a b : Nat) (le : a ≤ b) :
    List.Sublist (Active seams (iterate seams a upper).get) (Active seams (iterate seams b upper).get) := by
  let before := (iterate seams a upper).get
  let after := (iterate seams b upper).get
  have grows (e : Seam widths) : before e.src ≤ e.trigger.val →
      after e.src ≤ e.trigger.val := Nat.le_trans (iter_decreases seams upper a b le e.src)
  change List.Sublist (Active seams before) (Active seams after)
  have forList (pending : List (Seam widths)) : List.Sublist (Active pending before) (Active pending after) := by
    induction pending with
    | nil => exact List.Sublist.slnil
    | cons e rest ih =>
      by_cases on : before e.src ≤ e.trigger.val
      · simpa [Active,on,grows e on] using List.Sublist.cons₂ e ih
      · by_cases later : after e.src ≤ e.trigger.val
        · simpa [Active,on,later] using List.Sublist.cons e ih
        · simpa [Active,on,later] using ih
  exact forList seams

private theorem stable_when_same (seams : List (Seam widths)) (upper : Fin m → Nat)
    (same : Active seams upper = Active seams (tighten seams upper).get) :
    tighten seams (tighten seams upper).get = tighten seams upper := by
  apply Vector.ext
  intro i left
  let lane : Fin m := ⟨i,left⟩
  change (tighten seams (tighten seams upper).get).get lane = (tighten seams upper).get lane
  apply Nat.le_antisymm (tightens seams _ _)
  apply (tighten_exact seams (tighten seams upper).get lane _).mpr
  refine ⟨Nat.le_refl _,fun e member dst active => ?_⟩
  have old : e ∈ Active seams upper := by
    rw [same]
    exact List.mem_filter.mpr ⟨member,decide_eq_true active⟩
  exact ((tighten_exact seams upper lane _).mp (Nat.le_refl _)).2 e member dst
    (of_decide_eq_true (List.mem_filter.mp old).2)

private theorem iter_stable (seams : List (Seam widths)) (upper : Vector Nat m) (j : Nat)
    (same : iterate seams (j+1) upper = iterate seams j upper) (extra : Nat) :
    iterate seams (j+extra) upper = iterate seams j upper := by
  induction extra with
  | zero => rfl
  | succ extra ih =>
    rw [Nat.add_succ,iterate,ih]
    exact same

private theorem growing_or_stable (seams : List (Seam widths)) (upper : Vector Nat m) (j : Nat) :
    j ≤ (Active seams (iterate seams j upper).get).length ∨
      iterate seams (j+1) upper = iterate seams j upper := by
  induction j with
  | zero => exact Or.inl (Nat.zero_le _)
  | succ j ih =>
    rcases ih with length | stable
    · have grows := active_monotone seams upper j (j+1) (Nat.le_succ _)
      by_cases larger : (Active seams (iterate seams j upper).get).length < (Active seams (iterate seams (j+1) upper).get).length
      · exact Or.inl (by omega)
      · have same := grows.eq_of_length_le (Nat.le_of_not_gt larger)
        exact Or.inr (stable_when_same seams (iterate seams j upper).get same)
    · exact Or.inr ((iter_stable seams upper j stable 2).trans stable.symm)

def close (seams : List (Seam widths)) (upper : Fin m → Nat) : Vector Nat m :=
  iterate seams (seams.length+1) (Vector.ofFn upper)

theorem close_fixed (seams : List (Seam widths)) (upper : Fin m → Nat) :
    tighten seams (close seams upper).get = close seams upper := by
  rcases growing_or_stable seams (Vector.ofFn upper) (seams.length+1) with grows | stable
  · have limit : (Active seams (close seams upper).get).length ≤ seams.length := List.length_filter_le ..
    change seams.length+1 ≤ (Active seams (close seams upper).get).length at grows
    omega
  · exact stable

theorem close_greatest (seams : List (Seam widths)) (upper : Fin m → Nat) :
    (∀ i, (close seams upper).get i ≤ upper i) ∧ (∀ e ∈ seams, e.fits (close seams upper).get) ∧
      ∀ cuts, (∀ i, cuts i ≤ upper i) → (∀ e ∈ seams, e.fits cuts) → ∀ i, cuts i ≤ (close seams upper).get i := by
  refine ⟨fun i => ?_,?_,?_⟩
  · simpa [close,iterate,Vector.get] using iter_decreases seams (Vector.ofFn upper) 0 (seams.length+1) (Nat.zero_le _) i
  · intro e member triggered
    exact ((tighten_exact seams (close seams upper).get e.dst _).mp
      (Nat.le_of_eq (congrArg (fun v : Vector Nat m => v.get e.dst) (close_fixed seams upper).symm))).2 e member rfl triggered
  · intro cuts bounded fits
    have iter (fuel : Nat) : ∀ i, cuts i ≤ (iterate seams fuel (Vector.ofFn upper)).get i := by
      induction fuel with
      | zero => intro i; simpa [iterate,Vector.get] using bounded i
      | succ fuel ih => exact tighten_preserves seams _ cuts fits ih
    exact iter _

def feasible (seams : List (Seam widths)) (lo hi : Fin m → Nat) : Bool :=
  let largest := close seams hi
  (List.finRange m).all (fun i => decide (lo i ≤ largest.get i))

theorem feasible_exact (seams : List (Seam widths)) (lo hi : Fin m → Nat) :
    feasible seams lo hi = true ↔
      ∃ cuts, (∀ i, lo i ≤ cuts i ∧ cuts i ≤ hi i) ∧ ∀ e ∈ seams, e.fits cuts := by
  have ⟨bounded,fits,greatest⟩ := close_greatest seams hi
  have check : feasible seams lo hi = true ↔ ∀ i, lo i ≤ (close seams hi).get i := by
    simp only [feasible,List.all_eq_true,mem_finRange,true_implies,decide_eq_true_eq]
  rw [check]
  exact ⟨fun loOk => ⟨(close seams hi).get,fun i => ⟨loOk i,bounded i⟩,fits⟩,
    fun ⟨cuts,within,valid⟩ i => Nat.le_trans (within i).1 (greatest cuts (fun j => (within j).2) valid i)⟩

theorem bounded_feasible_exact (seams : List (Seam widths)) (lo hi : Fin m → Nat)
    (within : ∀ i, hi i ≤ widths i) :
    feasible seams lo hi = true ↔
      ∃ cuts : (i : Fin m) → Fin (widths i+1), (∀ i, lo i ≤ (cuts i).val ∧ (cuts i).val ≤ hi i) ∧
        ∀ edge ∈ seams, eval (fun name => Chain.bits (cuts name.1) name.2) edge.clause = true := by
  rw [feasible_exact]
  constructor
  · rintro ⟨raw,bounds,fits⟩
    let cuts (i : Fin m) : Fin (widths i+1) := ⟨raw i,Nat.lt_succ_of_le (Nat.le_trans (bounds i).2 (within i))⟩
    exact ⟨cuts,bounds,fun edge used => (edge.clause_exact cuts).mpr (fits edge used)⟩
  · rintro ⟨cuts,bounds,fits⟩
    exact ⟨fun i => (cuts i).val,bounds,fun edge used => (edge.clause_exact cuts).mp (fits edge used)⟩

/-- Both the speculative path and its parent can reuse an already tightened upper bound. -/
theorem close_reuse (seams : List (Seam widths)) (first second : Fin m → Nat) :
    close seams (fun i => min ((close seams first).get i) (second i)) = close seams (fun i => min (first i) (second i)) := by
  let left := fun i => min ((close seams first).get i) (second i)
  let right := fun i => min (first i) (second i)
  have firstResult := close_greatest seams first
  have leftResult := close_greatest seams left
  have rightResult := close_greatest seams right
  have rightBelow (i : Fin m) : (close seams right).get i ≤ first i :=
    Nat.le_trans (rightResult.1 i) (Nat.min_le_left ..)
  apply Vector.ext
  intro j valid
  let i : Fin m := ⟨j,valid⟩
  change (close seams left).get i = (close seams right).get i
  apply Nat.le_antisymm
  · apply rightResult.2.2 (close seams left).get _ leftResult.2.1 i
    intro j
    apply Nat.le_min.mpr
    exact ⟨Nat.le_trans (leftResult.1 j) (Nat.le_trans (Nat.min_le_left ..) (firstResult.1 j)),
      Nat.le_trans (leftResult.1 j) (Nat.min_le_right ..)⟩
  · apply leftResult.2.2 (close seams right).get _ rightResult.2.1 i
    intro j
    apply Nat.le_min.mpr
    exact ⟨firstResult.2.2 (close seams right).get rightBelow rightResult.2.1 j,
      Nat.le_trans (rightResult.1 j) (Nat.min_le_right ..)⟩

def lowerAfter (lo : Fin m → Nat) (lane : Fin m) (slot : Fin (widths lane)) (value : Bool) : Fin m → Nat :=
  fun i => if i = lane && !value then max (lo i) (slot.val+1) else lo i

def upperAfter (hi : Fin m → Nat) (lane : Fin m) (slot : Fin (widths lane)) (value : Bool) : Fin m → Nat :=
  fun i => if i = lane && value then min (hi i) slot.val else hi i

theorem marker_bounds (cuts : IndependentGliderQueries.Thresholds widths) (lo hi : Fin m → Nat)
    (lane : Fin m) (slot : Fin (widths lane)) (value : Bool) :
    (∀ i, lowerAfter lo lane slot value i ≤ (cuts i).val ∧ (cuts i).val ≤ upperAfter hi lane slot value i) ↔
      (∀ i, lo i ≤ (cuts i).val ∧ (cuts i).val ≤ hi i) ∧ Chain.bits (cuts lane) slot = value := by
  cases value
  · constructor
    · intro updated
      have atLane := updated lane
      simp [lowerAfter,upperAfter,Nat.max_le] at atLane
      refine ⟨fun i => ?_,decide_eq_false (by omega)⟩
      by_cases same : i = lane
      · subst i
        exact ⟨atLane.1.1,atLane.2⟩
      · simpa [lowerAfter,upperAfter,same] using updated i
    · rintro ⟨old,off⟩ i
      have notOn : ¬(cuts lane).val ≤ slot.val := of_decide_eq_false off
      by_cases same : i = lane
      · subst i
        rcases old lane with ⟨low,high⟩
        have step : slot.val+1 ≤ (cuts lane).val := Nat.lt_of_not_ge notOn
        simp [lowerAfter,upperAfter,Nat.max_le,low,high,step]
      · simpa [lowerAfter,upperAfter,same] using old i
  · constructor
    · intro updated
      have atLane := updated lane
      simp [lowerAfter,upperAfter,Nat.le_min] at atLane
      refine ⟨fun i => ?_,decide_eq_true atLane.2.2⟩
      by_cases same : i = lane
      · subst i
        exact ⟨atLane.1,atLane.2.1⟩
      · simpa [lowerAfter,upperAfter,same] using updated i
    · rintro ⟨old,on⟩ i
      have hit : (cuts lane).val ≤ slot.val := of_decide_eq_true on
      by_cases same : i = lane
      · subst i
        rcases old lane with ⟨low,high⟩
        simp [lowerAfter,upperAfter,Nat.le_min,low,high,hit]
      · simpa [lowerAfter,upperAfter,same] using old i

open DelayedBlocks.Dense.Named.LifeHistory.RectangleCover

theorem possible_marker (seams : List (Seam widths)) (lo hi : Fin m → Nat) (within : ∀ i, hi i ≤ widths i)
    (lane : Fin m) (slot : Fin (widths lane)) (value : Bool) (time : Nat) :
    feasible seams (lowerAfter lo lane slot value) (upperAfter hi lane slot value) = true ↔
      ∃ cuts : IndependentGliderQueries.Thresholds widths,
        (∀ i, lo i ≤ (cuts i).val ∧ (cuts i).val ≤ hi i) ∧
        (∀ edge ∈ seams, eval (fun name => Chain.bits (cuts name.1) name.2) edge.clause = true) ∧
        IndependentGliderQueries.read widths cuts time (Glider.marker time (lane.val : Int) (slot.val : Int)) = value := by
  have smaller (i : Fin m) : upperAfter hi lane slot value i ≤ widths i := by
    unfold upperAfter
    split
    · exact Nat.le_trans (Nat.min_le_left ..) (within i)
    · exact within i
  rw [bounded_feasible_exact _ _ _ smaller]
  simp only [marker_bounds,IndependentGliderQueries.marker_read,and_assoc,and_left_comm,and_comm]

theorem possible_marker_evolved (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (seams : List (Seam widths)) (lo hi : Fin m → Nat) (within : ∀ i, hi i ≤ widths i)
    (lane : Fin m) (slot : Fin (widths lane)) (value : Bool) (time : Nat) :
    feasible seams (lowerAfter lo lane slot value) (upperAfter hi lane slot value) = true ↔
      ∃ cuts : IndependentGliderQueries.Thresholds widths,
        (∀ i, lo i ≤ (cuts i).val ∧ (cuts i).val ≤ hi i) ∧
        (∀ edge ∈ seams, eval (fun name => Chain.bits (cuts name.1) name.2) edge.clause = true) ∧
        evolve rule time ((IndependentGliderQueries.grid widths cuts).decode 0)
          (Glider.marker time (lane.val : Int) (slot.val : Int)) = value := by
  simpa only [IndependentGliderQueries.read_exact rule supported] using
    (possible_marker seams lo hi within lane slot value time)

namespace Examples

private abbrev twoSlots : Fin 2 → Nat := fun _ => 2

def cyclicSeams : List (Seam twoSlots) := [⟨0,1,1,0⟩,⟨1,0,0,0⟩]

/-- Eliminating the second threshold can leave a hole in the first one's domain. -/
theorem projected_hole (cut : Fin 3) :
    feasible cyclicSeams (fun i => if i = 0 then cut.val else 0)
      (fun i => if i = 0 then cut.val else 2) = true ↔ cut.val ≠ 1 := by
  revert cut
  decide +kernel

end Examples

end CVLab.ThresholdSeamClosure
