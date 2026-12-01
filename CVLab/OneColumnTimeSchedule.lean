import CVLab.OneColumnRunSolver

namespace CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns.Inverse.TimeSchedule

abbrev Query := Nat × Check
abbrev Row := List Query
abbrev Schedule := List Row
abbrev View := Nat → Line × Line

def rowPass (view : View) (y : Int) (row : Row) : Bool :=
  row.all fun query => query.2 (seen (view query.1) y)

def score (view : View) (origin : Int) : Schedule → Bool
  | [] => true
  | row::rest => rowPass view origin row && score view (origin+1) rest

theorem score_append (view : View) (origin : Int) (left right : Schedule) :
    score view origin (left++right) =
      (score view origin left && score view (origin+(left.length : Int)) right) := by
  induction left generalizing origin with
  | nil => simp [score]
  | cons head rest prior =>
    simp only [List.cons_append,score,prior,List.length_cons,Int.natCast_add,Int.natCast_one,Bool.and_assoc]
    rw [show origin+1+(rest.length : Int) = origin+((rest.length : Int)+1) by omega]

theorem score_eq (left right : View) (origin : Int) (schedule : Schedule)
    (same : ∀ row ∈ schedule, ∀ query ∈ row, ∀ y, origin ≤ y →
      y < origin+(schedule.length : Int) → seen (left query.1) y = seen (right query.1) y) :
    score left origin schedule = score right origin schedule := by
  induction schedule generalizing origin with
  | nil => rfl
  | cons head tail prior =>
    simp only [score]
    have headEq : rowPass left origin head = rowPass right origin head := by
      apply Bool.eq_iff_iff.mpr
      simp only [rowPass,List.all_eq_true]
      have atHead (q : Query) (listed : q ∈ head) :=
        same head List.mem_cons_self q listed origin (by omega) (by
          simp only [List.length_cons,Int.natCast_add,Int.natCast_one]; omega)
      constructor <;> intro pass q listed
      · rw [← atHead q listed]
        exact pass q listed
      · rw [atHead q listed]
        exact pass q listed
    rw [headEq,prior (origin+1)]
    intro row member query asked y lo hi
    apply same row (List.mem_cons_of_mem _ member) query asked y (by omega)
    simp only [List.length_cons,Int.natCast_add,Int.natCast_one]
    omega

def trajectory (east : Line) : View := fun time => run time empty east

def darkPass (row : Row) : Bool := row.all fun query => query.2 dark

theorem rowPass_empty (origin : Int) (row : Row) :
    rowPass (trajectory empty) origin row = darkPass row := by
  unfold rowPass darkPass
  congr
  funext query
  simp only [trajectory,empty_fixed,seen,dark,empty]

theorem dark_schedule (origin : Int) (schedule : Schedule) :
    score (trajectory empty) origin schedule = schedule.all darkPass := by
  induction schedule generalizing origin with
  | nil => rfl
  | cons row rest prior =>
    simp only [score,rowPass_empty,List.all_cons,prior]

private theorem rowPass_dead (east : Line) (y : Int) (row : Row) (clear : east y = false) :
    rowPass (trajectory east) y row = darkPass row := by
  unfold rowPass darkPass
  congr
  funext query
  have darkBits := dead_row east y clear query.1
  simp only [trajectory,seen,darkBits.1,darkBits.2,dark]

def intervalScore (lo hi origin : Int) (schedule : Schedule) : Bool :=
    score (fun t => phasePredict t lo hi) origin schedule

theorem intervalScore_exact (lo hi origin : Int) (schedule : Schedule) :
    intervalScore lo hi origin schedule = score (trajectory (interval lo hi)) origin schedule := by
  unfold intervalScore trajectory
  simp only [phasePredict_exact]

private def permits (count : Nat) (schedule : Schedule) : Bool :=
  intervalScore 0 ((count : Int)-1) 0 schedule

private theorem translate_score (view : View) (delta origin : Int) (schedule : Schedule) :
    score (fun t => (translate delta (view t).1,translate delta (view t).2))
      (origin+delta) schedule = score view origin schedule := by
  induction schedule generalizing origin with
  | nil => rfl
  | cons head rest prior =>
    simp only [score,rowPass,seen,translate,Int.add_sub_cancel]
    rw [show origin+delta+1 = origin+1+delta by omega,prior]

private theorem trajectory_shift (east : Line) (delta : Int) :
    trajectory (translate delta east) = fun t =>
      (translate delta (trajectory east t).1,translate delta (trajectory east t).2) := by
  funext t
  exact run_translate delta empty east t

private theorem permits_at (count : Nat) (head : Schedule) (origin : Int) :
    permits count head = score (trajectory (interval origin (origin+(count : Int)-1))) origin head := by
  rw [permits,intervalScore_exact,show origin+(count : Int)-1 = origin+((count : Int)-1) by omega,
    interval_translate,trajectory_shift]
  simpa only [Int.zero_add] using (translate_score (trajectory (interval 0 ((count : Int)-1))) origin 0 head).symm

private theorem deadCons (origin : Int) (check : Row) (rest : Schedule) (input : List Bool) :
    score (trajectory (tape origin (false::input))) origin (check::rest) =
      (darkPass check && score (trajectory (tape (origin+1) input)) (origin+1) rest) := by
  simp only [score,rowPass_dead _ _ _ (tape_dead_head origin input)]
  rw [score_eq _ (trajectory (tape (origin+1) input)) (origin+1) rest]
  intro _ _ q _ y low _
  exact after_dead_seen q.1 origin input y low

private theorem finalRun (origin : Int) (head : Schedule) :
    score (trajectory (tape origin (List.replicate head.length true))) origin head = permits head.length head := by
  rw [permits_at head.length head origin]
  apply score_eq
  intro _ _ query _ y low high
  simpa only [List.append_nil] using chunk_seen query.1 origin head.length [] (.inl rfl) y low high

private theorem runCons (origin : Int) (head : Schedule) (gap : Row) (rest : Schedule) (input : List Bool) :
    score (trajectory (tape origin (List.replicate head.length true ++ false::input))) origin (head++gap::rest) =
      (permits head.length head && darkPass gap &&
        score (trajectory (tape (origin+(head.length : Int)+1) input)) (origin+(head.length : Int)+1) rest) := by
  rw [score_append,permits_at head.length head origin]
  let east := tape origin (List.replicate head.length true ++ false::input)
  have runScore : score (trajectory east) origin head =
      score (trajectory (interval origin (origin+(head.length : Int)-1))) origin head := by
    apply score_eq
    intro _ _ query _ y low high
    exact chunk_seen query.1 origin head.length _ (.inr ⟨input,rfl⟩) y low high
  rw [runScore]
  simp only [score,Bool.and_assoc]
  rw [rowPass_dead _ _ _ (run_guard_dark origin head.length input)]
  rw [score_eq (trajectory east) (trajectory (tape (origin+(head.length : Int)+1) input))
    (origin+(head.length : Int)+1) rest]
  intro _ _ query _ y low _
  exact after_run_seen query.1 origin head.length input y low

def model : CVLab.RunPlan.Model Row where
  darkPass := darkPass
  permitsRun := permits
  replay input origin := score (trajectory (tape origin input)) origin
  nil := fun _ _ => rfl
  deadCons := deadCons
  finalRun := finalRun
  runCons := runCons

def Bounded (schedule : Schedule) (lower upper : Nat) : Prop :=
  ∀ row ∈ schedule, ∀ query ∈ row, lower ≤ query.1 ∧ query.1 ≤ upper

def withHalo (radius : Nat) (schedule : Schedule) : Schedule :=
  List.replicate radius [] ++ schedule ++ List.replicate radius []

private theorem blankRows (view : View) (origin : Int) (count : Nat) :
    score view origin (List.replicate count []) = true := by
  induction count generalizing origin with
  | zero => rfl
  | succ count prior =>
    simp only [List.replicate_succ,score,rowPass,List.all_nil,Bool.true_and,prior]

theorem score_withHalo (view : View) (origin : Int) (radius : Nat) (schedule : Schedule) :
    score view (origin-(radius : Int)) (withHalo radius schedule) = score view origin schedule := by
  rw [withHalo,List.append_assoc,score_append,blankRows,List.length_replicate,Int.sub_add_cancel,
    score_append,blankRows,Bool.true_and,Bool.and_true]

def Fits (origin : Int) (schedule : Schedule) : Prop :=
  ∃ east : Line, score (trajectory east) origin schedule = true

/-- Arbitrarily supported eastern inputs can be cropped exactly at the largest queried time. -/
theorem finiteWitness (schedule : Schedule) (upper : Nat)
    (bounded : Bounded schedule lower upper) (origin : Int) (fits : Fits origin schedule) :
    ∃ input : List Bool, input.length = schedule.length+2*upper ∧
      score (trajectory (tape (origin-(upper : Int)) input)) origin schedule = true := by
  obtain ⟨east,satisfies⟩ := fits
  let lo := origin-(upper : Int)
  let input := List.ofFn fun j : Fin (schedule.length+2*upper) => east (lo+(j.val : Int))
  refine ⟨input,List.length_ofFn,?_⟩
  rw [score_eq _ (trajectory east) origin schedule]
  · exact satisfies
  · intro row listed query asked y first last
    have hi := (bounded row listed query asked).2
    have equality := run_local empty (tape lo input) empty east query.1 y (by
      intro j jLow jHigh
      refine ⟨rfl,?_⟩
      unfold input
      rw [tape_window]
      apply if_pos
      dsimp [lo]
      omega)
    exact Prod.ext equality.1 equality.2

def solvePadded (upper : Nat) (schedule : Schedule) : Option (List Bool) :=
  CVLab.RunPlan.solve model (withHalo upper schedule)

theorem solvePadded_replays (upper : Nat) (origin : Int) (schedule : Schedule) (input : List Bool)
    (solved : solvePadded upper schedule = some input) :
    score (trajectory (tape (origin-(upper : Int)) input)) origin schedule = true := by
  have result := (CVLab.RunPlan.solve_witness model _ input solved (origin-(upper : Int))).2
  change score (trajectory (tape (origin-(upper : Int)) input))
    (origin-(upper : Int)) (withHalo upper schedule) = true at result
  rwa [score_withHalo] at result

theorem solvePadded_exact (schedule : Schedule) (upper : Nat) (bounded : Bounded schedule lower upper)
    (origin : Int) : (solvePadded upper schedule).isSome = true ↔ Fits origin schedule := by
  constructor
  · intro found
    obtain ⟨input,solved⟩ := Option.isSome_iff_exists.mp found
    exact ⟨tape (origin-(upper : Int)) input,solvePadded_replays upper origin schedule input solved⟩
  · intro fits
    obtain ⟨input,length,replays⟩ := finiteWitness schedule upper bounded origin fits
    apply (CVLab.RunPlan.solve_exact model _ (origin-(upper : Int))).mpr
    refine ⟨input,?_,?_⟩
    · rw [length]
      simp only [withHalo,List.length_append,List.length_replicate]
      omega
    · exact (score_withHalo _ origin upper schedule).trans replays

def PhysicalFits (high : Bool) (column origin : Int) (schedule : Schedule) : Prop :=
  ∃ grid : Config, (∀ p, column+1 < p.1 → grid p = false) ∧
    (∀ y, grid (column,y) = false) ∧ score (physicalTracks high grid column) origin schedule = true

theorem physical_score (high : Bool) (grid : Config) (column : Int)
    (eastBlank : ∀ p, column+1 < p.1 → grid p = false)
    (westBlank : ∀ y, grid (column,y) = false) :
    physicalTracks high grid column = trajectory (fun y => grid (column+1,y)) :=
  funext fun t => tracks_exact high grid column t eastBlank westBlank

theorem installs_score (high : Bool) (column : Int) (east : Line) :
    physicalTracks high (installs column east) column = trajectory east := by
  rw [physical_score]
  · simp only [installs,if_pos rfl,if_true]
  · intro p outside
    exact if_neg (by omega)
  · intro y
    exact if_neg (by simp; omega)

theorem fits_iff_physical (high : Bool) (column origin : Int) (schedule : Schedule) :
    Fits origin schedule ↔ PhysicalFits high column origin schedule := by
  constructor
  · rintro ⟨east,satisfies⟩
    refine ⟨installs column east,fun p outside => if_neg (by omega),fun y => if_neg (by simp; omega),?_⟩
    rwa [installs_score]
  · rintro ⟨grid,eastBlank,westBlank,passes⟩
    rw [physical_score high grid column eastBlank westBlank] at passes
    exact ⟨_,passes⟩

end CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns.Inverse.TimeSchedule
