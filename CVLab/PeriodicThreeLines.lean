import CVLab.PeriodicTrailCycle

namespace CVLab.PeriodicColumns.ThreeLines

open TrailColumns (Probe Gap BranchTest)
open TrailInverse (Branch)

/-- Either an existing outer probe or a probe on the third moving line. -/
inductive Reading where
  | outer (probe : Probe)
  | inner (column : Int) (age : Nat) (live : Bool) (upper : Bool := false)

def Reading.column : Reading → Int
  | .outer q => q.column
  | .inner x _ _ _ => x

def Reading.age : Reading → Nat
  | .outer q => q.query.age
  | .inner _ t _ _ => t

def Reading.live : Reading → Bool
  | .outer q => q.query.live
  | .inner _ _ live _ => live

def Reading.site (q : Reading) (origin : Int) : Point :=
  match q with
  | .outer probe => probe.site origin
  | .inner x age _ upper => (x,if upper then origin+age-2 else origin-age+2)

def Reading.readFor (q : Reading) (rule : Rule) (row : Row p) : Bool :=
  match q with
  | .outer probe => probe.read row
  | .inner x age _ _ => (innerReplay rule (fun z => row (residue p z)) age).2 x

def Reading.uniform : Reading → Bool
  | .outer q => q.query.branchRead (.uniform : Branch 0)
  | .inner _ age _ _ => age%2 == 1

def Reading.run : Reading → Nat → Nat → Bool
  | .outer q => q.query.readRun
  | .inner _ age _ _ => fun l r => innerDistanceRead l r age

def Reading.test : Reading → BranchTest
  | .outer q => q.test
  | .inner _ age _ _ => ⟨age%2 == 1,fun l r => innerDistanceRead l r age,
    innerThresholds age,innerDistanceRead_congr age⟩

private theorem Reading.test_uniform (q : Reading) : q.test.uniform = q.uniform := by cases q <;> rfl

private theorem Reading.test_run (q : Reading) : q.test.run = q.run := by cases q <;> rfl

theorem Reading.test_exact (q : Reading) (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Row p) (branch : Branch p) (matched : branch.Matches row q.column) :
    q.test.eval branch = q.readFor rule row := by
  cases q with
  | outer q => exact (q.test_eval branch).trans (q.query.branchRead_exact _ _ _ matched)
  | inner x age live upper =>
    cases branch with
    | uniform =>
      have full : (fun z => row (residue p z)) = (fun _ => true) := funext fun _ => matched _
      simp only [Reading.test,Reading.readFor,BranchTest.eval,full,inner_full rule supported age]
    | hole => exact (inner_dead rule supported (fun z => row (residue p z)) x matched age).symm
    | run l r lp rp =>
      obtain ⟨left,right⟩ := TrailInverse.runDistances row x l r lp rp matched
      exact (innerDistanceRead_exact l.val r.val age lp rp x).trans
        (readInnerDistances_exact rule supported row x age l.val r.val left right)

theorem Reading.readFor_physical (q : Reading) (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (origin : Int) (row : Row p) :
    q.readFor rule row = evolve rule q.age (rowSeed origin (fun z => row (residue p z))) (q.site origin) := by
  cases q with
  | outer q => exact q.query.read_physical row q.column origin rule supported
  | inner x age live upper =>
    cases upper
    · exact innerReplay_exact rule supported _ origin age x
    · exact innerReplay_above rule supported _ origin age x

theorem Reading.rules_agree (q : Reading) (rule : Rule) (supported : rule = life ∨ rule = highLife) (row : Row p) :
    q.readFor life row = q.readFor rule row := by
  obtain ⟨b,fit⟩ := Branch.exists_matches row q.column
  rw [← q.test_exact life (.inl rfl) row b fit,q.test_exact rule supported row b fit]

/-- The second-line age cuts cannot be reused unchanged on the third line. -/
theorem third_line_needs_other_cuts :
    TrailDistance.SameCuts (TrailDistance.Query.boundaries ⟨4,true,true,false⟩) 1 2 ∧
      innerDistanceRead 1 4 4 = false ∧ innerDistanceRead 2 4 4 = true := by
  refine ⟨?_,by decide,by decide⟩
  intro c used
  simp only [TrailDistance.Query.boundaries,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl <;> decide

private def Reading.layoutProbe (q : Reading) (cut : Nat) : Probe := ⟨q.column,⟨cut,false,false,false⟩⟩

-- The layout uses ages as distance threshold labels. Their requested values are never used.
private def Reading.layout (q : Reading) : List Probe :=
  match q with
  | .outer probe => [probe]
  | .inner .. => q.layoutProbe 0 :: q.test.thresholds.map q.layoutProbe

private theorem Reading.layout_length (q : Reading) : q.layout.length ≤ 21 := by
  cases q with
  | outer => simp [Reading.layout]
  | inner x age live upper =>
    have bound := innerThresholds_length age
    simp only [Reading.layout,Reading.test,List.length_cons,List.length_map]
    omega

private theorem Reading.layout_covers (q : Reading) : (∃ a ∈ q.layout, a.column = q.column) ∧
    ∀ cut ∈ q.test.thresholds, ∃ probe ∈ q.layout, probe.column = q.column ∧ cut ∈ probe.query.boundaries := by
  cases q with
  | outer q =>
    exact ⟨⟨q,List.mem_cons_self,rfl⟩,fun c used => ⟨q,List.mem_cons_self,rfl,used⟩⟩
  | inner x age live upper =>
    let q := Reading.inner x age live upper
    refine ⟨⟨q.layoutProbe 0,List.mem_cons_self,rfl⟩,fun cut used => ⟨q.layoutProbe cut,?_,rfl,?_⟩⟩
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem used)
    · simp [Reading.layoutProbe,TrailDistance.Query.boundaries]

def layout (readings : List Reading) : List Probe := readings.flatMap Reading.layout

theorem layout_length (readings : List Reading) : (layout readings).length ≤ 21*readings.length := by
  induction readings with
  | nil => simp [layout]
  | cons q rest ih =>
    have head := q.layout_length
    simp only [layout,List.flatMap_cons,List.length_append,List.length_cons] at ih ⊢
    omega

theorem candidate_bound (p : Nat) (readings : List Reading) :
    (TrailColumns.candidates p (layout readings)).length ≤ 294*readings.length+1 := by
  have size := TrailColumns.candidates_length p (layout readings)
  have count := layout_length readings
  omega

def Fits (readings : List Reading) (row : Row p) : Prop := ∀ q ∈ readings, q.readFor life row = q.live

theorem compress_read (readings : List Reading) (holes : List (Fin (p+1))) (q : Reading) (used : q ∈ readings)
    (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    q.readFor rule (SparseRow.ofZeros p (TrailColumns.compress p (layout readings) holes)).alive =
      q.readFor rule (SparseRow.ofZeros p holes).alive := by
  obtain ⟨⟨anchor,inAnchor,col⟩,thresholds⟩ := q.layout_covers
  have hit := TrailColumns.compress_test (layout readings) q.test q.column anchor
    (List.mem_flatMap.mpr ⟨q,used,inAnchor⟩) col (fun cut present => by
      obtain ⟨probe,inLayout,atColumn,boundary⟩ := thresholds cut present
      exact ⟨probe,List.mem_flatMap.mpr ⟨q,used,inLayout⟩,atColumn,boundary⟩) holes
  simpa only [BranchTest.sparse,q.test_exact rule supported _ _ (Branch.ofSparse _ _).property] using hit

/-- One sparse row and one nearest-hole branch serve all three moving-line readers at a column. -/
def replayAt (program : FrontProgram p) (column : Int) (readings : List Reading) : List Bool :=
  let branch := (Branch.ofSparse program.row column).val
  readings.map fun q => q.test.eval branch

theorem replayAt_exact (program : FrontProgram p) (column : Int) (readings : List Reading) (rule : Rule)
    (supported : rule = life ∨ rule = highLife) (shared : ∀ q ∈ readings, q.column = column) :
    replayAt program column readings = readings.map fun q => evolve rule q.age program.initial (q.site program.origin) := by
  unfold replayAt
  apply List.map_congr_left
  intro q used
  rw [FrontProgram.initial,← q.readFor_physical rule supported program.origin program.row.alive]
  apply q.test_exact rule supported
  rw [shared q used]
  exact (Branch.ofSparse program.row column).property

private def uniformFits (readings : List Reading) : Bool := readings.all fun q => q.uniform == q.live

private theorem uniformFits_exact (p : Nat) (readings : List Reading) :
    uniformFits readings = true ↔ Fits readings (SparseRow.ofZeros p []).alive := by
  simp only [uniformFits,List.all_eq_true,beq_iff_eq,Fits]
  apply forall_congr' fun q => forall_congr' fun _ => ?_
  have matched : (Branch.uniform : Branch p).Matches (SparseRow.ofZeros p []).alive q.column :=
    fun i => (SparseRow.ofZeros_alive ..).mpr (by simp)
  rw [← q.test_uniform]
  exact iff_of_eq (congrArg (· = q.live) (q.test_exact life (.inl rfl) _ .uniform matched))

private def allows (readings : List Reading) (a b : Fin (p+1)) : Bool :=
  let gap : Gap p := ⟨a,b⟩
  readings.all fun q => match gap.readWith q.run q.column with
    | some bit => bit == q.live
    | none => true

private theorem allows_exact (readings : List Reading) (gap : Gap p) (row : Row p) (clear : gap.Clear row) :
    allows readings gap.start gap.stop = true ↔ ∀ q ∈ readings, gap.Covers q.column → q.readFor life row = q.live := by
  cases gap with
  | mk a b =>
    simp only [allows,List.all_eq_true]
    apply forall_congr' fun q => forall_congr' fun _ => ?_
    by_cases covered : (Gap.mk a b).Covers q.column
    · have bit := (Gap.mk a b).readTest_exact q.test q.column row (q.readFor life row) clear covered
          (fun branch => q.test_exact life (.inl rfl) row branch)
      rw [Gap.readTest,q.test_run] at bit
      simp only [bit,beq_iff_eq,covered,true_implies]
    · have outside : ¬ TrailColumns.clockwise a (residue p q.column) < (Gap.mk a b).width := covered
      simp only [Gap.readWith,if_neg outside,covered,false_implies]

private theorem cycle_fits (readings : List Reading) (holes : List (Fin (p+1)))
    (sorted : holes.Pairwise (fun a b => a.val < b.val)) (nonempty : holes ≠ []) :
    OrderedCycles.Cycle (allows readings) holes ↔ Fits readings (SparseRow.ofZeros p holes).alive := by
  rw [TrailColumns.ringGaps_cycle _ _ nonempty,List.all_eq_true]
  constructor
  · intro edges q used
    obtain ⟨gap,inRing,covered⟩ := TrailColumns.ringGaps_covers holes sorted nonempty q.column
    have clear := TrailColumns.ringGaps_clear holes sorted gap inRing
    exact (allows_exact readings gap _ clear).mp (edges gap inRing) q used covered
  · intro fit gap listed
    have clear := TrailColumns.ringGaps_clear holes sorted gap listed
    exact (allows_exact readings gap _ clear).mpr (fun q used _ => fit q used)

/-- Solve joint requests on the three moving lines using the same ordered-cycle recurrence. -/
def solveHoles (p : Nat) (readings : List Reading) : Option (List (Fin (p+1))) :=
  if uniformFits readings then some []
  else OrderedCycles.solveCached (allows readings) (TrailColumns.candidates p (layout readings)).toArray

theorem solveHoles_sound {p : Nat} {readings : List Reading} {holes : List (Fin (p+1))}
    (hit : solveHoles p readings = some holes) :
    holes.Pairwise (fun a b => a.val < b.val) ∧ Fits readings (SparseRow.ofZeros p holes).alive := by
  unfold solveHoles at hit
  split at hit
  · rename_i allLive
    cases Option.some.inj hit
    exact ⟨.nil,(uniformFits_exact p readings).mp allLive⟩
  · obtain ⟨sub,walk⟩ := OrderedCycles.solveCached_sound _ _ _ hit
    have sub : holes.Sublist (TrailColumns.candidates p (layout readings)) := by simpa using sub
    have order := (TrailColumns.candidates_ordered p (layout readings)).sublist sub
    have nonempty : holes ≠ [] := by intro empty; simp [empty,OrderedCycles.Cycle] at walk
    exact ⟨order,(cycle_fits readings holes order nonempty).mp walk⟩

theorem solveHoles_le (p : Nat) (readings : List Reading) (row : Row p) (fit : Fits readings row) :
    ∃ holes, solveHoles p readings = some holes ∧ holes.length ≤ FrontInverse.zeroCount row := by
  unfold solveHoles
  split
  · exact ⟨[],rfl,Nat.zero_le _⟩
  · rename_i notFull
    let holes := (List.finRange (p+1)).filter fun i => !row i
    let short := TrailColumns.compress p (layout readings) holes
    have same : (SparseRow.ofZeros p holes).alive = row := funext (SparseRow.alive_encode p row)
    have fits : Fits readings (SparseRow.ofZeros p short).alive := by
      intro q used
      rw [compress_read readings holes q used life (.inl rfl),same]
      exact fit q used
    have nonempty : short ≠ [] := by
      intro empty
      rw [empty] at fits
      exact notFull ((uniformFits_exact p readings).mpr fits)
    have order := TrailColumns.compress_ordered (layout readings) holes
    have sub := TrailColumns.ordered_sublist short (TrailColumns.candidates p (layout readings)) order
      (TrailColumns.candidates_ordered p (layout readings)) (TrailColumns.compress_subset (layout readings) holes)
    have walk := (cycle_fits readings short order nonempty).mpr fits
    obtain ⟨answer,selected,bound⟩ := OrderedCycles.solveCached_le (allows readings)
      (TrailColumns.candidates p (layout readings)).toArray short (by simpa using sub) walk
    exact ⟨answer,selected,Nat.le_trans bound (TrailColumns.compress_length (layout readings) holes)⟩

def compile (p : Nat) (origin : Int) (readings : List Reading) : Option (FrontProgram p) :=
  (solveHoles p readings).map fun holes => ⟨SparseRow.ofZeros p holes,origin,0⟩

theorem compile_sound {p : Nat} {origin : Int} {readings : List Reading} {program : FrontProgram p}
    (hit : compile p origin readings = some program) :
    program.origin = origin ∧ program.time = 0 ∧ Fits readings program.row.alive := by
  obtain ⟨holes,selected,rfl⟩ := Option.map_eq_some'.mp hit
  exact ⟨rfl,rfl,(solveHoles_sound selected).2⟩

theorem compile_complete (p : Nat) (origin : Int) (readings : List Reading) :
    (compile p origin readings).isSome = true ↔ ∃ row : Row p, Fits readings row := by
  constructor
  · intro success
    obtain ⟨program,hit⟩ := Option.isSome_iff_exists.mp success
    exact ⟨_,(compile_sound hit).2.2⟩
  · rintro ⟨row,fit⟩
    obtain ⟨holes,chosen,_⟩ := solveHoles_le p readings row fit
    simp [compile,chosen]

theorem compile_optimal {p : Nat} {origin : Int} {readings : List Reading} {program : FrontProgram p}
    (hit : compile p origin readings = some program) (row : Row p) (fit : Fits readings row) :
    FrontInverse.zeroCount program.row.alive ≤ FrontInverse.zeroCount row := by
  obtain ⟨holes,chosen,rfl⟩ := Option.map_eq_some'.mp hit
  obtain ⟨other,success,smaller⟩ := solveHoles_le p readings row fit
  rw [TrailColumns.zeroCount_exact holes (solveHoles_sound chosen).1,Option.some.inj (chosen.symm.trans success)]
  exact smaller

theorem compile_physical {p : Nat} {origin : Int} {readings : List Reading} {program : FrontProgram p}
    (hit : compile p origin readings = some program) (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    ∀ q ∈ readings, evolve rule q.age program.initial (q.site origin) = q.live := by
  obtain ⟨start,_,fit⟩ := compile_sound hit
  intro q used
  rw [FrontProgram.initial,start,← q.readFor_physical rule supported,← q.rules_agree rule supported]
  exact fit q used

end CVLab.PeriodicColumns.ThreeLines
