import CVLab.PeriodicTrailCycle
import CVLab.PeriodicWidthSpans

namespace CVLab.PeriodicColumns.ThreeLines

open TrailColumns (Probe Gap BranchTest)
open TrailInverse (Branch)

/-- A probe on any of the first four moving lines. -/
inductive Reading where
  | outer (probe : Probe)
  | inner (column : Int) (age : Nat) (live : Bool) (upper : Bool := false)
  | fourth (column : Int) (age : Nat) (live : Bool) (upper : Bool := false)

def Reading.column : Reading → Int
  | .outer q => q.column
  | .inner x _ _ _ => x
  | .fourth x _ _ _ => x

def Reading.age : Reading → Nat
  | .outer q => q.query.age
  | .inner _ t _ _ => t
  | .fourth _ t _ _ => t

def Reading.live : Reading → Bool
  | .outer q => q.query.live
  | .inner _ _ live _ => live
  | .fourth _ _ live _ => live

def Reading.site (q : Reading) (origin : Int) : Point :=
  match q with
  | .outer probe => probe.site origin
  | .inner x age _ upper => (x,if upper then origin+age-2 else origin-age+2)
  | .fourth x age _ upper => (x,if upper then origin+age-3 else origin-age+3)

def Reading.readFor (q : Reading) (rule : Rule) (row : Row p) : Bool :=
  match q with
  | .outer probe => probe.read row
  | .inner x age _ _ => (innerReplay rule (fun z => row (residue p z)) age).2 x
  | .fourth x age _ _ => (fourthReplay rule (fun z => row (residue p z)) age).2 x

def Reading.uniform : Reading → Bool
  | .outer q => q.query.branchRead (.uniform : Branch 0)
  | .inner _ age _ _ => age%2 == 1
  | .fourth .. => false

def Reading.run : Reading → Nat → Nat → Bool
  | .outer q => q.query.readRun
  | .inner _ age _ _ => fun l r => innerDistanceRead l r age
  | .fourth _ age _ _ => fun l r => fourthDistanceRead l r age

def Reading.test : Reading → BranchTest
  | .outer q => q.test
  | .inner _ age _ _ => ⟨age%2 == 1,fun l r => innerDistanceRead l r age,
    innerThresholds age,innerDistanceRead_congr age⟩
  | .fourth _ age _ _ => ⟨false,fun l r => fourthDistanceRead l r age,
    fourthThresholds age,fourthDistanceRead_congr age⟩

def Reading.thresholdLimit : Reading → Nat
  | .outer .. => 3
  | .inner .. => 20
  | .fourth .. => 53

private theorem Reading.thresholds_length (q : Reading) : q.test.thresholds.length ≤ q.thresholdLimit := by
  cases q with
  | outer probe => simp [Reading.test,Probe.test,TrailDistance.Query.boundaries,Reading.thresholdLimit]
  | inner x age live upper => exact innerThresholds_length age
  | fourth x age live upper => exact fourthThresholds_length age

/-- Each reading contributes one initial interval and at most one split per threshold. -/
def cutBudget (readings : List Reading) : Nat := (readings.map fun q => q.thresholdLimit+1).sum

theorem cutBudget_length (readings : List Reading) : cutBudget readings ≤ 54*readings.length := by
  induction readings with
  | nil => simp [cutBudget]
  | cons q rest ih =>
    have head : q.thresholdLimit ≤ 53 := by cases q <;> simp [Reading.thresholdLimit]
    simp only [cutBudget,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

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
  | fourth x age live upper =>
    cases branch with
    | uniform =>
      have full : (fun z => row (residue p z)) = (fun _ => true) := funext fun _ => matched _
      simp only [Reading.test,Reading.readFor,BranchTest.eval,full,fourth_full rule supported age]
    | hole => exact (fourth_dead rule supported (fun z => row (residue p z)) x matched age).symm
    | run l r lp rp =>
      obtain ⟨left,right⟩ := TrailInverse.runDistances row x l r lp rp matched
      exact (fourthDistanceRead_exact l.val r.val age lp rp x).trans
        (readFourthDistances_exact rule supported row x age l.val r.val left right)

theorem Reading.readFor_physical (q : Reading) (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (origin : Int) (row : Row p) :
    q.readFor rule row = evolve rule q.age (rowSeed origin (fun z => row (residue p z))) (q.site origin) := by
  cases q with
  | outer q => exact q.query.read_physical row q.column origin rule supported
  | inner x age live upper =>
    cases upper
    · exact innerReplay_exact rule supported _ origin age x
    · exact innerReplay_above rule supported _ origin age x
  | fourth x age live upper =>
    cases upper
    · exact fourth_exact rule supported _ origin age x
    · exact fourth_above rule supported _ origin age x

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
  | _ => q.layoutProbe 0 :: q.test.thresholds.map q.layoutProbe

private theorem Reading.layout_length (q : Reading) : q.layout.length ≤ q.thresholdLimit+1 := by
  have bound := q.thresholds_length
  cases q with
  | outer => simp [Reading.layout,Reading.thresholdLimit]
  | inner | fourth => simpa only [Reading.layout,List.length_cons,List.length_map] using Nat.succ_le_succ bound

private theorem Reading.layout_covers (q : Reading) : (∃ a ∈ q.layout, a.column = q.column) ∧
    ∀ cut ∈ q.test.thresholds, ∃ probe ∈ q.layout, probe.column = q.column ∧ cut ∈ probe.query.boundaries := by
  have labeled (expanded : q.layout = q.layoutProbe 0 :: q.test.thresholds.map q.layoutProbe) :
      (∃ a ∈ q.layout, a.column = q.column) ∧
      ∀ cut ∈ q.test.thresholds, ∃ probe ∈ q.layout, probe.column = q.column ∧ cut ∈ probe.query.boundaries := by
    rw [expanded]
    refine ⟨⟨q.layoutProbe 0,List.mem_cons_self,rfl⟩,fun cut used => ⟨q.layoutProbe cut,?_,rfl,?_⟩⟩
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem used)
    · simp [Reading.layoutProbe,TrailDistance.Query.boundaries]
  cases q with
  | outer q =>
    exact ⟨⟨q,List.mem_cons_self,rfl⟩,fun c used => ⟨q,List.mem_cons_self,rfl,used⟩⟩
  | inner | fourth => exact labeled rfl

def layout (readings : List Reading) : List Probe := readings.flatMap Reading.layout

theorem layout_length (readings : List Reading) : (layout readings).length ≤ cutBudget readings := by
  induction readings with
  | nil => simp [layout]
  | cons q rest ih =>
    have head := q.layout_length
    simp only [layout,List.flatMap_cons,List.length_append,cutBudget,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem candidate_bound (p : Nat) (readings : List Reading) :
    (TrailColumns.candidates p (layout readings)).length ≤ 14*cutBudget readings+1 := by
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

/-- Derive address cuts from the actual reads and their true distance thresholds. -/
def directCuts (p : Nat) (readings : List Reading) : List Nat :=
  0 :: readings.flatMap fun q => TrailColumns.columnCuts p q.column q.test.thresholds

def directCandidates (p : Nat) (readings : List Reading) : List (Fin (p+1)) :=
  TrailColumns.candidatesAtCuts p (directCuts p readings)

theorem directCuts_length (p : Nat) (readings : List Reading) :
    (directCuts p readings).length ≤ 2*cutBudget readings+1 := by
  induction readings with
  | nil => simp [directCuts]
  | cons q rest ih =>
    have thresholdCount := q.thresholds_length
    have bound := TrailColumns.columnCuts_length p q.column q.test.thresholds
    simp only [directCuts,List.flatMap_cons,List.length_cons,List.length_append,cutBudget,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem directCandidates_length (p : Nat) (readings : List Reading) :
    (directCandidates p readings).length ≤ 2*cutBudget readings+1 :=
  Nat.le_trans (TrailColumns.candidatesAtCuts_length p _) (directCuts_length p readings)

theorem directCandidates_ordered (p : Nat) (readings : List Reading) :
    (directCandidates p readings).Pairwise (fun a b => a.val < b.val) :=
  TrailColumns.candidatesAtCuts_ordered p _

theorem directCandidates_sublist (p : Nat) (readings : List Reading) :
    (directCandidates p readings).Sublist (TrailColumns.candidates p (layout readings)) := by
  apply TrailColumns.ordered_sublist _ _ (directCandidates_ordered p readings) (TrailColumns.candidates_ordered p _)
  apply TrailColumns.candidatesAtCuts_subset
  intro k used
  simp only [directCuts,List.mem_cons,List.mem_flatMap] at used
  rcases used with rfl | ⟨q,present,cut⟩
  · exact List.mem_cons_self
  · obtain ⟨⟨anchor,listed,col⟩,thresholds⟩ := q.layout_covers
    have covered := TrailColumns.columnCuts_subset_layout (layout readings) p q.column q.test.thresholds
      ⟨anchor,List.mem_flatMap.mpr ⟨q,present,listed⟩,col⟩ (by
        intro c tested
        obtain ⟨probe,source,column,threshold⟩ := thresholds c tested
        exact ⟨probe,List.mem_flatMap.mpr ⟨q,present,source⟩,column,threshold⟩)
    exact covered cut

theorem compress_read_of_cuts (readings : List Reading) (cuts : List Nat) (holes : List (Fin (p+1)))
    (q : Reading) (used : q ∈ readings) (includes : directCuts p readings ⊆ cuts)
    (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    q.readFor rule (SparseRow.ofZeros p (TrailColumns.compressAtCuts p cuts holes)).alive =
      q.readFor rule (SparseRow.ofZeros p holes).alive := by
  have covers : TrailColumns.columnCuts p q.column q.test.thresholds ⊆ cuts :=
    fun _ present => includes (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨q,used,present⟩))
  have hit := TrailColumns.compressAtCuts_test cuts q.test q.column holes covers
  simpa only [BranchTest.sparse,q.test_exact rule supported _ _ (Branch.ofSparse _ _).property] using hit

theorem compressDirect_read (readings : List Reading) (holes : List (Fin (p+1))) (q : Reading) (used : q ∈ readings)
    (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    q.readFor rule (SparseRow.ofZeros p (TrailColumns.compressAtCuts p (directCuts p readings) holes)).alive =
      q.readFor rule (SparseRow.ofZeros p holes).alive :=
  compress_read_of_cuts readings _ holes q used (fun _ present => present) rule supported

/-- One sparse row and one nearest-hole branch serve all moving-line readers at a column. -/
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

theorem replayAt_append (program : FrontProgram p) (column : Int) (first second : List Reading) :
    replayAt program column (first ++ second) = replayAt program column first ++ replayAt program column second := by
  simp only [replayAt,List.map_append]

/-- A surviving front and a late fourth-line read identify both holes on a tight period. -/
theorem tightTerminal_distances (k : Nat) (row : Row p) (x : Int) (width : p+1 ≤ 8*k+9)
    (front : leadingRow row (4*k+3) x = true)
    (late : (fourthReplay life (fun z => row (residue p z)) (4*k+9)).2 x = true) :
    DeadDistance row (leftDistance x) ((4*k+4 : Nat) : Int) ∧
      DeadDistance row (rightDistance x) ((4*k+4 : Nat) : Int) := by
  obtain ⟨branch,matched⟩ := Branch.exists_matches row x
  let q : Reading := .fourth x (4*k+9) true
  have observed := q.test_exact life (.inl rfl) row branch matched
  change q.test.eval branch = (fourthReplay life (fun z => row (residue p z)) (4*k+9)).2 x at observed
  rw [late] at observed
  cases branch with
  | uniform | hole =>
    change false = true at observed
    cases observed
  | run l r lp rp =>
    have survives := TrailPhases.leadingRun row x l r lp rp matched (4*k+3)
    rw [front] at survives
    have far : 4*k+4 ≤ l.val ∧ 4*k+4 ≤ r.val := by
      have on := decide_eq_true_eq.mp survives.symm
      omega
    have bound := Nat.le_trans (TrailDistance.runSum row x l r lp rp matched) width
    change fourthDistanceRead l.val r.val (4*k+9) = true at observed
    rw [fourthDistanceRead_tight_terminal k l.val r.val far.1 far.2 bound,decide_eq_true_eq] at observed
    obtain ⟨left,right⟩ := TrailInverse.runDistances row x l r lp rp matched
    exact ⟨observed.1 ▸ left,observed.2 ▸ right⟩

private def uniformFits (readings : List Reading) : Bool := readings.all fun q => q.uniform == q.live

private theorem uniformFits_exact (p : Nat) (readings : List Reading) :
    uniformFits readings = true ↔ Fits readings (SparseRow.ofZeros p []).alive := by
  simp only [uniformFits,List.all_eq_true,beq_iff_eq,Fits]
  apply forall_congr' fun q => forall_congr' fun _ => ?_
  have matched : (Branch.uniform : Branch p).Matches (SparseRow.ofZeros p []).alive q.column :=
    fun i => (SparseRow.ofZeros_alive ..).mpr (by simp)
  rw [← q.test_uniform]
  exact iff_of_eq (congrArg (· = q.live) (q.test_exact life (.inl rfl) _ .uniform matched))

/-- Check the reads owned by the arc between this pair of endpoints. -/
def allows (readings : List Reading) (a b : Fin (p+1)) : Bool :=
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

theorem cycle_fits (readings : List Reading) (holes : List (Fin (p+1)))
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

private def solveHolesOn (pool : List (Fin (p+1))) (readings : List Reading) : Option (List (Fin (p+1))) :=
  if uniformFits readings then some []
  else OrderedCycles.solveCached (allows readings) pool.toArray

private theorem solveHolesOn_sound {pool : List (Fin (p+1))} {readings : List Reading} {holes : List (Fin (p+1))}
    (ordered : pool.Pairwise (fun a b => a.val < b.val)) (hit : solveHolesOn pool readings = some holes) :
    holes.Pairwise (fun a b => a.val < b.val) ∧ Fits readings (SparseRow.ofZeros p holes).alive := by
  unfold solveHolesOn at hit
  split at hit
  · rename_i allLive
    cases Option.some.inj hit
    exact ⟨.nil,(uniformFits_exact p readings).mp allLive⟩
  · obtain ⟨sub,walk⟩ := OrderedCycles.solveCached_sound _ _ _ hit
    have sub : holes.Sublist pool := by simpa using sub
    have order := ordered.sublist sub
    have nonempty : holes ≠ [] := by intro empty; simp [empty,OrderedCycles.Cycle] at walk
    exact ⟨order,(cycle_fits readings holes order nonempty).mp walk⟩

private theorem solveHolesOn_le {pool holes : List (Fin (p+1))} (readings : List Reading)
    (ordered : pool.Pairwise (fun a b => a.val < b.val)) (available : holes.Sublist pool)
    (fit : Fits readings (SparseRow.ofZeros p holes).alive) :
    ∃ answer, solveHolesOn pool readings = some answer ∧ answer.length ≤ holes.length := by
  unfold solveHolesOn
  split
  · exact ⟨[],rfl,Nat.zero_le _⟩
  · rename_i notFull
    have nonempty : holes ≠ [] := by
      intro empty
      rw [empty] at fit
      exact notFull ((uniformFits_exact p readings).mpr fit)
    have walk := (cycle_fits readings holes (ordered.sublist available) nonempty).mpr fit
    exact OrderedCycles.solveCached_le (allows readings) pool.toArray holes (by simpa using available) walk

/-- Solve joint moving-line requests using the ordered-cycle recurrence. -/
def solveHoles (p : Nat) (readings : List Reading) : Option (List (Fin (p+1))) :=
  solveHolesOn (TrailColumns.candidates p (layout readings)) readings

theorem solveHoles_sound {p : Nat} {readings : List Reading} {holes : List (Fin (p+1))}
    (hit : solveHoles p readings = some holes) :
    holes.Pairwise (fun a b => a.val < b.val) ∧ Fits readings (SparseRow.ofZeros p holes).alive :=
  solveHolesOn_sound (TrailColumns.candidates_ordered p _) hit

theorem solveHoles_le (p : Nat) (readings : List Reading) (row : Row p) (fit : Fits readings row) :
    ∃ holes, solveHoles p readings = some holes ∧ holes.length ≤ FrontInverse.zeroCount row := by
  let holes := (List.finRange (p+1)).filter fun i => !row i
  let short := TrailColumns.compress p (layout readings) holes
  have same : (SparseRow.ofZeros p holes).alive = row := funext (SparseRow.alive_encode p row)
  have fits : Fits readings (SparseRow.ofZeros p short).alive := by
    intro q used
    rw [compress_read readings holes q used life (.inl rfl),same]
    exact fit q used
  have order := TrailColumns.candidates_ordered p (layout readings)
  have sub := TrailColumns.ordered_sublist short _ (TrailColumns.compress_ordered (layout readings) holes) order
    (TrailColumns.compress_subset (layout readings) holes)
  obtain ⟨answer,selected,bound⟩ := solveHolesOn_le readings order sub fits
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

open TrailColumns (WidthIntervals Covered)
open FrontInverse (Span)
open OrderedRangeFold (Interval)

private def Reading.rejectedWidths (q : Reading) (start : Fin (p+1)) : List Span :=
  q.test.rejectedWidths (TrailColumns.clockwise start (residue p q.column)) (p+2) q.live

def forbiddenWidths (start : Fin (p+1)) (readings : List Reading) : List Span :=
  readings.flatMap fun q => q.rejectedWidths start

theorem forbiddenWidths_length (start : Fin (p+1)) (readings : List Reading) :
    (forbiddenWidths start readings).length ≤ cutBudget readings := by
  induction readings with
  | nil => simp [forbiddenWidths]
  | cons q rest ih =>
    have size := q.thresholds_length
    have head := q.test.rejectedWidths_length (TrailColumns.clockwise start (residue p q.column)) (p+2) q.live
    change (q.rejectedWidths start).length ≤ _ at head
    simp only [forbiddenWidths,List.flatMap_cons,List.length_append,cutBudget,List.map_cons,List.sum_cons] at ih ⊢
    omega

private theorem forbiddenWidths_valid (start : Fin (p+1)) (readings : List Reading) :
    ∀ span ∈ forbiddenWidths start readings, span.lo < span.hi := by
  intro span used
  obtain ⟨q,_,found⟩ := List.mem_flatMap.mp used
  exact q.test.rejectedWidths_valid _ _ _ span found

theorem forbiddenWidths_exact (gap : Gap p) (readings : List Reading) :
    allows readings gap.start gap.stop = true ↔ ¬Covered (forbiddenWidths gap.start readings) gap.width := by
  cases gap with
  | mk a b =>
    simp only [allows,List.all_eq_true,Covered,forbiddenWidths,List.mem_flatMap]
    constructor
    · rintro good ⟨span,⟨q,used,listed⟩,bad⟩
      obtain ⟨bit,here,wrong⟩ := (q.test.rejectedWidths_gap ⟨a,b⟩ q.column q.live).mp ⟨span,listed,bad⟩
      rw [Gap.readTest,q.test_run] at here
      have accepted := good q used
      rw [here,beq_iff_eq] at accepted
      exact wrong accepted
    · intro clear q used
      cases here : (Gap.mk a b).readWith q.run q.column with
      | none => rfl
      | some bit =>
        apply beq_iff_eq.mpr
        apply Classical.byContradiction
        intro wrong
        have readTest : (Gap.mk a b).readTest q.test q.column = some bit := by
          rwa [Gap.readTest,q.test_run]
        obtain ⟨span,listed,bad⟩ := (q.test.rejectedWidths_gap ⟨a,b⟩ q.column q.live).mpr ⟨bit,readTest,wrong⟩
        exact clear ⟨span,⟨q,used,listed⟩,bad⟩

/-- A prepared batch for one possible gap start. Forward ranges and closing lookups share the same forbidden spans. -/
structure GapIndex (start : Fin (p+1)) (readings : List Reading) where
  widths : WidthIntervals (forbiddenWidths start readings)
  forward : List Interval
  exactForward : forward = widths.forwardRanges start

def GapIndex.prepare (start : Fin (p+1)) (readings : List Reading) : GapIndex start readings :=
  let widths := WidthIntervals.prepare (forbiddenWidths start readings) (forbiddenWidths_valid start readings)
  ⟨widths,widths.forwardRanges start,rfl⟩

theorem GapIndex.prepare_size (start : Fin (p+1)) (readings : List Reading) :
    (GapIndex.prepare start readings).widths.size ≤ cutBudget readings :=
  Nat.le_trans (WidthIntervals.prepare_size _ (forbiddenWidths_valid start readings)) (forbiddenWidths_length start readings)

/-- Reuse two batches with the same starting hole by merging their prepared intervals. -/
def GapIndex.append (a : GapIndex start first) (b : GapIndex start second) : GapIndex start (first ++ second) :=
  let widths := (a.widths.append b.widths).relabel (by simp [forbiddenWidths,List.flatMap_append])
  ⟨widths,widths.forwardRanges start,rfl⟩

theorem GapIndex.append_size (a : GapIndex start first) (b : GapIndex start second) :
    (a.append b).widths.size ≤ a.widths.size+b.widths.size := by
  simpa only [GapIndex.append,WidthIntervals.relabel_size] using WidthIntervals.append_size a.widths b.widths

def GapIndex.allows {start : Fin (p+1)} (index : GapIndex start readings) (stop : Fin (p+1)) : Bool :=
  (index.widths.read (Gap.mk start stop).width).1

theorem GapIndex.allows_exact {start : Fin (p+1)} (index : GapIndex start readings) (stop : Fin (p+1)) :
    index.allows stop = ThreeLines.allows readings start stop :=
  Bool.eq_iff_iff.mpr ((index.widths.read_exact _).trans (forbiddenWidths_exact ⟨start,stop⟩ readings).symm)

theorem GapIndex.append_allows {start : Fin (p+1)} (a : GapIndex start first) (b : GapIndex start second)
    (stop : Fin (p+1)) : (a.append b).allows stop = (a.allows stop && b.allows stop) := by
  simp only [GapIndex.allows_exact,ThreeLines.allows,List.all_append]

theorem GapIndex.append_assoc_allows {start : Fin (p+1)} (a : GapIndex start first) (b : GapIndex start second)
    (c : GapIndex start third) (stop : Fin (p+1)) :
    ((a.append b).append c).allows stop = (a.append (b.append c)).allows stop := by
  simp only [GapIndex.append_allows,Bool.and_assoc]

theorem GapIndex.forward_length {start : Fin (p+1)} (index : GapIndex start readings) :
    index.forward.length ≤ index.widths.size+1 := by
  rw [index.exactForward]
  exact index.widths.forwardRanges_length start

theorem GapIndex.forward_ordered {start : Fin (p+1)} (index : GapIndex start readings) :
    index.forward.Pairwise (fun a b => a.hi ≤ b.lo) := by
  rw [index.exactForward]
  exact index.widths.forwardRanges_ordered start

theorem GapIndex.forward_exact {start : Fin (p+1)} (index : GapIndex start readings) (stop : Fin (p+1))
    (forward : start.val < stop.val) : index.forward.any (·.contains stop.val) = index.allows stop := by
  rw [index.exactForward]
  exact index.widths.forwardRanges_exact start stop forward

private def prepareGapRows (pool : Array (Fin (p+1))) (readings : List Reading) :
    Vector (Σ start : Fin (p+1), GapIndex start readings) pool.size :=
  Vector.ofFn fun i => ⟨pool[i.val],GapIndex.prepare pool[i.val] readings⟩

private theorem prepareGapRows_start (pool : Array (Fin (p+1))) (readings : List Reading) (i : Fin pool.size) :
    (prepareGapRows pool readings)[i.val].1 = pool[i.val] := by
  rw [prepareGapRows,Vector.getElem_ofFn]

private def solveFromRanges (pool : Array (Fin (p+1))) (readings : List Reading) : Option (List (Fin (p+1))) :=
  let rows := prepareGapRows pool readings
  OrderedCycles.solveIndexedByRanges pool Fin.val (fun a b => rows[a.val].2.allows pool[b.val])
    (fun a => rows[a.val].2.forward)

private theorem solveFromRanges_exact (pool : Array (Fin (p+1))) (readings : List Reading)
    (ordered : pool.toList.Pairwise (fun a b => a.val < b.val)) :
    solveFromRanges pool readings = OrderedCycles.solveCached (allows readings) pool := by
  simp only [solveFromRanges,OrderedCycles.solveCached_eq_indexed]
  rw [OrderedCycles.solveIndexedByRanges_exact _ _ _ _ ordered]
  · apply OrderedCycles.solveIndexed_congr
    intro i j
    rw [GapIndex.allows_exact,prepareGapRows_start]
  · exact fun i => GapIndex.forward_ordered _
  · intro i j forward
    apply GapIndex.forward_exact
    rwa [prepareGapRows_start]

/-- Use whole allowed successor ranges while preserving the original choice of witness. -/
def solveHolesByRanges (p : Nat) (readings : List Reading) : Option (List (Fin (p+1))) :=
  if uniformFits readings then some []
  else solveFromRanges (TrailColumns.candidates p (layout readings)).toArray readings

theorem solveHolesByRanges_exact (p : Nat) (readings : List Reading) : solveHolesByRanges p readings = solveHoles p readings := by
  have order : (TrailColumns.candidates p (layout readings)).toArray.toList.Pairwise (fun a b => a.val < b.val) := by
    simpa using TrailColumns.candidates_ordered p (layout readings)
  simp only [solveHolesByRanges,solveHoles,solveHolesOn,solveFromRanges_exact _ _ order]

def compileByRanges (p : Nat) (origin : Int) (readings : List Reading) : Option (FrontProgram p) :=
  (solveHolesByRanges p readings).map fun holes => ⟨SparseRow.ofZeros p holes,origin,0⟩

theorem compileByRanges_exact (p : Nat) (origin : Int) (readings : List Reading) :
    compileByRanges p origin readings = compile p origin readings := by
  simp only [compileByRanges,solveHolesByRanges_exact,compile]

/-- Run the range recurrence on the quotient induced by the actual distance tests. -/
def solveHolesDirect (p : Nat) (readings : List Reading) : Option (List (Fin (p+1))) :=
  if uniformFits readings then some []
  else solveFromRanges (directCandidates p readings).toArray readings

private theorem solveHolesDirect_eq (p : Nat) (readings : List Reading) :
    solveHolesDirect p readings = solveHolesOn (directCandidates p readings) readings := by
  have order : (directCandidates p readings).toArray.toList.Pairwise (fun a b => a.val < b.val) := by
    simpa using directCandidates_ordered p readings
  simp only [solveHolesDirect,solveHolesOn,solveFromRanges_exact _ _ order]

theorem solveHolesDirect_sound {p : Nat} {readings : List Reading} {holes : List (Fin (p+1))}
    (hit : solveHolesDirect p readings = some holes) :
    holes.Pairwise (fun a b => a.val < b.val) ∧ Fits readings (SparseRow.ofZeros p holes).alive :=
  solveHolesOn_sound (directCandidates_ordered p _) ((solveHolesDirect_eq p readings) ▸ hit)

theorem solveHolesDirect_le (p : Nat) (readings : List Reading) (row : Row p) (fit : Fits readings row) :
    ∃ holes, solveHolesDirect p readings = some holes ∧ holes.length ≤ FrontInverse.zeroCount row := by
  rw [solveHolesDirect_eq]
  let holes := (List.finRange (p+1)).filter fun i => !row i
  let cuts := directCuts p readings
  let short := TrailColumns.compressAtCuts p cuts holes
  have same : (SparseRow.ofZeros p holes).alive = row := funext (SparseRow.alive_encode p row)
  have fits : Fits readings (SparseRow.ofZeros p short).alive := by
    intro q used
    rw [compressDirect_read readings holes q used life (.inl rfl),same]
    exact fit q used
  have order := directCandidates_ordered p readings
  have sub := TrailColumns.ordered_sublist short _ (TrailColumns.compressAtCuts_ordered cuts holes) order
    (TrailColumns.compressAtCuts_subset cuts List.mem_cons_self holes)
  obtain ⟨answer,selected,bound⟩ := solveHolesOn_le readings order sub fits
  exact ⟨answer,selected,Nat.le_trans bound (TrailColumns.compressAtCuts_length cuts holes)⟩

theorem solveHolesDirect_minimum (p : Nat) (readings : List Reading) :
    (solveHolesDirect p readings).map List.length = (solveHoles p readings).map List.length := by
  cases legacy : solveHoles p readings with
  | none =>
    cases direct : solveHolesDirect p readings with
    | none => rfl
    | some holes =>
      obtain ⟨_,chosen,_⟩ := solveHoles_le p readings _ (solveHolesDirect_sound direct).2
      rw [legacy] at chosen
      contradiction
  | some holes =>
    obtain ⟨legacyOrdered,legacyFit⟩ := solveHoles_sound legacy
    obtain ⟨short,direct,lower⟩ := solveHolesDirect_le p readings _ legacyFit
    obtain ⟨directOrdered,directFit⟩ := solveHolesDirect_sound direct
    obtain ⟨back,selected,upper⟩ := solveHoles_le p readings _ directFit
    rw [legacy] at selected
    cases Option.some.inj selected
    rw [TrailColumns.zeroCount_exact _ legacyOrdered] at lower
    rw [TrailColumns.zeroCount_exact _ directOrdered] at upper
    rw [direct]
    exact congrArg some (Nat.le_antisymm lower upper)

def compileDirect (p : Nat) (origin : Int) (readings : List Reading) : Option (FrontProgram p) :=
  (solveHolesDirect p readings).map fun holes => ⟨SparseRow.ofZeros p holes,origin,0⟩

theorem compileDirect_complete (p : Nat) (origin : Int) (readings : List Reading) :
    (compileDirect p origin readings).isSome = true ↔ ∃ row : Row p, Fits readings row := by
  constructor
  · intro success
    obtain ⟨program,hit⟩ := Option.isSome_iff_exists.mp success
    obtain ⟨holes,chosen,rfl⟩ := Option.map_eq_some'.mp hit
    exact ⟨_,(solveHolesDirect_sound chosen).2⟩
  · rintro ⟨row,fit⟩
    obtain ⟨holes,chosen,_⟩ := solveHolesDirect_le p readings row fit
    simp [compileDirect,chosen]

theorem compileDirect_optimal {p : Nat} {origin : Int} {readings : List Reading} {program : FrontProgram p}
    (hit : compileDirect p origin readings = some program) (row : Row p) (fit : Fits readings row) :
    FrontInverse.zeroCount program.row.alive ≤ FrontInverse.zeroCount row := by
  obtain ⟨holes,chosen,rfl⟩ := Option.map_eq_some'.mp hit
  obtain ⟨other,success,smaller⟩ := solveHolesDirect_le p readings row fit
  rw [TrailColumns.zeroCount_exact holes (solveHolesDirect_sound chosen).1,Option.some.inj (chosen.symm.trans success)]
  exact smaller

theorem compileDirect_physical {p : Nat} {origin : Int} {readings : List Reading} {program : FrontProgram p}
    (hit : compileDirect p origin readings = some program) (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    ∀ q ∈ readings, evolve rule q.age program.initial (q.site origin) = q.live := by
  obtain ⟨holes,chosen,rfl⟩ := Option.map_eq_some'.mp hit
  intro q used
  rw [FrontProgram.initial,← q.readFor_physical rule supported,← q.rules_agree rule supported]
  exact (solveHolesDirect_sound chosen).2 q used

end CVLab.PeriodicColumns.ThreeLines
