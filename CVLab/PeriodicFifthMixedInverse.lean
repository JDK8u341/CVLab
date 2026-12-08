import CVLab.PeriodicFifthMixedInterfaces

namespace CVLab.PeriodicColumns.FifthMixedInverse

open TrailColumns (Gap)
open FifthMixedInterfaces (label)
open FifthPulseInverse (closingEdges_sources walk_iff_all)
open OrderedCycles.WithState (closingEdges labelledStep labelledCycle_iff seamTriples seamTriples_outgoing
  seamTriples_preceding)

/-- Both supported observations require the named anchor to be a seed hole. -/
structure Request where
  anchor : Int
  observation : FifthMixedInterfaces.Observation
  live : Bool
  left : Bool := false
  upper : Bool := false

def Request.column (q : Request) : Int := FifthEdgeInverse.toward q.anchor q.left q.observation.offset

def Request.age (q : Request) : Nat := q.observation.age

def Request.site (q : Request) (origin : Int) : Point :=
  q.observation.site origin q.anchor q.left q.upper

private def Request.anchorProbe (q : Request) : FifthPulseInverse.Request := ⟨q.anchor,false,false⟩

def augmented (readings : List ThreeLines.Reading) (requests : List Request) : List ThreeLines.Reading :=
  readings ++ requests.map (fun q => q.anchorProbe.seedReading)

def Request.readFor (q : Request) (row : Row p) (high : Bool) : Bool :=
  (fifthReplay (planarRule high) (fun x => row (residue p x)) q.age).2 q.column

def Fits (readings : List ThreeLines.Reading) (requests : List Request) (row : Row p) (high : Bool := false) : Prop :=
  ThreeLines.Fits (augmented readings requests) row ∧ ∀ q ∈ requests, q.readFor row high = q.live

theorem anchor_dead {readings : List ThreeLines.Reading} {requests : List Request} {row : Row p} {high : Bool}
    (fit : Fits readings requests row high) (q : Request) (used : q ∈ requests) : row (residue p q.anchor) = false := by
  have dead := fit.1 q.anchorProbe.seedReading (List.mem_append.mpr (.inr (List.mem_map_of_mem used)))
  rwa [FifthPulseInverse.seedReading_exact] at dead

theorem fits_iff (readings : List ThreeLines.Reading) (requests : List Request) (row : Row p) (high : Bool) :
    Fits readings requests row high ↔ ThreeLines.Fits readings row ∧
      ∀ q ∈ requests, row (residue p q.anchor) = false ∧ q.readFor row high = q.live := by
  constructor
  · intro fit
    exact ⟨fun q used => fit.1 q (List.mem_append.mpr (.inl used)),
      fun q used => ⟨anchor_dead fit q used,fit.2 q used⟩⟩
  · rintro ⟨ordinary,requested⟩
    refine ⟨?_,fun q used => (requested q used).2⟩
    intro q used
    rcases List.mem_append.mp used with original | added
    · exact ordinary q original
    · obtain ⟨req,listed,rfl⟩ := List.mem_map.mp added
      exact (FifthPulseInverse.seedReading_exact _ row).trans (requested req listed).1

def permits (requests : List Request) (atHole : Fin (p+1)) : Fin 6 → Fin 6 → Bool :=
  let nearby := requests.filter (fun q => residue p q.anchor == atHole)
  fun incoming outgoing => nearby.all fun q =>
    FifthMixedInterfaces.read q.observation incoming outgoing q.left == q.live

def edgeLabel (a b : Fin (p+1)) : Fin 6 := label (Gap.mk a b).width

def allowed (readings : List ThreeLines.Reading) (requests : List Request) (a b : Fin (p+1))
    (incoming outgoing : Fin 6) : Bool :=
  ThreeLines.allows (augmented readings requests) a b && permits requests a incoming outgoing

theorem cycle_fits (readings : List ThreeLines.Reading) (requests : List Request) (head : Fin (p+1))
    (rest : List (Fin (p+1))) (ordered : (head::rest).Pairwise (fun a b => a.val < b.val)) (high : Bool) :
    OrderedCycles.WithState.Cycle (labelledStep edgeLabel (allowed readings requests)) (head::rest) ↔
      Fits readings requests (SparseRow.ofZeros p (head::rest)).alive high := by
  let row := (SparseRow.ofZeros p (head::rest)).alive
  let ring := seamTriples head rest
  have outgoing (a b c : Fin (p+1)) (used : (a,b,c) ∈ ring) : (b,c) ∈ closingEdges head head rest := by
    rw [← seamTriples_outgoing]
    exact List.mem_map.mpr ⟨(a,b,c),used,rfl⟩
  have cutFits (a b c : Fin (p+1)) (used : (a,b,c) ∈ ring) (q : Request) (placed : residue p q.anchor = b) :
      FifthMixedInterfaces.read q.observation (edgeLabel a b) (edgeLabel b c) q.left = q.readFor row high := by
    let seam : FifthInterfaces.Seam p := ⟨⟨a,b⟩,⟨b,c⟩,rfl⟩
    have incoming := seamTriples_preceding head rest a b c used
    have first := TrailColumns.ringGaps_clear _ ordered _ (TrailColumns.closingEdges_mem_ringGaps _ _ _ _ incoming)
    have last := TrailColumns.ringGaps_clear _ ordered _ (TrailColumns.closingEdges_mem_ringGaps _ _ _ _ (outgoing a b c used))
    exact FifthMixedInterfaces.read_exact q.observation seam row high q.anchor q.left placed first last
  rw [labelledCycle_iff]
  constructor
  · intro all
    have edgeChecks : OrderedCycles.Cycle (ThreeLines.allows (augmented readings requests)) (head::rest) :=
      (walk_iff_all _ head head rest).mpr fun b c used => by
        rw [← seamTriples_outgoing] at used
        obtain ⟨⟨a,x,y⟩,listed,same⟩ := List.mem_map.mp used
        have hb : x = b := (Prod.mk.inj same).1
        have hc : y = c := (Prod.mk.inj same).2
        subst x
        subst y
        exact (Bool.and_eq_true_iff.mp (all a b c listed)).1
    have fit := (ThreeLines.cycle_fits _ _ ordered (by simp)).mp edgeChecks
    refine ⟨fit,?_⟩
    intro q used
    have seed := fit q.anchorProbe.seedReading (List.mem_append.mpr (.inr (List.mem_map_of_mem used)))
    rw [FifthPulseInverse.seedReading_exact] at seed
    have member := (TrailColumns.dead_ofZeros ..).mp seed
    rw [← closingEdges_sources head head rest,← seamTriples_outgoing,List.map_map] at member
    obtain ⟨⟨a,b,c⟩,listed,atHole⟩ := List.mem_map.mp member
    change b = residue p q.anchor at atHole
    have checked := (Bool.and_eq_true_iff.mp (all a b c listed)).2
    have matched : q ∈ requests.filter (fun r => residue p r.anchor == b) :=
      List.mem_filter.mpr ⟨used,beq_iff_eq.mpr atHole.symm⟩
    have atRead := List.all_eq_true.mp checked q matched
    exact (cutFits a b c listed q atHole.symm).symm.trans (beq_iff_eq.mp atRead)
  · rintro ⟨fit,reads⟩ a b c used
    have edgeChecks := (ThreeLines.cycle_fits _ _ ordered (by simp)).mpr fit
    have allowedEdge := (walk_iff_all _ head head rest).mp edgeChecks b c (outgoing a b c used)
    simp only [allowed,Bool.and_eq_true,permits,List.all_eq_true,List.mem_filter,beq_iff_eq]
    refine ⟨allowedEdge,?_⟩
    rintro q ⟨accepted,atHole⟩
    exact (cutFits a b c used q atHole).trans (reads q accepted)

private def sampleCuts (p : Nat) (q : Request) : List Nat :=
  (List.range (2*q.age+1)).flatMap fun (j : Nat) =>
    TrailColumns.columnCuts p (q.column-q.age+(j : Int)) []

def cuts (p : Nat) (readings : List ThreeLines.Reading) (requests : List Request) : List Nat :=
  ThreeLines.directCuts p (augmented readings requests) ++ requests.flatMap (sampleCuts p)

def candidates (p : Nat) (readings : List ThreeLines.Reading) (requests : List Request) : List (Fin (p+1)) :=
  TrailColumns.candidatesAtCuts p (cuts p readings requests)

theorem cuts_length (p : Nat) (readings : List ThreeLines.Reading) (requests : List Request) :
    (cuts p readings requests).length ≤ 2*ThreeLines.cutBudget (augmented readings requests)+1+30*requests.length := by
  have each (q : Request) : (sampleCuts p q).length ≤ 30 := by
    rcases q with ⟨anchor,observation,live,left,upper⟩
    cases observation
    · change 26 ≤ 30; decide
    · change 30 ≤ 30; decide
  have samples (qs : List Request) : (qs.flatMap (sampleCuts p)).length ≤ 30*qs.length := by
    induction qs with
    | nil => simp
    | cons q qs ih =>
      have first := each q
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  have ordinary := ThreeLines.directCuts_length p (augmented readings requests)
  have span := samples requests
  simp only [cuts,List.length_append]
  omega

theorem candidates_length (p : Nat) (readings : List ThreeLines.Reading) (requests : List Request) :
    (candidates p readings requests).length ≤ 2*ThreeLines.cutBudget (augmented readings requests)+1+30*requests.length :=
  Nat.le_trans (TrailColumns.candidatesAtCuts_length p _) (cuts_length p readings requests)

theorem sameRead (rule : Rule) (a b : Int → Bool) (x : Int) (age : Nat)
    (agree : ∀ d : Int, -(age : Int) ≤ d → d ≤ age → a (x+d) = b (x+d)) :
    (fifthReplay rule a age).2 x = (fifthReplay rule b age).2 x := by
  have same := fifthCone_congr rule a b age x x agree
  rw [fifthCone_exact,fifthCone_exact] at same
  exact congrArg FifthColumn.fifth same

theorem compress_fits_of_cuts (readings : List ThreeLines.Reading) (requests : List Request)
    (directory : List Nat) (holes : List (Fin (p+1))) (high : Bool)
    (covers : cuts p readings requests ⊆ directory)
    (fit : Fits readings requests (SparseRow.ofZeros p holes).alive high) :
    Fits readings requests (SparseRow.ofZeros p (TrailColumns.compressAtCuts p directory holes)).alive high := by
  let row := (SparseRow.ofZeros p holes).alive
  let small := (SparseRow.ofZeros p (TrailColumns.compressAtCuts p directory holes)).alive
  refine ⟨?_,?_⟩
  · intro q used
    have stable := ThreeLines.compress_read_of_cuts (augmented readings requests) directory holes q used
      (fun _ present => covers (List.mem_append.mpr (.inl present))) life (.inl rfl)
    exact stable.trans (fit.1 q used)
  · intro q used
    have values (d : Int) (low : -(q.age : Int) ≤ d) (high : d ≤ q.age) :
        small (residue p (q.column+d)) = row (residue p (q.column+d)) := by
      let j := (d+q.age).toNat
      have inWindow : j ∈ List.range (2*q.age+1) := List.mem_range.mpr (by dsimp [j]; omega)
      have lifted : q.column+d = q.column-q.age+(j : Int) := by dsimp [j]; omega
      have includes : TrailColumns.columnCuts p (q.column+d) [] ⊆ directory := by
        intro c hit
        apply covers
        apply List.mem_append.mpr
        apply Or.inr
        apply List.mem_flatMap.mpr
        refine ⟨q,used,List.mem_flatMap.mpr ⟨j,inWindow,?_⟩⟩
        rwa [← lifted]
      exact TrailColumns.compressAtCuts_alive directory _ holes
        (includes (by simp [TrailColumns.columnCuts])) (includes (by simp [TrailColumns.columnCuts]))
    have stable := sameRead (planarRule high) (fun x => small (residue p x)) (fun x => row (residue p x))
      q.column q.age values
    exact stable.trans (fit.2 q used)

private theorem compress_fits (readings : List ThreeLines.Reading) (requests : List Request)
    (holes : List (Fin (p+1))) (high : Bool) (fit : Fits readings requests (SparseRow.ofZeros p holes).alive high) :
    Fits readings requests (SparseRow.ofZeros p (TrailColumns.compressAtCuts p (cuts p readings requests) holes)).alive high :=
  compress_fits_of_cuts readings requests _ holes high (fun _ used => used) fit

def solveHoles (p : Nat) (readings : List ThreeLines.Reading) (requests : List Request) : Option (List (Fin (p+1))) :=
  match requests with
  | [] => ThreeLines.solveHolesDirect p readings
  | _::_ => OrderedCycles.WithState.solve (labelledStep edgeLabel (allowed readings requests)) (candidates p readings requests)

theorem solveHoles_sound {p : Nat} {readings : List ThreeLines.Reading} {requests : List Request}
    {holes : List (Fin (p+1))} (hit : solveHoles p readings requests = some holes) (high : Bool) :
    holes.Pairwise (fun a b => a.val < b.val) ∧ Fits readings requests (SparseRow.ofZeros p holes).alive high := by
  cases requests with
  | nil =>
    obtain ⟨ordered,fit⟩ := ThreeLines.solveHolesDirect_sound hit
    exact ⟨ordered,by simpa [Fits,augmented] using fit⟩
  | cons q rest =>
    obtain ⟨within,closed⟩ := OrderedCycles.WithState.solve_sound _ _ _ hit
    have sorted := (TrailColumns.candidatesAtCuts_ordered p (cuts p readings (q::rest))).sublist within
    cases holes with
    | nil => contradiction
    | cons head tail => exact ⟨sorted,(cycle_fits readings (q::rest) head tail sorted high).mp closed⟩

/-- A dark age-six read and a bright age-seven read on the same side and
at the same periodic anchor cannot have a common witness. -/
theorem solveHoles_crossAge_conflict (p : Nat) (readings : List ThreeLines.Reading) (requests : List Request)
    (first second : Int) (left upperFirst upperSecond : Bool)
    (same : residue p first = residue p second)
    (dark : (⟨first,.firstAtSix,false,left,upperFirst⟩ : Request) ∈ requests)
    (bright : (⟨second,.secondAtSeven,true,left,upperSecond⟩ : Request) ∈ requests) :
    solveHoles p readings requests = none := by
  cases requests with
  | nil => simp at dark
  | cons query rest =>
    cases result : solveHoles p readings (query::rest) with
    | none => rfl
    | some holes =>
      have fit := (solveHoles_sound result false).2
      have member := (TrailColumns.dead_ofZeros ..).mp (anchor_dead fit _ dark)
      obtain ⟨_,closed⟩ := OrderedCycles.WithState.solve_sound _ _ _ result
      cases holes with
      | nil => contradiction
      | cons head tail =>
        rw [← closingEdges_sources head head tail,← seamTriples_outgoing,List.map_map] at member
        obtain ⟨⟨a,b,c⟩,used,center⟩ := List.mem_map.mp member
        change b = residue p first at center
        have checked := (Bool.and_eq_true_iff.mp ((labelledCycle_iff _ _ head tail).mp closed a b c used)).2
        have off := List.all_eq_true.mp checked _ (List.mem_filter.mpr ⟨dark,beq_iff_eq.mpr center.symm⟩)
        have on := List.all_eq_true.mp checked _ (List.mem_filter.mpr ⟨bright,beq_iff_eq.mpr (same.symm.trans center.symm)⟩)
        have offBit : FifthMixedInterfaces.read .firstAtSix (edgeLabel a b) (edgeLabel b c) left = false :=
          beq_iff_eq.mp off
        have onBit : FifthMixedInterfaces.read .secondAtSeven (edgeLabel a b) (edgeLabel b c) left = true :=
          beq_iff_eq.mp on
        rw [FifthMixedInterfaces.second_read_filter] at onBit
        exact Bool.noConfusion ((Bool.and_eq_true_iff.mp onBit).1.symm.trans offBit)

theorem solveHoles_le (p : Nat) (readings : List ThreeLines.Reading) (requests : List Request) (row : Row p)
    (high : Bool) (fit : Fits readings requests row high) :
    ∃ holes, solveHoles p readings requests = some holes ∧ holes.length ≤ FrontInverse.zeroCount row := by
  cases requests with
  | nil => exact ThreeLines.solveHolesDirect_le p readings row (by simpa [augmented] using fit.1)
  | cons q rest =>
    let original := (List.finRange (p+1)).filter fun i => !row i
    let directory := cuts p readings (q::rest)
    let smaller := TrailColumns.compressAtCuts p directory original
    have exactRow : (SparseRow.ofZeros p original).alive = row := funext (SparseRow.alive_encode p row)
    have good := compress_fits readings (q::rest) original high (exactRow.symm ▸ fit)
    have zero : 0 ∈ directory := List.mem_append.mpr (.inl List.mem_cons_self)
    have sorted := TrailColumns.compressAtCuts_ordered directory original
    have within := TrailColumns.ordered_sublist smaller (candidates p readings (q::rest)) sorted
      (TrailColumns.candidatesAtCuts_ordered p directory) (TrailColumns.compressAtCuts_subset directory zero original)
    have dead := anchor_dead good q List.mem_cons_self
    have atLeastOne := (TrailColumns.dead_ofZeros ..).mp dead
    cases shape : smaller with
    | nil => rw [show TrailColumns.compressAtCuts p directory original = [] from shape] at atLeastOne; contradiction
    | cons head tail =>
      change smaller.Pairwise _ at sorted
      rw [shape] at sorted within
      change Fits readings (q::rest) (SparseRow.ofZeros p smaller).alive high at good
      rw [shape] at good
      obtain ⟨answer,chosen,bound⟩ := OrderedCycles.WithState.solve_le _ _ _ within
        ((cycle_fits readings (q::rest) head tail sorted high).mpr good)
      rw [← shape] at bound
      exact ⟨answer,chosen,Nat.le_trans bound (TrailColumns.compressAtCuts_length directory original)⟩

/-- Construction returns a sparse periodic program exactly when the observations admit a common seed. -/
def compile (p : Nat) (origin : Int) (readings : List ThreeLines.Reading) (requests : List Request) :
    Option (FrontProgram p) :=
  (solveHoles p readings requests).map fun holes => ⟨SparseRow.ofZeros p holes,origin,0⟩

theorem compile_complete (p : Nat) (origin : Int) (readings : List ThreeLines.Reading) (requests : List Request)
    (high : Bool) :
    (compile p origin readings requests).isSome = true ↔ ∃ row : Row p, Fits readings requests row high := by
  constructor
  · intro success
    obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp success
    obtain ⟨holes,chosen,_⟩ := Option.map_eq_some'.mp hit
    exact ⟨_,(solveHoles_sound chosen high).2⟩
  · rintro ⟨row,fit⟩
    obtain ⟨holes,chosen,_⟩ := solveHoles_le p readings requests row high fit
    simp [compile,chosen]

theorem compile_optimal {p : Nat} {origin : Int} {readings : List ThreeLines.Reading} {requests : List Request}
    {program : FrontProgram p} (hit : compile p origin readings requests = some program) (row : Row p)
    (high : Bool) (fit : Fits readings requests row high) :
    FrontInverse.zeroCount program.row.alive ≤ FrontInverse.zeroCount row := by
  obtain ⟨holes,chosen,rfl⟩ := Option.map_eq_some'.mp hit
  obtain ⟨other,found,bound⟩ := solveHoles_le p readings requests row high fit
  rw [TrailColumns.zeroCount_exact holes (solveHoles_sound chosen high).1,Option.some.inj (chosen.symm.trans found)]
  exact bound

theorem compile_physical {p : Nat} {origin : Int} {readings : List ThreeLines.Reading} {requests : List Request}
    {program : FrontProgram p} (hit : compile p origin readings requests = some program) (high : Bool) :
    (∀ q ∈ readings, evolve (planarRule high) q.age program.initial (q.site origin) = q.live) ∧
    (∀ q ∈ requests, program.row.alive (residue p q.anchor) = false ∧
      evolve (planarRule high) q.age program.initial (q.site origin) = q.live) := by
  obtain ⟨holes,chosen,rfl⟩ := Option.map_eq_some'.mp hit
  have fit := (fits_iff _ _ _ high).mp (solveHoles_sound chosen high).2
  constructor
  · intro q used
    rw [FrontProgram.initial,← q.readFor_physical _ (ruleChoice high),← q.rules_agree _ (ruleChoice high)]
    exact fit.1 q used
  · intro q used
    obtain ⟨dead,value⟩ := fit.2 q used
    refine ⟨dead,?_⟩
    let seed := fun y => (SparseRow.ofZeros p holes).alive (residue p y)
    change (fifthReplay (planarRule high) seed q.age).2 q.column = _ at value
    cases upper : q.upper
    · rw [fifth_exact _ (ruleChoice high) seed origin q.age q.column] at value
      simpa [Request.site,Request.column,Request.age,FifthMixedInterfaces.Observation.site,upper,FrontProgram.initial] using value
    · rw [fifth_above _ (ruleChoice high) seed origin q.age q.column] at value
      simpa [Request.site,Request.column,Request.age,FifthMixedInterfaces.Observation.site,upper,FrontProgram.initial] using value

open OrderedRangeFold (Interval taggedAt)

private def labelBands (start : Fin (p+1)) : List (Interval × Fin 6) :=
  [(⟨start.val+1,start.val+4⟩,0),(⟨start.val+4,start.val+6⟩,1),
    (⟨start.val+6,start.val+7⟩,2),(⟨start.val+7,start.val+8⟩,3),
    (⟨start.val+8,start.val+9⟩,4),(⟨start.val+9,p+1⟩,5)]

private theorem labelBands_ordered (start : Fin (p+1)) :
    (labelBands start).Pairwise (fun a b => a.1.hi ≤ b.1.lo) := by
  simp [labelBands] <;> omega

private theorem labelBands_exact (start stop : Fin (p+1)) (forward : start.val < stop.val) :
    taggedAt (labelBands start) stop.val = some (label (Gap.mk start stop).width) := by
  have growing : start.val ≤ stop.val := Nat.le_of_lt forward
  have distinct : start ≠ stop := fun eq => Nat.ne_of_lt forward (congrArg Fin.val eq)
  have width : (Gap.mk start stop).width = stop.val-start.val := by simp [Gap.width,distinct,TrailColumns.clockwise,growing]
  have below := stop.isLt
  rw [width,OrderedRangeFold.taggedAt_eq_some (labelBands_ordered start)]
  by_cases short : stop.val-start.val < 4
  · refine ⟨⟨start.val+1,start.val+4⟩,by simp [labelBands,label,short],?_⟩
    simp [Interval.contains] <;> omega
  by_cases middle : stop.val-start.val < 6
  · refine ⟨⟨start.val+4,start.val+6⟩,by simp [labelBands,label,short,middle],?_⟩
    simp [Interval.contains] <;> omega
  by_cases five : stop.val-start.val < 7
  · refine ⟨⟨start.val+6,start.val+7⟩,by simp [labelBands,label,short,middle,five],?_⟩
    simp [Interval.contains] <;> omega
  by_cases six : stop.val-start.val < 8
  · refine ⟨⟨start.val+7,start.val+8⟩,by simp [labelBands,label,short,middle,five,six],?_⟩
    simp [Interval.contains] <;> omega
  by_cases seven : stop.val-start.val < 9
  · refine ⟨⟨start.val+8,start.val+9⟩,by simp [labelBands,label,short,middle,five,six,seven],?_⟩
    simp [Interval.contains] <;> omega
  · refine ⟨⟨start.val+9,p+1⟩,by simp [labelBands,label,short,middle,five,six,seven],?_⟩
    simp [Interval.contains] <;> omega

private def rangeLayout (p : Nat) : SeamRanges.Layout p 6 :=
  ⟨label,labelBands,labelBands_ordered,labelBands_exact⟩

def solveHolesByRanges (p : Nat) (readings : List ThreeLines.Reading) (requests : List Request) :
    Option (List (Fin (p+1))) :=
  match requests with
  | [] => ThreeLines.solveHolesDirect p readings
  | _::_ => SeamRanges.solve (rangeLayout p) (candidates p readings requests) (augmented readings requests) (permits requests)

theorem solveHolesByRanges_exact (p : Nat) (readings : List ThreeLines.Reading) (requests : List Request) :
    solveHolesByRanges p readings requests = solveHoles p readings requests := by
  cases requests with
  | nil => rfl
  | cons q rest => exact SeamRanges.solve_exact _ _ _ _ (TrailColumns.candidatesAtCuts_ordered p _)

def compileByRanges (p : Nat) (origin : Int) (readings : List ThreeLines.Reading) (requests : List Request) :
    Option (FrontProgram p) :=
  (solveHolesByRanges p readings requests).map fun holes => ⟨SparseRow.ofZeros p holes,origin,0⟩

theorem compileByRanges_exact (p : Nat) (origin : Int) (readings : List ThreeLines.Reading) (requests : List Request) :
    compileByRanges p origin readings requests = compile p origin readings requests := by
  simp only [compileByRanges,solveHolesByRanges_exact,compile]

end CVLab.PeriodicColumns.FifthMixedInverse
