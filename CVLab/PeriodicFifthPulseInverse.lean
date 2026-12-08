import CVLab.PeriodicFifthInterfaces
import CVLab.PeriodicThreeLines

namespace CVLab.PeriodicColumns.FifthPulseInverse

open TrailColumns (Gap)
open FifthInterfaces (GapClass classify pulse sideClass sideClass_before sideClass_after sideClass_pulse)
open OrderedCycles.WithState (closingEdges)

/-- Require an initial hole at `column` and prescribe its fifth-line bit at age five. -/
structure Request where
  column : Int
  live : Bool
  upper : Bool := false

def Request.seedReading (q : Request) : ThreeLines.Reading :=
  .outer ⟨q.column,⟨0,false,false,false⟩⟩

def Request.site (q : Request) (origin : Int) : Point :=
  (q.column,if q.upper then origin+1 else origin-1)

private def augmented (readings : List ThreeLines.Reading) (requests : List Request) :=
  readings ++ requests.map Request.seedReading

private theorem seedReading_exact (q : Request) (row : Row p) :
    q.seedReading.readFor life row = row (residue p q.column) := by
  change leadingRow row 0 q.column = _
  apply Bool.eq_iff_iff.mpr
  rw [leadingRow_iff]
  exact ⟨fun all => all _ (by omega) (by omega),fun bit z lo hi => by rwa [show z = q.column by omega]⟩

def Fits (readings : List ThreeLines.Reading) (requests : List Request) (row : Row p) : Prop :=
  ThreeLines.Fits (augmented readings requests) row ∧
  ∀ q ∈ requests, fifthPulse (fun x => row (residue p x)) q.column = q.live

theorem fits_iff (readings : List ThreeLines.Reading) (requests : List Request) (row : Row p) (high : Bool) :
    Fits readings requests row ↔ ThreeLines.Fits readings row ∧
      ∀ q ∈ requests, row (residue p q.column) = false ∧
        (fifthReplay (planarRule high) (fun x => row (residue p x)) 5).2 q.column = q.live := by
  let seed := fun x => row (residue p x)
  constructor
  · rintro ⟨first,pulses⟩
    refine ⟨fun q used => first q (List.mem_append.mpr (.inl used)),?_⟩
    intro q used
    have dead := first q.seedReading (List.mem_append.mpr (.inr (List.mem_map_of_mem used)))
    rw [seedReading_exact] at dead
    exact ⟨dead,(fifth_hole_birth high seed q.column dead).trans (pulses q used)⟩
  · rintro ⟨first,pulses⟩
    refine ⟨?_,?_⟩
    · intro q used
      rcases List.mem_append.mp used with ordinary | forcing
      · exact first q ordinary
      · obtain ⟨request,listed,rfl⟩ := List.mem_map.mp forcing
        exact (seedReading_exact request row).trans (pulses request listed).1
    · intro q used
      have ⟨dead,hit⟩ := pulses q used
      exact (fifth_hole_birth high seed q.column dead).symm.trans hit

private def code : GapClass → Fin 3
  | .short => 0 | .middle => 1 | .long => 2

private def kind (state : Fin 3) : GapClass :=
  if state.val = 0 then .short else if state.val = 1 then .middle else .long

private theorem kind_code (value : GapClass) : kind (code value) = value := by cases value <;> rfl

private def permits (requests : List Request) (a : Fin (p+1)) (value : Bool) : Bool :=
  requests.all fun q => if residue p q.column = a then value == q.live else true

private def step (readings : List ThreeLines.Reading) (requests : List Request) (a b : Fin (p+1))
    (incoming : Fin 3) : Option (Fin 3) :=
  let outgoing := classify (Gap.mk a b).width
  if ThreeLines.allows (augmented readings requests) a b && permits requests a (pulse (kind incoming) outgoing)
    then some (code outgoing) else none

private def coordinate (i : Fin (p+1)) : Int := i.val

private theorem residue_coordinate (i : Fin (p+1)) : residue p (coordinate i) = i := by
  apply Fin.ext
  apply Int.ofNat.inj
  change (↑(residue p (coordinate i)).val : Int) = i.val
  have bound := i.isLt
  rw [residue_value,Int.emod_eq_of_lt] <;> unfold coordinate <;> omega

private theorem pulse_residue (row : Row p) (x : Int) :
    fifthPulse (fun z => row (residue p z)) (coordinate (residue p x)) =
      fifthPulse (fun z => row (residue p z)) x := by
  have shifted (offset : Int) : residue p (coordinate (residue p x)+offset) = residue p (x+offset) := by
    apply Fin.ext
    apply Int.ofNat.inj
    change (↑(residue p (coordinate (residue p x)+offset)).val : Int) = ↑(residue p (x+offset)).val
    simp only [residue_value,coordinate]
    exact Int.emod_add_emod ..
  have side (direction : Int) (far : Bool) :
      holeSide (fun z => row (residue p z)) (coordinate (residue p x)) direction far =
        holeSide (fun z => row (residue p z)) x direction far := by
    simp only [holeSide,rowErode,Int.sub_eq_add_neg,Int.add_assoc,shifted]
  simp only [fifthPulse,side]

private theorem walk_iff_all {α : Type} (check : α → α → Bool) (finish start : α) (rest : List α) :
    OrderedCycles.Walk check finish start rest ↔ ∀ a b, (a,b) ∈ closingEdges finish start rest → check a b = true := by
  induction rest generalizing start with
  | nil => simp [OrderedCycles.Walk,closingEdges,Prod.mk.injEq]
  | cons next rest ih =>
    rw [OrderedCycles.Walk,ih]
    simp only [closingEdges,List.mem_cons,Prod.mk.injEq]
    constructor
    · rintro ⟨first,after⟩ a b (⟨rfl,rfl⟩ | used)
      · exact first
      · exact after a b used
    · exact fun all => ⟨all _ _ (.inl ⟨rfl,rfl⟩),fun a b used => all a b (.inr used)⟩

private theorem closingEdges_sources {α : Type} (finish start : α) (rest : List α) :
    (closingEdges finish start rest).map Prod.fst = start::rest := by
  induction rest generalizing start with
  | nil => rfl
  | cons next rest ih => simp only [closingEdges,List.map_cons,ih next]

theorem cycle_fits (readings : List ThreeLines.Reading) (requests : List Request) (head : Fin (p+1))
    (rest : List (Fin (p+1))) (ordered : (head::rest).Pairwise (fun a b => a.val < b.val)) :
    OrderedCycles.WithState.Cycle (step readings requests) (head::rest) ↔
      Fits readings requests (SparseRow.ofZeros p (head::rest)).alive := by
  let row := (SparseRow.ofZeros p (head::rest)).alive
  let seed := fun x => row (residue p x)
  let stateAt (a : Fin (p+1)) := code (sideClass seed (coordinate a) true)
  let checked (a b : Fin (p+1)) := ThreeLines.allows (augmented readings requests) a b &&
    permits requests a (fifthPulse seed (coordinate a))
  have labels (a b : Fin (p+1)) (used : (a,b) ∈ closingEdges head head rest) :
      classify (Gap.mk a b).width = sideClass seed (coordinate b) true ∧
      classify (Gap.mk a b).width = sideClass seed (coordinate a) false := by
    have clear := TrailColumns.ringGaps_clear (head::rest) ordered ⟨a,b⟩
      (TrailColumns.closingEdges_mem_ringGaps head a b rest used)
    exact ⟨(sideClass_before _ row _ (residue_coordinate b) clear).symm,
      (sideClass_after _ row _ (residue_coordinate a) clear).symm⟩
  have destination (a b : Fin (p+1)) (used : (a,b) ∈ closingEdges head head rest) (s t : Fin 3)
      (hit : step readings requests a b s = some t) : t = stateAt b := by
    unfold step at hit
    dsimp only at hit
    split at hit
    · rw [← Option.some.inj hit,(labels a b used).1]
    · contradiction
  have condition (a b : Fin (p+1)) (used : (a,b) ∈ closingEdges head head rest) :
      step readings requests a b (stateAt a) = if checked a b then some (stateAt b) else none := by
    simp only [step,checked,stateAt,kind_code]
    rw [(labels a b used).2,sideClass_pulse,← (labels a b used).2,(labels a b used).1]
  have walk := OrderedCycles.WithState.walk_stateAt (step readings requests) stateAt checked head head rest condition
  have equivalence : OrderedCycles.WithState.Cycle (step readings requests) (head::rest) ↔
      OrderedCycles.Walk checked head head rest := by
    constructor
    · rintro ⟨initial,closed⟩
      have exactState := OrderedCycles.WithState.walk_finish_state _ stateAt head head initial initial rest destination closed
      exact walk.mp (exactState ▸ closed)
    · intro valid
      exact ⟨stateAt head,walk.mpr valid⟩
  rw [equivalence,walk_iff_all]
  constructor
  · intro all
    have edges := (walk_iff_all (ThreeLines.allows (augmented readings requests)) head head rest).mpr fun a b used => by
      have allowed := all a b used
      simp only [checked,Bool.and_eq_true] at allowed
      exact allowed.1
    have fits := (ThreeLines.cycle_fits _ _ ordered (by simp)).mp edges
    refine ⟨fits,?_⟩
    intro q used
    have dead := fits q.seedReading (List.mem_append.mpr (.inr (List.mem_map_of_mem used)))
    rw [seedReading_exact] at dead
    have member := (TrailColumns.dead_ofZeros ..).mp dead
    rw [← closingEdges_sources head head rest] at member
    obtain ⟨⟨a,b⟩,edge,atQ⟩ := List.mem_map.mp member
    have edgeOk := all a b edge
    simp only [checked,Bool.and_eq_true,permits,List.all_eq_true] at edgeOk
    have atRead := edgeOk.2 q used
    change a = residue p q.column at atQ
    simp only [atQ,if_true,beq_iff_eq] at atRead
    exact (pulse_residue row q.column).symm.trans atRead
  · rintro ⟨fits,pulses⟩ a b used
    have edges : OrderedCycles.Cycle (ThreeLines.allows (augmented readings requests)) (head::rest) :=
      (ThreeLines.cycle_fits _ _ ordered (by simp)).mpr fits
    have allowed := (walk_iff_all _ head head rest).mp edges a b used
    simp only [checked,Bool.and_eq_true,permits,List.all_eq_true]
    refine ⟨allowed,?_⟩
    intro q listed
    split
    · rename_i here
      rw [← here,pulse_residue,beq_iff_eq]
      exact pulses q listed
    · rfl

private def sampleCuts (p : Nat) (q : Request) : List Nat :=
  (List.range 11).flatMap fun (j : Nat) => TrailColumns.columnCuts p (q.column-5+(j : Int)) []

def cuts (p : Nat) (readings : List ThreeLines.Reading) (requests : List Request) : List Nat :=
  ThreeLines.directCuts p (augmented readings requests) ++ requests.flatMap (sampleCuts p)

def candidates (p : Nat) (readings : List ThreeLines.Reading) (requests : List Request) : List (Fin (p+1)) :=
  TrailColumns.candidatesAtCuts p (cuts p readings requests)

theorem candidates_length (p : Nat) (readings : List ThreeLines.Reading) (requests : List Request) :
    (candidates p readings requests).length ≤ 2*ThreeLines.cutBudget (augmented readings requests)+1+22*requests.length := by
  have sampleSize (q : Request) : (sampleCuts p q).length ≤ 22 := by
    change 22 ≤ 22
    omega
  have samples (qs : List Request) : (qs.flatMap (sampleCuts p)).length ≤ 22*qs.length := by
    induction qs with
    | nil => simp
    | cons q qs ih =>
      have head := sampleSize q
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  have core := ThreeLines.directCuts_length p (augmented readings requests)
  have span := samples requests
  exact Nat.le_trans (TrailColumns.candidatesAtCuts_length p _) (by simp only [cuts,List.length_append]; omega)

private theorem pulse_congr (a b : Int → Bool) (x : Int)
    (same : ∀ z, x-5 ≤ z → z ≤ x+5 → a z = b z) : fifthPulse a x = fifthPulse b x := by
  have side (direction : Int) (atSide : direction = -1 ∨ direction = 1) (far : Bool) :
      holeSide a x direction far = holeSide b x direction far := by
    cases far <;> rcases atSide with rfl | rfl <;> unfold holeSide rowErode <;>
      simp only [Bool.false_eq_true,if_false,if_true] <;>
      rw [same (_-1) (by omega) (by omega),same (x+_) (by omega) (by omega),same (_+1) (by omega) (by omega)]
  rw [fifthPulse,fifthPulse,side (-1) (.inl rfl),side 1 (.inr rfl),side (-1) (.inl rfl),side 1 (.inr rfl)]

private theorem compress_fits (readings : List ThreeLines.Reading) (requests : List Request)
    (holes : List (Fin (p+1))) (fit : Fits readings requests (SparseRow.ofZeros p holes).alive) :
    Fits readings requests (SparseRow.ofZeros p (TrailColumns.compressAtCuts p (cuts p readings requests) holes)).alive := by
  let directory := cuts p readings requests
  let row := (SparseRow.ofZeros p holes).alive
  let small := (SparseRow.ofZeros p (TrailColumns.compressAtCuts p directory holes)).alive
  refine ⟨?_,?_⟩
  · intro q used
    have includes : TrailColumns.columnCuts p q.column q.test.thresholds ⊆ directory := by
      intro c hit
      exact List.mem_append.mpr (.inl (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨q,used,hit⟩)))
    have stable := TrailColumns.compressAtCuts_test directory q.test q.column holes includes
    simp only [TrailColumns.BranchTest.sparse,q.test_exact life (.inl rfl) _ _ (TrailInverse.Branch.ofSparse _ _).property] at stable
    exact stable.trans (fit.1 q used)
  · intro q used
    have values (z : Int) (low : q.column-5 ≤ z) (high : z ≤ q.column+5) :
        small (residue p z) = row (residue p z) := by
      let j := (z-(q.column-5)).toNat
      have within : j ∈ List.range 11 := List.mem_range.mpr (by dsimp [j]; omega)
      have lifted : z = q.column-5+(j : Int) := by dsimp [j]; omega
      have includes : TrailColumns.columnCuts p z [] ⊆ directory := by
        intro c hit
        apply List.mem_append.mpr
        apply Or.inr
        apply List.mem_flatMap.mpr
        refine ⟨q,used,List.mem_flatMap.mpr ⟨j,within,?_⟩⟩
        rwa [← lifted]
      exact TrailColumns.compressAtCuts_alive directory (residue p z) holes
        (includes (by simp [TrailColumns.columnCuts])) (includes (by simp [TrailColumns.columnCuts]))
    exact (pulse_congr _ _ q.column values).trans (fit.2 q used)

/-- A nonempty pulse batch forces a nonempty ring. The zero-request case reuses the four-line solver. -/
def solveHoles (p : Nat) (readings : List ThreeLines.Reading) (requests : List Request) : Option (List (Fin (p+1))) :=
  match requests with
  | [] => ThreeLines.solveHolesDirect p readings
  | _::_ => OrderedCycles.WithState.solve (step readings requests) (candidates p readings requests)

theorem solveHoles_sound {p : Nat} {readings : List ThreeLines.Reading} {requests : List Request} {holes : List (Fin (p+1))}
    (hit : solveHoles p readings requests = some holes) :
    holes.Pairwise (fun a b => a.val < b.val) ∧ Fits readings requests (SparseRow.ofZeros p holes).alive := by
  cases requests with
  | nil =>
    obtain ⟨ordered,fit⟩ := ThreeLines.solveHolesDirect_sound hit
    exact ⟨ordered,by simpa [Fits,augmented] using fit⟩
  | cons q rest =>
    obtain ⟨within,closed⟩ := OrderedCycles.WithState.solve_sound _ _ _ hit
    have sorted := (TrailColumns.candidatesAtCuts_ordered p (cuts p readings (q::rest))).sublist within
    cases holes with
    | nil => contradiction
    | cons head tail => exact ⟨sorted,(cycle_fits readings (q::rest) head tail sorted).mp closed⟩

theorem solveHoles_le (p : Nat) (readings : List ThreeLines.Reading) (requests : List Request) (row : Row p)
    (fit : Fits readings requests row) :
    ∃ holes, solveHoles p readings requests = some holes ∧ holes.length ≤ FrontInverse.zeroCount row := by
  cases requests with
  | nil => exact ThreeLines.solveHolesDirect_le p readings row (by simpa [augmented] using fit.1)
  | cons q rest =>
    let original := (List.finRange (p+1)).filter fun i => !row i
    let directory := cuts p readings (q::rest)
    let smaller := TrailColumns.compressAtCuts p directory original
    have exactRow : (SparseRow.ofZeros p original).alive = row := funext (SparseRow.alive_encode p row)
    have good := compress_fits readings (q::rest) original (exactRow.symm ▸ fit)
    have zero : 0 ∈ directory := List.mem_append.mpr (.inl List.mem_cons_self)
    have sorted := TrailColumns.compressAtCuts_ordered directory original
    have within := TrailColumns.ordered_sublist smaller (candidates p readings (q::rest)) sorted
      (TrailColumns.candidatesAtCuts_ordered p directory) (TrailColumns.compressAtCuts_subset directory zero original)
    have dead := good.1 q.seedReading (List.mem_append.mpr (.inr (List.mem_map_of_mem List.mem_cons_self)))
    rw [seedReading_exact] at dead
    have atLeastOne := (TrailColumns.dead_ofZeros ..).mp dead
    cases shape : smaller with
    | nil => rw [show TrailColumns.compressAtCuts p directory original = [] from shape] at atLeastOne; contradiction
    | cons head tail =>
      change smaller.Pairwise _ at sorted
      rw [shape] at sorted within
      change Fits readings (q::rest) (SparseRow.ofZeros p smaller).alive at good
      rw [shape] at good
      obtain ⟨answer,chosen,bound⟩ := OrderedCycles.WithState.solve_le _ _ _ within
        ((cycle_fits readings (q::rest) head tail sorted).mpr good)
      rw [← shape] at bound
      exact ⟨answer,chosen,Nat.le_trans bound (TrailColumns.compressAtCuts_length directory original)⟩

def compile (p : Nat) (origin : Int) (readings : List ThreeLines.Reading) (requests : List Request) : Option (FrontProgram p) :=
  (solveHoles p readings requests).map fun holes => ⟨SparseRow.ofZeros p holes,origin,0⟩

theorem compile_complete (p : Nat) (origin : Int) (readings : List ThreeLines.Reading) (requests : List Request) :
    (compile p origin readings requests).isSome = true ↔ ∃ row : Row p, Fits readings requests row := by
  constructor
  · intro admitted
    obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp admitted
    obtain ⟨holes,chosen,_⟩ := Option.map_eq_some'.mp hit
    exact ⟨_,(solveHoles_sound chosen).2⟩
  · rintro ⟨row,fit⟩
    obtain ⟨holes,chosen,_⟩ := solveHoles_le p readings requests row fit
    simp [compile,chosen]

theorem compile_optimal {p : Nat} {origin : Int} {readings : List ThreeLines.Reading} {requests : List Request}
    {program : FrontProgram p} (hit : compile p origin readings requests = some program) (row : Row p)
    (fit : Fits readings requests row) : FrontInverse.zeroCount program.row.alive ≤ FrontInverse.zeroCount row := by
  obtain ⟨holes,chosen,rfl⟩ := Option.map_eq_some'.mp hit
  obtain ⟨other,found,bound⟩ := solveHoles_le p readings requests row fit
  rw [TrailColumns.zeroCount_exact holes (solveHoles_sound chosen).1,Option.some.inj (chosen.symm.trans found)]
  exact bound

theorem compile_physical {p : Nat} {origin : Int} {readings : List ThreeLines.Reading} {requests : List Request}
    {program : FrontProgram p} (hit : compile p origin readings requests = some program) (high : Bool) :
    (∀ q ∈ readings, evolve (planarRule high) q.age program.initial (q.site origin) = q.live) ∧
    (∀ q ∈ requests, program.row.alive (residue p q.column) = false ∧
      evolve (planarRule high) 5 program.initial (q.site origin) = q.live) := by
  obtain ⟨holes,chosen,rfl⟩ := Option.map_eq_some'.mp hit
  have fit := (fits_iff _ _ _ high).mp (solveHoles_sound chosen).2
  constructor
  · intro q used
    rw [FrontProgram.initial,← q.readFor_physical _ (ruleChoice high),← q.rules_agree _ (ruleChoice high)]
    exact fit.1 q used
  · intro q used
    obtain ⟨dead,replay⟩ := fit.2 q used
    refine ⟨dead,?_⟩
    let seed := fun z => (SparseRow.ofZeros p holes).alive (residue p z)
    cases side : q.upper
    · have physical := fifth_exact (planarRule high) (ruleChoice high) seed origin 5 q.column
      rw [physical] at replay
      simpa [Request.site,side,FrontProgram.initial,show origin-5+4 = origin-1 by omega] using replay
    · have physical := fifth_above (planarRule high) (ruleChoice high) seed origin 5 q.column
      rw [physical] at replay
      simpa [Request.site,side,FrontProgram.initial,show origin+5-4 = origin+1 by omega] using replay

open OrderedRangeFold (Interval taggedAt)

private def clip (lo hi : Nat) (source : List Interval) : List Interval :=
  source.filterMap fun original =>
    let left := max lo original.lo
    let right := min hi original.hi
    if left < right then some ⟨left,right⟩ else none

private theorem clip_sub (lo hi : Nat) (source : List Interval) (piece : Interval) (used : piece ∈ clip lo hi source) :
    ∃ original ∈ source, original.lo ≤ piece.lo ∧ piece.hi ≤ original.hi ∧ lo ≤ piece.lo ∧ piece.hi ≤ hi := by
  obtain ⟨original,listed,entry⟩ := List.mem_filterMap.mp used
  dsimp only at entry
  split at entry
  · cases Option.some.inj entry
    exact ⟨original,listed,Nat.le_max_right ..,Nat.min_le_right ..,Nat.le_max_left ..,Nat.min_le_left ..⟩
  · contradiction

private theorem clip_ordered (lo hi : Nat) (source : List Interval)
    (ordered : source.Pairwise (fun a b => a.hi ≤ b.lo)) : (clip lo hi source).Pairwise (fun a b => a.hi ≤ b.lo) := by
  induction source with
  | nil => exact .nil
  | cons first rest ih =>
    have tail := ih (List.pairwise_cons.mp ordered).2
    by_cases present : max lo first.lo < min hi first.hi
    · have shape : clip lo hi (first::rest) = ⟨max lo first.lo,min hi first.hi⟩ :: clip lo hi rest := by
        simp only [clip,List.filterMap_cons,if_pos present]
      rw [shape,List.pairwise_cons]
      refine ⟨?_,tail⟩
      intro b used
      obtain ⟨original,listed,below,_,_⟩ := clip_sub lo hi rest b used
      exact Nat.le_trans (Nat.min_le_right ..) (Nat.le_trans (List.rel_of_pairwise_cons ordered listed) below)
    · have shape : clip lo hi (first::rest) = clip lo hi rest := by
        simp only [clip,List.filterMap_cons,if_neg present]
      rwa [shape]

private theorem clip_covers (lo hi : Nat) (source : List Interval) (key : Nat) :
    (clip lo hi source).any (·.contains key) = true ↔
      source.any (·.contains key) = true ∧ lo ≤ key ∧ key < hi := by
  simp only [List.any_eq_true,Interval.contains,decide_eq_true_eq]
  constructor
  · rintro ⟨piece,used,inside⟩
    obtain ⟨original,listed,a,b,c,d⟩ := clip_sub lo hi source piece used
    exact ⟨⟨original,listed,by omega⟩,by omega⟩
  · rintro ⟨⟨span,used,inside⟩,lower,upper⟩
    let cut : Interval := ⟨max lo span.lo,min hi span.hi⟩
    have low : cut.lo ≤ key := Nat.max_le.mpr ⟨lower,inside.1⟩
    have high : key < cut.hi := Nat.lt_min.mpr ⟨upper,inside.2⟩
    refine ⟨cut,List.mem_filterMap.mpr ⟨span,used,?_⟩,low,high⟩
    exact if_pos (Nat.lt_of_le_of_lt low high)

private def taggedBand (lo hi : Nat) (tag : Fin 3) (enabled : Bool) (source : List Interval) : List (Interval × Fin 3) :=
  if enabled then (clip lo hi source).map (·,tag) else []

private theorem taggedBand_sub (lo hi : Nat) (tag : Fin 3) (enabled : Bool) (source : List Interval)
    (pair : Interval × Fin 3) (used : pair ∈ taggedBand lo hi tag enabled source) :
    lo ≤ pair.1.lo ∧ pair.1.hi ≤ hi := by
  cases enabled <;> simp only [taggedBand,if_true,if_false,Bool.false_eq_true,List.not_mem_nil] at used
  obtain ⟨piece,listed,rfl⟩ := List.mem_map.mp used
  obtain ⟨_,_,_,_,lower,upper⟩ := clip_sub lo hi source piece listed
  exact ⟨lower,upper⟩

private theorem taggedBand_ordered (lo hi : Nat) (tag : Fin 3) (enabled : Bool) (source : List Interval)
    (ordered : source.Pairwise (fun a b => a.hi ≤ b.lo)) :
    (taggedBand lo hi tag enabled source).Pairwise (fun a b => a.1.hi ≤ b.1.lo) := by
  cases enabled
  · exact .nil
  · exact (clip_ordered lo hi source ordered).map _ (fun _ _ h => h)

private theorem taggedBand_length (lo hi : Nat) (tag : Fin 3) (enabled : Bool) (source : List Interval) :
    (taggedBand lo hi tag enabled source).length ≤ source.length := by
  cases enabled
  · simp [taggedBand]
  · simpa only [taggedBand,if_true,List.length_map,clip] using List.length_filterMap_le _ source

private theorem taggedBand_covers (lo hi : Nat) (tag state : Fin 3) (enabled : Bool) (source : List Interval) (key : Nat) :
    (∃ span, (span,state) ∈ taggedBand lo hi tag enabled source ∧ span.contains key = true) ↔
      state = tag ∧ enabled = true ∧ source.any (·.contains key) = true ∧ lo ≤ key ∧ key < hi := by
  cases enabled
  · simp [taggedBand]
  · simp only [taggedBand,if_true,List.mem_map,Prod.mk.injEq,and_true,true_and]
    constructor
    · rintro ⟨_,⟨span,used,rfl,rfl⟩,hit⟩
      exact ⟨rfl,(clip_covers lo hi source key).mp (List.any_eq_true.mpr ⟨span,used,hit⟩)⟩
    · rintro ⟨rfl,fit⟩
      obtain ⟨span,used,hit⟩ := List.any_eq_true.mp ((clip_covers lo hi source key).mpr fit)
      exact ⟨span,⟨span,used,rfl,rfl⟩,hit⟩

private def allowedBands (start : Fin (p+1)) (source : List Interval) (off on : Bool) (incoming : Fin 3) :
    List (Interval × Fin 3) :=
  let enabled (tag : GapClass) := if pulse (kind incoming) tag then on else off
  taggedBand (start.val+1) (start.val+4) 0 (enabled .short) source ++
    taggedBand (start.val+4) (start.val+6) 1 (enabled .middle) source ++
    taggedBand (start.val+6) (p+1) 2 (enabled .long) source

private theorem allowedBands_length (start : Fin (p+1)) (source : List Interval) (off on : Bool) (incoming : Fin 3) :
    (allowedBands start source off on incoming).length ≤ 3*source.length := by
  let enabled (tag : GapClass) := if pulse (kind incoming) tag then on else off
  have short := taggedBand_length (start.val+1) (start.val+4) 0 (enabled .short) source
  have middle := taggedBand_length (start.val+4) (start.val+6) 1 (enabled .middle) source
  have long := taggedBand_length (start.val+6) (p+1) 2 (enabled .long) source
  change (taggedBand _ _ 0 (enabled .short) source ++ taggedBand _ _ 1 (enabled .middle) source ++
    taggedBand _ _ 2 (enabled .long) source).length ≤ _
  simp only [List.length_append]
  omega

private theorem allowedBands_ordered (start : Fin (p+1)) (source : List Interval) (off on : Bool) (incoming : Fin 3)
    (ordered : source.Pairwise (fun a b => a.hi ≤ b.lo)) :
    (allowedBands start source off on incoming).Pairwise (fun a b => a.1.hi ≤ b.1.lo) := by
  simp only [allowedBands,List.pairwise_append]
  refine ⟨⟨taggedBand_ordered _ _ _ _ _ ordered,taggedBand_ordered _ _ _ _ _ ordered,?_⟩,
    taggedBand_ordered _ _ _ _ _ ordered,?_⟩
  · intro a used b found
    exact Nat.le_trans (taggedBand_sub _ _ _ _ _ a used).2 (taggedBand_sub _ _ _ _ _ b found).1
  · intro a used b found
    have lower := (taggedBand_sub _ _ _ _ _ b found).1
    rcases List.mem_append.mp used with earlier | later
    · have upper := (taggedBand_sub _ _ _ _ _ a earlier).2
      omega
    · exact Nat.le_trans (taggedBand_sub _ _ _ _ _ a later).2 lower

private theorem allowedBands_exact (start stop : Fin (p+1)) (source : List Interval) (off on : Bool) (incoming : Fin 3)
    (ordered : source.Pairwise (fun a b => a.hi ≤ b.lo)) (forward : start.val < stop.val) :
    taggedAt (allowedBands start source off on incoming) stop.val =
      let outgoing := classify (Gap.mk start stop).width
      if source.any (·.contains stop.val) && (if pulse (kind incoming) outgoing then on else off)
      then some (code outgoing) else none := by
  have distinct : start ≠ stop := fun eq => Nat.ne_of_lt forward (congrArg Fin.val eq)
  have growing : start.val ≤ stop.val := Nat.le_of_lt forward
  have width : (Gap.mk start stop).width = stop.val-start.val := by simp [Gap.width,distinct,TrailColumns.clockwise,growing]
  have below := stop.isLt
  have tagged (state : Fin 3) : taggedAt (allowedBands start source off on incoming) stop.val = some state ↔
      (if source.any (·.contains stop.val) &&
        (if pulse (kind incoming) (classify (stop.val-start.val)) then on else off)
        then some (code (classify (stop.val-start.val))) else none) = some state := by
    rw [OrderedRangeFold.taggedAt_eq_some (allowedBands_ordered start source off on incoming ordered)]
    simp only [allowedBands,List.mem_append,or_and_right,exists_or,taggedBand_covers]
    by_cases short : stop.val-start.val < 4
    · simp [classify,short,show start.val+1 ≤ stop.val by omega,show stop.val < start.val+4 by omega,
        show ¬ start.val+4 ≤ stop.val by omega,show ¬ start.val+6 ≤ stop.val by omega,code]
      split <;> simp_all [Bool.and_eq_true,and_comm,and_left_comm,and_assoc] <;>
        exact fun _ _ _ _ => eq_comm
    · by_cases middle : stop.val-start.val < 6
      · simp [classify,short,middle,show start.val+4 ≤ stop.val by omega,show stop.val < start.val+6 by omega,
          show ¬ stop.val < start.val+4 by omega,show ¬ start.val+6 ≤ stop.val by omega,code]
        split <;> simp_all [Bool.and_eq_true,and_comm,and_left_comm,and_assoc] <;>
          exact fun _ _ _ _ => eq_comm
      · simp [classify,short,middle,show start.val+6 ≤ stop.val by omega,below,
          show ¬ stop.val < start.val+4 by omega,show ¬ stop.val < start.val+6 by omega,code]
        split <;> simp_all [Bool.and_eq_true,and_comm,and_left_comm,and_assoc] <;>
          exact fun _ _ _ _ => eq_comm
  simp only [width]
  apply Option.ext
  exact tagged

private structure RangeRow (start : Fin (p+1)) (readings : List ThreeLines.Reading) where
  gap : ThreeLines.GapIndex start readings
  off : Bool
  on : Bool
  bands : Vector (List (Interval × Fin 3)) 3
  exactBands : ∀ state : Fin 3, bands[state.val] = allowedBands start gap.forward off on state

private def prepareRangeRow (start : Fin (p+1)) (readings : List ThreeLines.Reading) (requests : List Request) :
    RangeRow start (augmented readings requests) :=
  let gap := ThreeLines.GapIndex.prepare start (augmented readings requests)
  let off := permits requests start false
  let on := permits requests start true
  ⟨gap,off,on,Vector.ofFn (allowedBands start gap.forward off on),fun _ => Vector.getElem_ofFn ..⟩

private def RangeRow.step {start : Fin (p+1)} (row : RangeRow start readings) (stop : Fin (p+1))
    (incoming : Fin 3) : Option (Fin 3) :=
  let outgoing := classify (Gap.mk start stop).width
  if row.gap.allows stop && (if pulse (kind incoming) outgoing then row.on else row.off)
  then some (code outgoing) else none

private theorem prepareRangeRow_step (start stop : Fin (p+1)) (readings : List ThreeLines.Reading)
    (requests : List Request) (incoming : Fin 3) :
    (prepareRangeRow start readings requests).step stop incoming = step readings requests start stop incoming := by
  simp only [prepareRangeRow,RangeRow.step,step,ThreeLines.GapIndex.allows_exact]
  cases pulse (kind incoming) (classify (Gap.mk start stop).width) <;> rfl

private theorem RangeRow.ordered {start : Fin (p+1)} (row : RangeRow start readings) (incoming : Fin 3) :
    (row.bands[incoming.val]).Pairwise (fun a b => a.1.hi ≤ b.1.lo) := by
  rw [row.exactBands]
  exact allowedBands_ordered _ _ _ _ _ (ThreeLines.GapIndex.forward_ordered _)

private theorem RangeRow.bandCount {start : Fin (p+1)} (row : RangeRow start readings) (incoming : Fin 3) :
    row.bands[incoming.val].length ≤ 3*(row.gap.widths.size+1) := by
  rw [row.exactBands]
  exact Nat.le_trans (allowedBands_length _ _ _ _ _) (Nat.mul_le_mul_left 3 (ThreeLines.GapIndex.forward_length _))

private theorem RangeRow.forward {start : Fin (p+1)} (row : RangeRow start readings) (stop : Fin (p+1))
    (incoming : Fin 3) (forward : start.val < stop.val) :
    taggedAt row.bands[incoming.val] stop.val = row.step stop incoming := by
  rw [row.exactBands,RangeRow.step,allowedBands_exact _ _ _ _ _ _ (ThreeLines.GapIndex.forward_ordered _) forward,
    ThreeLines.GapIndex.forward_exact _ _ forward]

/-- Materialize each candidate's gap and tagged successor bands once, then share across searches. -/
private def solveFromRanges (pool : List (Fin (p+1))) (readings : List ThreeLines.Reading) (requests : List Request) :
    Option (List (Fin (p+1))) :=
  let prepared := pool.map fun start => (⟨start,prepareRangeRow start readings requests⟩ :
    Σ start : Fin (p+1), RangeRow start (augmented readings requests))
  (OrderedCycles.WithState.solveByRanges (fun a => a.1.val) (fun a b => a.2.step b.1)
    (fun a state => a.2.bands[state.val]) prepared).map (List.map Sigma.fst)

private theorem solveFromRanges_exact (pool : List (Fin (p+1))) (readings : List ThreeLines.Reading) (requests : List Request)
    (ordered : pool.Pairwise (fun a b => a.val < b.val)) :
    solveFromRanges pool readings requests = OrderedCycles.WithState.solve (step readings requests) pool := by
  let prep (start : Fin (p+1)) : Σ a : Fin (p+1), RangeRow a (augmented readings requests) :=
    ⟨start,prepareRangeRow start readings requests⟩
  change (OrderedCycles.WithState.solveByRanges (fun a => a.1.val) (fun a b => a.2.step b.1)
    (fun a state => a.2.bands[state.val]) (pool.map prep)).map (List.map Sigma.fst) = _
  have sorted : (pool.map prep).Pairwise (fun a b => a.1.val < b.1.val) := List.pairwise_map.mpr ordered
  rw [OrderedCycles.WithState.solveByRanges_exact _ _ _ _ sorted (fun a s => a.2.ordered s)
    (fun a b s before => a.2.forward b.1 s before)]
  let edge := fun (a b : Σ a : Fin (p+1), RangeRow a (augmented readings requests)) => a.2.step b.1
  rw [OrderedCycles.WithState.solve_map prep edge pool,Option.map_map]
  have erase (holes : List (Fin (p+1))) : (holes.map prep).map Sigma.fst = holes := by
    simp [List.map_map,Function.comp_def,prep]
  have project : List.map Sigma.fst ∘ List.map prep = id := funext erase
  rw [project,Option.map_id_fun]
  exact OrderedCycles.WithState.solve_congr _ _ _ fun a b state => prepareRangeRow_step a b readings requests state

def solveHolesByRanges (p : Nat) (readings : List ThreeLines.Reading) (requests : List Request) : Option (List (Fin (p+1))) :=
  match requests with
  | [] => ThreeLines.solveHolesDirect p readings
  | _::_ => solveFromRanges (candidates p readings requests) readings requests

theorem solveHolesByRanges_exact (p : Nat) (readings : List ThreeLines.Reading) (requests : List Request) :
    solveHolesByRanges p readings requests = solveHoles p readings requests := by
  cases requests with
  | nil => rfl
  | cons q rest => exact solveFromRanges_exact _ _ _ (TrailColumns.candidatesAtCuts_ordered p _)

def compileByRanges (p : Nat) (origin : Int) (readings : List ThreeLines.Reading) (requests : List Request) :
    Option (FrontProgram p) :=
  (solveHolesByRanges p readings requests).map fun holes => ⟨SparseRow.ofZeros p holes,origin,0⟩

theorem compileByRanges_exact (p : Nat) (origin : Int) (readings : List ThreeLines.Reading) (requests : List Request) :
    compileByRanges p origin readings requests = compile p origin readings requests := by
  simp only [compileByRanges,solveHolesByRanges_exact,compile]

end CVLab.PeriodicColumns.FifthPulseInverse
