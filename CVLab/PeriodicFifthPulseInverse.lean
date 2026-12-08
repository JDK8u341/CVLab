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

end CVLab.PeriodicColumns.FifthPulseInverse
