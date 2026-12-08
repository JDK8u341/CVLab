import CVLab.PeriodicFifthEdgeInverse

namespace CVLab.PeriodicColumns.FifthEdgeAuto

open TrailColumns (Gap)
open FifthEdgeInverse (toward firstCell_side_exact)
open FifthPulseInverse (coordinate residue_coordinate residue_shift walk_iff_all closingEdges_sources)
open OrderedCycles.WithState (closingEdges)

/-- Prescribe the first interior bit on one side of a hole, with at least five initial live cells on that side. -/
structure Request where
  hole : Int
  live : Bool
  upper : Bool := false
  left : Bool := false

def Request.offset (q : Request) (distance : Int) : Int := toward q.hole q.left distance

def Request.site (q : Request) (origin : Int) : Point :=
  (q.offset 1,if q.upper then origin+2 else origin-2)

private def Request.seedReading (q : Request) : ThreeLines.Reading :=
  (FifthPulseInverse.Request.mk q.hole false false).seedReading

private def augmented (readings : List ThreeLines.Reading) (requests : List Request) : List ThreeLines.Reading :=
  readings ++ requests.flatMap fun q => [q.seedReading,
    .outer ⟨toward q.hole q.left 3,⟨2,false,true,false⟩⟩]

private theorem probe_zero (row : Row p) (x : Int) : leadingRow row 0 x = row (residue p x) := by
  apply Bool.eq_iff_iff.mpr
  rw [leadingRow_iff]
  exact ⟨fun all => all x (by omega) (by omega),fun bit z lo hi => by rwa [show z = x by omega]⟩

/-- The two extra columns needed for the age-six bit refine the old long arc class at width eight. -/
def label (width : Nat) : Fin 4 := if width < 4 then 0 else if width < 6 then 1 else if width < 8 then 2 else 3

private def tagClass (tag : Fin 4) : FifthInterfaces.GapClass :=
  if tag = 0 then .short else if tag = 1 then .middle else .long

private def tagBit (a b : Fin 4) (left : Bool) : Bool :=
  let bit := FifthInterfaces.pulse (tagClass a) (tagClass b)
  if (if left then a else b) = 3 then !bit else bit

private def side (row : Row p) (x : Int) (left : Bool) : Fin 4 :=
  match FifthInterfaces.sideClass (fun z => row (residue p z)) x left with
  | .short => 0
  | .middle => 1
  | .long => if leadingRow row 3 (toward x left 4) then 3 else 2

private theorem side_seven (gap : Gap p) (row : Row p) (clear : gap.Clear row) (left : Bool) (x : Int)
    (placed : residue p x = if left then gap.stop else gap.start) :
    leadingRow row 3 (toward x left 4) = decide (8 ≤ gap.width) := by
  have positive := gap.width_bounds.1
  apply Bool.eq_iff_iff.mpr
  rw [leadingRow_iff,decide_eq_true_eq]
  cases left
  · change residue p x = gap.start at placed
    have finish := gap.endpoint x placed
    constructor
    · intro fits
      apply Nat.le_of_not_gt
      intro tooShort
      have conflict := fits (x+gap.width) (by simp [toward]; omega) (by simp [toward]; omega)
      rw [finish,clear.2.1] at conflict
      contradiction
    · intro wide z lo hi
      simp only [toward,Bool.false_eq_true,if_false] at lo hi
      exact gap.open_live row clear x z placed (by omega) (by omega)
  · change residue p x = gap.stop at placed
    have first := gap.startpoint x placed
    constructor
    · intro fits
      apply Nat.le_of_not_gt
      intro tooShort
      have conflict := fits (x-gap.width) (by simp [toward]; omega) (by simp [toward]; omega)
      rw [first,clear.1] at conflict
      contradiction
    · intro wide z lo hi
      simp only [toward,if_true] at lo hi
      exact gap.open_live row clear (x-gap.width) z first (by omega) (by omega)

private theorem side_label (gap : Gap p) (row : Row p) (clear : gap.Clear row) (left : Bool) (x : Int)
    (placed : residue p x = if left then gap.stop else gap.start) :
    side row x left = label gap.width := by
  have seven := side_seven gap row clear left x placed
  have basic : FifthInterfaces.sideClass (fun z => row (residue p z)) x left = FifthInterfaces.classify gap.width := by
    cases left
    · exact FifthInterfaces.sideClass_after gap row x placed clear
    · exact FifthInterfaces.sideClass_before gap row x placed clear
  rw [side,basic,seven]
  by_cases short : gap.width < 4 <;> by_cases middle : gap.width < 6 <;> by_cases long : gap.width < 8 <;>
    simp [FifthInterfaces.classify,label,short,middle,long,show 8 ≤ gap.width ↔ ¬ gap.width < 8 by omega]

private theorem side_residue (row : Row p) (x : Int) (left : Bool) :
    side row (coordinate (residue p x)) left = side row x left := by
  let a := coordinate (residue p x)
  have equal (d : Int) : row (residue p (a+d)) = row (residue p (x+d)) := by rw [residue_shift]
  have onDir (direction : Int) (far : Bool) :
      holeSide (fun y => row (residue p y)) a direction far = holeSide (fun y => row (residue p y)) x direction far := by
    simp only [holeSide,rowErode,Int.sub_eq_add_neg,Int.add_assoc,equal]
  have guard : leadingRow row 3 (toward a left 4) = leadingRow row 3 (toward x left 4) := by
    apply Bool.eq_iff_iff.mpr
    simp only [leadingRow_iff]
    have centers : toward a left 4-a = toward x left 4-x := by cases left <;> simp [toward] <;> omega
    constructor
    · intro good z lo hi
      have hit := good (a+(z-x)) (by omega) (by omega)
      rw [equal,show x+(z-x) = z by omega] at hit
      exact hit
    · intro good z lo hi
      rw [show z = a+(z-a) by omega,equal]
      exact good (x+(z-a)) (by omega) (by omega)
  change side row a left = _
  simp only [side,FifthInterfaces.sideClass,onDir,guard]

private theorem bit_exact (q : Request) (row : Row p) (high : Bool)
    (hole : row (residue p q.hole) = false) (first : leadingRow row 2 (toward q.hole q.left 3) = true) :
    tagBit (side row q.hole true) (side row q.hole false) q.left =
      (fifthReplay (planarRule high) (fun y => row (residue p y)) 6).2 (toward q.hole q.left 1) := by
  let seed := fun y => row (residue p y)
  let wide := leadingRow row 3 (toward q.hole q.left 4)
  have actual := firstCell_side_exact row high q.hole q.left wide hole first rfl
  change _ = (fifthReplay (planarRule high) seed 6).2 (toward q.hole q.left 1)
  rw [actual]
  change _ = if wide then !fifthPulse seed q.hole else fifthPulse seed q.hole
  have nonShort : FifthInterfaces.sideClass seed q.hole q.left = .long := by
    have five := (leadingRow_iff row 2 _).mp first
    have equal (direction : Int) (same : direction = if q.left then -1 else 1) (far : Bool) :
        holeSide seed q.hole direction far = true := by
      subst direction
      cases side : q.left <;> cases far <;>
        simp only [holeSide,rowErode,side,if_true,if_false,Bool.false_eq_true,Bool.and_eq_true] <;>
        repeat' first | apply And.intro | apply five <;> simp [toward,side] <;> omega
    simp [FifthInterfaces.sideClass,seed,equal _ rfl false,equal _ rfl true]
  have base (left : Bool) : tagClass (side row q.hole left) = FifthInterfaces.sideClass seed q.hole left := by
    unfold side
    cases FifthInterfaces.sideClass seed q.hole left <;> simp [tagClass]
    split <;> decide
  have flip : ((if q.left then side row q.hole true else side row q.hole false) = 3) ↔ wide = true := by
    cases dir : q.left <;> simp only [dir,Bool.false_eq_true,if_true,if_false] at nonShort ⊢ <;>
      simp only [side,seed,nonShort,wide,dir] <;> cases leadingRow row 3 _ <;> decide
  simp only [tagBit,base,FifthInterfaces.sideClass_pulse,flip]

private theorem hasGuards (readings : List ThreeLines.Reading) (requests : List Request) (row : Row p)
    (fit : ThreeLines.Fits (augmented readings requests) row) (q : Request) (used : q ∈ requests) :
    row (residue p q.hole) = false ∧ leadingRow row 2 (toward q.hole q.left 3) = true := by
  have first := fit (q.seedReading)
    (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨q,used,List.mem_cons_self⟩)))
  change leadingRow row 0 q.hole = false at first
  rw [probe_zero] at first
  have live := fit (.outer ⟨toward q.hole q.left 3,⟨2,false,true,false⟩⟩)
    (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨q,used,by simp⟩)))
  exact ⟨first,live⟩

def Fits (readings : List ThreeLines.Reading) (requests : List Request) (row : Row p) : Prop :=
  ThreeLines.Fits (augmented readings requests) row ∧ ∀ q ∈ requests,
    (fifthReplay life (fun y => row (residue p y)) 6).2 (toward q.hole q.left 1) = q.live

private def permits (requests : List Request) (a : Fin (p+1)) (arriving departing : Fin 4) : Bool :=
  requests.all fun q => if residue p q.hole = a then tagBit arriving departing q.left == q.live else true

private def step (readings : List ThreeLines.Reading) (requests : List Request) (a b : Fin (p+1))
    (arriving : Fin 4) : Option (Fin 4) :=
  let departing := label (Gap.mk a b).width
  if ThreeLines.allows (augmented readings requests) a b && permits requests a arriving departing
  then some departing else none

private theorem cycle_fits (readings : List ThreeLines.Reading) (requests : List Request) (head : Fin (p+1))
    (rest : List (Fin (p+1))) (ordered : (head::rest).Pairwise (fun a b => a.val < b.val)) :
    OrderedCycles.WithState.Cycle (step readings requests) (head::rest) ↔
      Fits readings requests (SparseRow.ofZeros p (head::rest)).alive := by
  let row := (SparseRow.ofZeros p (head::rest)).alive
  let stateAt (a : Fin (p+1)) := side row (coordinate a) true
  let checked (a b : Fin (p+1)) := ThreeLines.allows (augmented readings requests) a b &&
    permits requests a (stateAt a) (side row (coordinate a) false)
  have labels (a b : Fin (p+1)) (used : (a,b) ∈ closingEdges head head rest) :
      label (Gap.mk a b).width = stateAt b ∧ label (Gap.mk a b).width = side row (coordinate a) false := by
    have clear := TrailColumns.ringGaps_clear (head::rest) ordered ⟨a,b⟩
      (TrailColumns.closingEdges_mem_ringGaps head a b rest used)
    exact ⟨(side_label _ row clear true _ (residue_coordinate b)).symm,
      (side_label _ row clear false _ (residue_coordinate a)).symm⟩
  have destination (a b : Fin (p+1)) (used : (a,b) ∈ closingEdges head head rest) (s t : Fin 4)
      (hit : step readings requests a b s = some t) : t = stateAt b := by
    unfold step at hit
    dsimp only at hit
    split at hit
    · exact (Option.some.inj hit).symm.trans (labels a b used).1
    · contradiction
  have condition (a b : Fin (p+1)) (used : (a,b) ∈ closingEdges head head rest) :
      step readings requests a b (stateAt a) = if checked a b then some (stateAt b) else none := by
    have accepted : (ThreeLines.allows (augmented readings requests) a b &&
        permits requests a (stateAt a) (label (Gap.mk a b).width)) = checked a b := by
      rw [(labels a b used).2]
    simp only [step]
    rw [accepted,(labels a b used).1]
  have walk := OrderedCycles.WithState.walk_stateAt (step readings requests) stateAt checked head head rest condition
  have equivalence : OrderedCycles.WithState.Cycle (step readings requests) (head::rest) ↔
      OrderedCycles.Walk checked head head rest := by
    constructor
    · rintro ⟨initial,closed⟩
      have exactState := OrderedCycles.WithState.walk_finish_state _ stateAt head head initial initial rest destination closed
      exact walk.mp (exactState ▸ closed)
    · exact fun valid => ⟨stateAt head,walk.mpr valid⟩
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
    obtain ⟨dead,first⟩ := hasGuards readings requests row fits q used
    have member := (TrailColumns.dead_ofZeros ..).mp dead
    rw [← closingEdges_sources head head rest] at member
    obtain ⟨⟨a,b⟩,edge,atQ⟩ := List.mem_map.mp member
    have edgeOk := all a b edge
    simp only [checked,Bool.and_eq_true,permits,List.all_eq_true] at edgeOk
    have atRead := edgeOk.2 q used
    change a = residue p q.hole at atQ
    simp only [stateAt,atQ,if_true,beq_iff_eq,side_residue] at atRead
    exact (bit_exact q row false dead first).symm.trans atRead
  · rintro ⟨fits,interiors⟩ a b used
    have edges : OrderedCycles.Cycle (ThreeLines.allows (augmented readings requests)) (head::rest) :=
      (ThreeLines.cycle_fits _ _ ordered (by simp)).mpr fits
    have allowed := (walk_iff_all _ head head rest).mp edges a b used
    simp only [checked,Bool.and_eq_true,permits,List.all_eq_true]
    refine ⟨allowed,?_⟩
    intro q listed
    split
    · rename_i here
      obtain ⟨dead,first⟩ := hasGuards readings requests row fits q listed
      rw [← here,beq_iff_eq]
      simp only [stateAt,side_residue]
      exact (bit_exact q row false dead first).trans (interiors q listed)
    · rfl

private def sampleCuts (p : Nat) (q : Request) : List Nat :=
  (List.range 15).flatMap fun (j : Nat) => TrailColumns.columnCuts p (q.hole-7+(j : Int)) []

private def cuts (p : Nat) (readings : List ThreeLines.Reading) (requests : List Request) : List Nat :=
  ThreeLines.directCuts p (augmented readings requests) ++ requests.flatMap (sampleCuts p)

def candidates (p : Nat) (readings : List ThreeLines.Reading) (requests : List Request) : List (Fin (p+1)) :=
  TrailColumns.candidatesAtCuts p (cuts p readings requests)

theorem candidates_length (p : Nat) (readings : List ThreeLines.Reading) (requests : List Request) :
    (candidates p readings requests).length ≤ 2*ThreeLines.cutBudget (augmented readings requests)+1+30*requests.length := by
  have samples (qs : List Request) : (qs.flatMap (sampleCuts p)).length ≤ 30*qs.length := by
    induction qs with
    | nil => simp
    | cons q qs ih =>
      have size : (sampleCuts p q).length = 30 := rfl
      simp only [List.flatMap_cons,List.length_append,List.length_cons,size]
      omega
  have core := ThreeLines.directCuts_length p (augmented readings requests)
  have span := samples requests
  exact Nat.le_trans (TrailColumns.candidatesAtCuts_length p _) (by simp only [cuts,List.length_append]; omega)

private theorem sameFifth (a b : Int → Bool) (x : Int) (time : Nat)
    (agree : ∀ d : Int, -(time : Int) ≤ d → d ≤ time → a (x+d) = b (x+d)) :
    (fifthReplay life a time).2 x = (fifthReplay life b time).2 x := by
  have same := fifthCone_congr life a b time x x agree
  rw [fifthCone_exact,fifthCone_exact] at same
  exact congrArg FifthColumn.fifth same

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
    let x := toward q.hole q.left 1
    have hit := fit.2 q used
    change (fifthReplay life (fun y => row (residue p y)) 6).2 x = q.live at hit
    have values (z : Int) (low : q.hole-7 ≤ z) (high : z ≤ q.hole+7) :
        small (residue p z) = row (residue p z) := by
      let j := (z-(q.hole-7)).toNat
      have within : j ∈ List.range 15 := List.mem_range.mpr (by dsimp [j]; omega)
      have lifted : z = q.hole-7+(j : Int) := by dsimp [j]; omega
      have includes : TrailColumns.columnCuts p z [] ⊆ directory := by
        intro c hit
        apply List.mem_append.mpr
        apply Or.inr
        apply List.mem_flatMap.mpr
        refine ⟨q,used,List.mem_flatMap.mpr ⟨j,within,?_⟩⟩
        rwa [← lifted]
      exact TrailColumns.compressAtCuts_alive directory (residue p z) holes
        (includes (by simp [TrailColumns.columnCuts])) (includes (by simp [TrailColumns.columnCuts]))
    have equal := sameFifth (fun y => small (residue p y)) (fun y => row (residue p y)) x 6
      (fun d low high => values (x+d) (by dsimp [x,toward]; split <;> omega) (by dsimp [x,toward]; split <;> omega))
    change (fifthReplay life (fun y => small (residue p y)) 6).2 x = q.live
    exact equal.trans hit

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
    have dead := (hasGuards readings (q::rest) _ good.1 q List.mem_cons_self).1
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

theorem fits_iff (readings : List ThreeLines.Reading) (requests : List Request) (row : Row p) (high : Bool) :
    Fits readings requests row ↔ ThreeLines.Fits readings row ∧ ∀ q ∈ requests,
      row (residue p q.hole) = false ∧ leadingRow row 2 (q.offset 3) = true ∧
      (fifthReplay (planarRule high) (fun y => row (residue p y)) 6).2 (q.offset 1) = q.live := by
  constructor
  · rintro ⟨ordinary,interiors⟩
    refine ⟨fun q used => ordinary q (List.mem_append.mpr (.inl used)),?_⟩
    intro q used
    obtain ⟨dead,first⟩ := hasGuards readings requests row ordinary q used
    exact ⟨dead,first,(bit_exact q row high dead first).symm.trans
      ((bit_exact q row false dead first).trans (interiors q used))⟩
  · rintro ⟨ordinary,interiors⟩
    constructor
    · intro read used
      rcases List.mem_append.mp used with old | added
      · exact ordinary read old
      · obtain ⟨q,listed,belongs⟩ := List.mem_flatMap.mp added
        obtain ⟨dead,first,_⟩ := interiors q listed
        simp only [List.mem_cons,List.not_mem_nil,or_false] at belongs
        rcases belongs with rfl | rfl
        · change leadingRow row 0 q.hole = false
          rw [probe_zero]
          exact dead
        · exact first
    · intro q used
      obtain ⟨dead,first,cell⟩ := interiors q used
      exact (bit_exact q row false dead first).symm.trans ((bit_exact q row high dead first).trans cell)

theorem compile_complete (p : Nat) (origin : Int) (readings : List ThreeLines.Reading) (requests : List Request) :
    (compile p origin readings requests).isSome = true ↔ ∃ row : Row p, Fits readings requests row := by
  constructor
  · intro success
    obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp success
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
    (∀ q ∈ requests, evolve (planarRule high) 6 program.initial (q.site origin) = q.live) := by
  obtain ⟨holes,chosen,rfl⟩ := Option.map_eq_some'.mp hit
  have fit := (fits_iff _ _ _ high).mp (solveHoles_sound chosen).2
  constructor
  · intro q used
    rw [FrontProgram.initial,← q.readFor_physical _ (ruleChoice high),← q.rules_agree _ (ruleChoice high)]
    exact fit.1 q used
  · intro q used
    let seed := fun y => (SparseRow.ofZeros p holes).alive (residue p y)
    have value := (fit.2 q used).2.2
    change (fifthReplay (planarRule high) seed 6).2 (q.offset 1) = _ at value
    cases upper : q.upper
    · rw [fifth_exact _ (ruleChoice high) seed origin 6 (q.offset 1)] at value
      simpa [Request.site,upper,FrontProgram.initial,
        show origin-6+4 = origin-2 by omega] using value
    · rw [fifth_above _ (ruleChoice high) seed origin 6 (q.offset 1)] at value
      simpa [Request.site,upper,FrontProgram.initial,
        show origin+6-4 = origin+2 by omega] using value

end CVLab.PeriodicColumns.FifthEdgeAuto
