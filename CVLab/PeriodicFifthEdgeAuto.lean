import CVLab.PeriodicFifthEdgeInverse

namespace CVLab.PeriodicColumns.FifthEdgeAuto

open TrailColumns (Gap)
open FifthEdgeInverse (toward firstCell_byProbes)
open FifthPulseInverse (coordinate residue_coordinate residue_shift walk_iff_all closingEdges_sources)
open OrderedCycles.WithState (closingEdges)

/-- Prescribe the age-six fifth-line bit of the cell immediately beside a seed hole. -/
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

private def Request.fiveReading (q : Request) : ThreeLines.Reading :=
  .outer ⟨q.offset 3,⟨2,false,true,false⟩⟩

private def Request.probes (q : Request) (requireFive : Bool) : List ThreeLines.Reading :=
  q.seedReading :: if requireFive then [q.fiveReading] else []

private def augmented (readings : List ThreeLines.Reading) (requests : List Request) (requireFive : Bool) :
    List ThreeLines.Reading :=
  readings ++ requests.flatMap (fun q => q.probes requireFive)

private theorem probe_zero (row : Row p) (x : Int) : leadingRow row 0 x = row (residue p x) := by
  apply Bool.eq_iff_iff.mpr
  rw [leadingRow_iff]
  exact ⟨fun all => all x (by omega) (by omega),fun bit z lo hi => by rwa [show z = x by omega]⟩

/-- The two extra columns needed for the age-six bit refine the old long arc class at width eight. -/
def label (width : Nat) : Fin 4 := if width < 4 then 0 else if width < 6 then 1 else if width < 8 then 2 else 3

private def tagClass (tag : Fin 4) : FifthInterfaces.GapClass :=
  if tag = 0 then .short else if tag = 1 then .middle else .long

/-- Read the age-six neighbor from the two gap labels around a seed hole. -/
def tagBit (a b : Fin 4) (left : Bool) : Bool :=
  let selected := if left then a else b
  let bit := FifthInterfaces.pulse (tagClass a) (tagClass b)
  if selected.val < 2 then false else if selected = 3 then !bit else bit

/-- Either side can be observed. Every pair of distinct incoming labels
can be distinguished by some outgoing label and a choice of side. -/
theorem label_context_eq (a b : Fin 4) :
    (∀ other : Fin 4, ∀ left : Bool, tagBit a other left = tagBit b other left) ↔ a = b := by
  revert a b
  decide +kernel

theorem incoming_summary_injective {Summary : Type} (encode : Fin 4 → Summary)
    (read : Summary → Fin 4 → Bool → Bool)
    (exactRead : ∀ a other left, read (encode a) other left = tagBit a other left) :
    ∀ a b, encode a = encode b → a = b := by
  intro a b same
  apply (label_context_eq a b).mp
  intro other left
  rw [← exactRead a,← exactRead b,same]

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

private theorem sideClass_long (row : Row p) (x : Int) (left : Bool) :
    FifthInterfaces.sideClass (fun y => row (residue p y)) x left = .long ↔
      leadingRow row 2 (toward x left 3) = true := by
  let seed := fun y => row (residue p y)
  let dir : Int := if left then -1 else 1
  have tests : (holeSide seed x dir false && holeSide seed x dir true) = true ↔
      leadingRow row 2 (toward x left 3) = true := by
    rw [leadingRow_iff]
    cases left <;>
      simp only [holeSide,rowErode,dir,toward,if_true,if_false,Bool.false_eq_true,Bool.and_eq_true,
        Int.mul_one,Int.mul_neg,show x+2-1 = x+1 by omega,show x+2+1 = x+3 by omega,
        show x+4-1 = x+3 by omega,show x+4+1 = x+5 by omega,show x+(-2) = x-2 by omega,
        show x+(-4) = x-4 by omega,show x-2-1 = x-3 by omega,show x-2+1 = x-1 by omega,
        show x-4-1 = x-5 by omega,show x-4+1 = x-3 by omega]
    · constructor
      · rintro ⟨⟨⟨a,b⟩,c⟩,⟨⟨_,d⟩,e⟩⟩ y lo hi
        have atCell : y = x+1 ∨ y = x+2 ∨ y = x+3 ∨ y = x+4 ∨ y = x+5 := by omega
        rcases atCell with rfl | rfl | rfl | rfl | rfl <;> assumption
      · intro all
        repeat' first | apply And.intro | apply all <;> omega
    · constructor
      · rintro ⟨⟨⟨c,b⟩,a⟩,⟨⟨e,d⟩,_⟩⟩ y lo hi
        have atCell : y = x-1 ∨ y = x-2 ∨ y = x-3 ∨ y = x-4 ∨ y = x-5 := by omega
        rcases atCell with rfl | rfl | rfl | rfl | rfl <;> assumption
      · intro all
        repeat' first | apply And.intro | apply all <;> omega
  rw [← tests]
  change (if !holeSide seed x dir false then FifthInterfaces.GapClass.short else
      if holeSide seed x dir true then .long else .middle) = _ ↔ _
  cases holeSide seed x dir false <;> cases holeSide seed x dir true <;> decide

private theorem bit_exact (q : Request) (row : Row p) (high : Bool)
    (hole : row (residue p q.hole) = false) :
    tagBit (side row q.hole true) (side row q.hole false) q.left =
      (fifthReplay (planarRule high) (fun y => row (residue p y)) 6).2 (toward q.hole q.left 1) := by
  let seed := fun y => row (residue p y)
  have base (left : Bool) : tagClass (side row q.hole left) = FifthInterfaces.sideClass seed q.hole left := by
    unfold side
    cases FifthInterfaces.sideClass seed q.hole left <;> simp [tagClass]
    split <;> decide
  have selected : (if q.left then side row q.hole true else side row q.hole false) =
      side row q.hole q.left := by cases q.left <;> rfl
  rw [firstCell_byProbes row high q.hole q.left hole]
  simp only [tagBit,selected,base,FifthInterfaces.sideClass_pulse,← sideClass_long]
  change _ = if FifthInterfaces.sideClass seed q.hole q.left = .long then _ else _
  unfold side
  change (if (match FifthInterfaces.sideClass seed q.hole q.left with
      | .short => (0 : Fin 4)
      | .middle => 1
      | .long => if leadingRow row 3 (toward q.hole q.left 4) then 3 else 2).val < 2 then false else _) = _
  cases FifthInterfaces.sideClass seed q.hole q.left <;>
    cases leadingRow row 3 (toward q.hole q.left 4) <;> cases fifthPulse seed q.hole <;> decide

theorem tagBit_exact (seam : FifthInterfaces.Seam p) (row : Row p) (high : Bool) (x : Int)
    (left : Bool) (placed : residue p x = seam.outgoing.start)
    (incoming : seam.incoming.Clear row) (outgoing : seam.outgoing.Clear row) :
    tagBit (label seam.incoming.width) (label seam.outgoing.width) left =
      (fifthReplay (planarRule high) (fun y => row (residue p y)) 6).2 (toward x left 1) := by
  have atEnd : residue p x = seam.incoming.stop := placed.trans seam.joined.symm
  have dead : row (residue p x) = false := placed ▸ outgoing.1
  rw [← side_label _ row incoming true x atEnd,← side_label _ row outgoing false x placed]
  exact bit_exact ⟨x,false,false,left⟩ row high dead

private def labelWidth (tag : Fin 4) : Nat :=
  if tag = 0 then 1 else if tag = 1 then 4 else if tag = 2 then 6 else 8

private def labelRow (a b : Fin 4) : Row 16 :=
  fun i => i.val != 0 && i.val != 17-labelWidth a && i.val != labelWidth b

private theorem labelRow_labels (a b : Fin 4) :
    (labelRow a b) (residue 16 0) = false ∧ side (labelRow a b) 0 true = a ∧ side (labelRow a b) 0 false = b := by
  revert a b
  decide +kernel

/-- All label pairs can occur at one hole. A single period of length 17 suffices. -/
theorem tagBit_realized (a b : Fin 4) :
    ∃ row : Row 16, row (residue 16 0) = false ∧ ∀ high left,
      (fifthReplay (planarRule high) (fun y => row (residue 16 y)) 6).2 (toward 0 left 1) = tagBit a b left := by
  obtain ⟨dead,incoming,outgoing⟩ := labelRow_labels a b
  refine ⟨labelRow a b,dead,?_⟩
  intro high left
  have read := (bit_exact ⟨0,false,false,left⟩ (labelRow a b) high dead).symm
  change _ = tagBit (side (labelRow a b) 0 true) (side (labelRow a b) 0 false) left at read
  rwa [incoming,outgoing] at read

private theorem hasHole (readings : List ThreeLines.Reading) (requests : List Request) (row : Row p)
    (requireFive : Bool) (fit : ThreeLines.Fits (augmented readings requests requireFive) row)
    (q : Request) (used : q ∈ requests) : row (residue p q.hole) = false := by
  have first := fit q.seedReading
    (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨q,used,List.mem_cons_self⟩)))
  change leadingRow row 0 q.hole = false at first
  rwa [probe_zero] at first

/-- With the default scope, require five live cells on the chosen side at age zero. -/
def Fits (readings : List ThreeLines.Reading) (requests : List Request) (row : Row p) (requireFive : Bool := true) :
    Prop :=
  ThreeLines.Fits (augmented readings requests requireFive) row ∧ ∀ q ∈ requests,
    (fifthReplay life (fun y => row (residue p y)) 6).2 (q.offset 1) = q.live

private def permits (requests : List Request) (a : Fin (p+1)) (arriving departing : Fin 4) : Bool :=
  requests.all fun q => if residue p q.hole = a then tagBit arriving departing q.left == q.live else true

private def step (readings : List ThreeLines.Reading) (requests : List Request) (a b : Fin (p+1))
    (arriving : Fin 4) (requireFive : Bool) : Option (Fin 4) :=
  let departing := label (Gap.mk a b).width
  if ThreeLines.allows (augmented readings requests requireFive) a b && permits requests a arriving departing
  then some departing else none

private theorem cycle_fits (readings : List ThreeLines.Reading) (requests : List Request) (head : Fin (p+1))
    (rest : List (Fin (p+1))) (requireFive : Bool) (ordered : (head::rest).Pairwise (fun a b => a.val < b.val)) :
    OrderedCycles.WithState.Cycle (fun a b s => step readings requests a b s requireFive) (head::rest) ↔
      Fits readings requests (SparseRow.ofZeros p (head::rest)).alive requireFive := by
  let row := (SparseRow.ofZeros p (head::rest)).alive
  let stateAt (a : Fin (p+1)) := side row (coordinate a) true
  let checked (a b : Fin (p+1)) := ThreeLines.allows (augmented readings requests requireFive) a b &&
    permits requests a (stateAt a) (side row (coordinate a) false)
  have labels (a b : Fin (p+1)) (used : (a,b) ∈ closingEdges head head rest) :
      label (Gap.mk a b).width = stateAt b ∧ label (Gap.mk a b).width = side row (coordinate a) false := by
    have clear := TrailColumns.ringGaps_clear (head::rest) ordered ⟨a,b⟩
      (TrailColumns.closingEdges_mem_ringGaps head a b rest used)
    exact ⟨(side_label _ row clear true _ (residue_coordinate b)).symm,
      (side_label _ row clear false _ (residue_coordinate a)).symm⟩
  have destination (a b : Fin (p+1)) (used : (a,b) ∈ closingEdges head head rest) (s t : Fin 4)
      (hit : step readings requests a b s requireFive = some t) : t = stateAt b := by
    unfold step at hit
    dsimp only at hit
    split at hit
    · exact (Option.some.inj hit).symm.trans (labels a b used).1
    · contradiction
  have condition (a b : Fin (p+1)) (used : (a,b) ∈ closingEdges head head rest) :
      step readings requests a b (stateAt a) requireFive = if checked a b then some (stateAt b) else none := by
    have accepted : (ThreeLines.allows (augmented readings requests requireFive) a b &&
        permits requests a (stateAt a) (label (Gap.mk a b).width)) = checked a b := by
      rw [(labels a b used).2]
    simp only [step]
    rw [accepted,(labels a b used).1]
  have walk := OrderedCycles.WithState.walk_stateAt (fun a b s => step readings requests a b s requireFive) stateAt checked head head rest condition
  have equivalence : OrderedCycles.WithState.Cycle (fun a b s => step readings requests a b s requireFive) (head::rest) ↔
      OrderedCycles.Walk checked head head rest := by
    constructor
    · rintro ⟨initial,closed⟩
      have exactState := OrderedCycles.WithState.walk_finish_state _ stateAt head head initial initial rest destination closed
      exact walk.mp (exactState ▸ closed)
    · exact fun valid => ⟨stateAt head,walk.mpr valid⟩
  rw [equivalence,walk_iff_all]
  constructor
  · intro all
    have edges := (walk_iff_all (ThreeLines.allows (augmented readings requests requireFive)) head head rest).mpr fun a b used => by
      have allowed := all a b used
      simp only [checked,Bool.and_eq_true] at allowed
      exact allowed.1
    have fits := (ThreeLines.cycle_fits _ _ ordered (by simp)).mp edges
    refine ⟨fits,?_⟩
    intro q used
    have dead := hasHole readings requests row requireFive fits q used
    have member := (TrailColumns.dead_ofZeros ..).mp dead
    rw [← closingEdges_sources head head rest] at member
    obtain ⟨⟨a,b⟩,edge,atQ⟩ := List.mem_map.mp member
    have edgeOk := all a b edge
    simp only [checked,Bool.and_eq_true,permits,List.all_eq_true] at edgeOk
    have atRead := edgeOk.2 q used
    change a = residue p q.hole at atQ
    simp only [stateAt,atQ,if_true,beq_iff_eq,side_residue] at atRead
    exact (bit_exact q row false dead).symm.trans atRead
  · rintro ⟨fits,interiors⟩ a b used
    have edges : OrderedCycles.Cycle (ThreeLines.allows (augmented readings requests requireFive)) (head::rest) :=
      (ThreeLines.cycle_fits _ _ ordered (by simp)).mpr fits
    have allowed := (walk_iff_all _ head head rest).mp edges a b used
    simp only [checked,Bool.and_eq_true,permits,List.all_eq_true]
    refine ⟨allowed,?_⟩
    intro q listed
    split
    · rename_i here
      have dead := hasHole readings requests row requireFive fits q listed
      rw [← here,beq_iff_eq]
      simp only [stateAt,side_residue]
      exact (bit_exact q row false dead).trans (interiors q listed)
    · rfl

private def sampleCuts (p : Nat) (q : Request) : List Nat :=
  (List.range 15).flatMap fun (j : Nat) => TrailColumns.columnCuts p (q.hole-7+(j : Int)) []

private def cuts (p : Nat) (readings : List ThreeLines.Reading) (requests : List Request) (requireFive : Bool) : List Nat :=
  ThreeLines.directCuts p (augmented readings requests requireFive) ++ requests.flatMap (sampleCuts p)

def candidates (p : Nat) (readings : List ThreeLines.Reading) (requests : List Request) (requireFive : Bool := true) : List (Fin (p+1)) :=
  TrailColumns.candidatesAtCuts p (cuts p readings requests requireFive)

theorem candidates_length (p : Nat) (readings : List ThreeLines.Reading) (requests : List Request) (requireFive : Bool := true) :
    (candidates p readings requests requireFive).length ≤ 2*ThreeLines.cutBudget (augmented readings requests requireFive)+1+30*requests.length := by
  have samples (qs : List Request) : (qs.flatMap (sampleCuts p)).length ≤ 30*qs.length := by
    induction qs with
    | nil => simp
    | cons q qs ih =>
      have size : (sampleCuts p q).length = 30 := rfl
      simp only [List.flatMap_cons,List.length_append,List.length_cons,size]
      omega
  have core := ThreeLines.directCuts_length p (augmented readings requests requireFive)
  have span := samples requests
  exact Nat.le_trans (TrailColumns.candidatesAtCuts_length p _) (by simp only [cuts,List.length_append]; omega)

theorem candidates_bounded (p : Nat) (readings : List ThreeLines.Reading) (requests : List Request)
    (requireFive : Bool := true) :
    (candidates p readings requests requireFive).length ≤
      2*ThreeLines.cutBudget readings+1+(if requireFive then 46 else 38)*requests.length := by
  have appendBudget (a b : List ThreeLines.Reading) :
      ThreeLines.cutBudget (a++b) = ThreeLines.cutBudget a+ThreeLines.cutBudget b := by
    induction a with
    | nil => simp [ThreeLines.cutBudget]
    | cons q qs ih =>
      simp only [List.cons_append,ThreeLines.cutBudget,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih]
      omega
  have extra (qs : List Request) :
      ThreeLines.cutBudget (qs.flatMap fun q => q.probes requireFive) =
        (if requireFive then 8 else 4)*qs.length := by
    induction qs with
    | nil => simp [ThreeLines.cutBudget]
    | cons q qs ih =>
      rw [List.flatMap_cons,appendBudget,ih]
      cases requireFive <;>
        simp [Request.probes,Request.seedReading,Request.fiveReading,FifthPulseInverse.Request.seedReading,
          ThreeLines.cutBudget,ThreeLines.Reading.thresholdLimit,Nat.mul_succ,Nat.add_comm]
  have total : ThreeLines.cutBudget (augmented readings requests requireFive) =
      ThreeLines.cutBudget readings+(if requireFive then 8 else 4)*requests.length := by
    rw [augmented,appendBudget,extra]
  have bound := candidates_length p readings requests requireFive
  rw [total] at bound
  cases requireFive <;> simp only [Bool.false_eq_true,if_false,if_true] at bound ⊢ <;> omega

private theorem sameFifth (a b : Int → Bool) (x : Int) (time : Nat)
    (agree : ∀ d : Int, -(time : Int) ≤ d → d ≤ time → a (x+d) = b (x+d)) :
    (fifthReplay life a time).2 x = (fifthReplay life b time).2 x := by
  have same := fifthCone_congr life a b time x x agree
  rw [fifthCone_exact,fifthCone_exact] at same
  exact congrArg FifthColumn.fifth same

private theorem compress_fits (readings : List ThreeLines.Reading) (requests : List Request)
    (holes : List (Fin (p+1))) (requireFive : Bool) (fit : Fits readings requests (SparseRow.ofZeros p holes).alive requireFive) :
    Fits readings requests (SparseRow.ofZeros p (TrailColumns.compressAtCuts p (cuts p readings requests requireFive) holes)).alive requireFive := by
  let directory := cuts p readings requests requireFive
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

def solveHoles (p : Nat) (readings : List ThreeLines.Reading) (requests : List Request) (requireFive : Bool := true) : Option (List (Fin (p+1))) :=
  match requests with
  | [] => ThreeLines.solveHolesDirect p readings
  | _::_ => OrderedCycles.WithState.solve (fun a b s => step readings requests a b s requireFive) (candidates p readings requests requireFive)

theorem solveHoles_sound {p : Nat} {readings : List ThreeLines.Reading} {requests : List Request} {holes : List (Fin (p+1))}
    {requireFive : Bool} (hit : solveHoles p readings requests requireFive = some holes) :
    holes.Pairwise (fun a b => a.val < b.val) ∧ Fits readings requests (SparseRow.ofZeros p holes).alive requireFive := by
  cases requests with
  | nil =>
    obtain ⟨ordered,fit⟩ := ThreeLines.solveHolesDirect_sound hit
    exact ⟨ordered,by simpa [Fits,augmented] using fit⟩
  | cons q rest =>
    obtain ⟨within,closed⟩ := OrderedCycles.WithState.solve_sound _ _ _ hit
    have sorted := (TrailColumns.candidatesAtCuts_ordered p (cuts p readings (q::rest) requireFive)).sublist within
    cases holes with
    | nil => contradiction
    | cons head tail => exact ⟨sorted,(cycle_fits readings (q::rest) head tail requireFive sorted).mp closed⟩

theorem solveHoles_le (p : Nat) (readings : List ThreeLines.Reading) (requests : List Request) (row : Row p)
    {requireFive : Bool} (fit : Fits readings requests row requireFive) :
    ∃ holes, solveHoles p readings requests requireFive = some holes ∧ holes.length ≤ FrontInverse.zeroCount row := by
  cases requests with
  | nil => exact ThreeLines.solveHolesDirect_le p readings row (by simpa [augmented] using fit.1)
  | cons q rest =>
    let original := (List.finRange (p+1)).filter fun i => !row i
    let directory := cuts p readings (q::rest) requireFive
    let smaller := TrailColumns.compressAtCuts p directory original
    have exactRow : (SparseRow.ofZeros p original).alive = row := funext (SparseRow.alive_encode p row)
    have good := compress_fits readings (q::rest) original requireFive (exactRow.symm ▸ fit)
    have zero : 0 ∈ directory := List.mem_append.mpr (.inl List.mem_cons_self)
    have sorted := TrailColumns.compressAtCuts_ordered directory original
    have within := TrailColumns.ordered_sublist smaller (candidates p readings (q::rest) requireFive) sorted
      (TrailColumns.candidatesAtCuts_ordered p directory) (TrailColumns.compressAtCuts_subset directory zero original)
    have dead := hasHole readings (q::rest) _ requireFive good.1 q List.mem_cons_self
    have atLeastOne := (TrailColumns.dead_ofZeros ..).mp dead
    cases shape : smaller with
    | nil => rw [show TrailColumns.compressAtCuts p directory original = [] from shape] at atLeastOne; contradiction
    | cons head tail =>
      change smaller.Pairwise _ at sorted
      rw [shape] at sorted within
      change Fits readings (q::rest) (SparseRow.ofZeros p smaller).alive requireFive at good
      rw [shape] at good
      obtain ⟨answer,chosen,bound⟩ := OrderedCycles.WithState.solve_le _ _ _ within
        ((cycle_fits readings (q::rest) head tail requireFive sorted).mpr good)
      rw [← shape] at bound
      exact ⟨answer,chosen,Nat.le_trans bound (TrailColumns.compressAtCuts_length directory original)⟩

def compile (p : Nat) (origin : Int) (readings : List ThreeLines.Reading) (requests : List Request) (requireFive : Bool := true) : Option (FrontProgram p) :=
  (solveHoles p readings requests requireFive).map fun holes => ⟨SparseRow.ofZeros p holes,origin,0⟩

theorem fits_byScope_iff (readings : List ThreeLines.Reading) (requests : List Request) (row : Row p)
    (high requireFive : Bool) :
    Fits readings requests row requireFive ↔ ThreeLines.Fits readings row ∧ ∀ q ∈ requests,
      row (residue p q.hole) = false ∧ (requireFive = true → leadingRow row 2 (q.offset 3) = true) ∧
      (fifthReplay (planarRule high) (fun y => row (residue p y)) 6).2 (q.offset 1) = q.live := by
  constructor
  · rintro ⟨ordinary,interiors⟩
    refine ⟨fun q used => ordinary q (List.mem_append.mpr (.inl used)),?_⟩
    intro q used
    have dead := hasHole readings requests row requireFive ordinary q used
    have first (yes : requireFive = true) : leadingRow row 2 (q.offset 3) = true :=
      ordinary q.fiveReading (List.mem_append.mpr (.inr
        (List.mem_flatMap.mpr ⟨q,used,by simp [Request.probes,yes]⟩)))
    exact ⟨dead,first,(bit_exact q row high dead).symm.trans
      ((bit_exact q row false dead).trans (interiors q used))⟩
  · rintro ⟨ordinary,interiors⟩
    constructor
    · intro read used
      rcases List.mem_append.mp used with old | added
      · exact ordinary read old
      · obtain ⟨q,listed,belongs⟩ := List.mem_flatMap.mp added
        obtain ⟨dead,first,_⟩ := interiors q listed
        rcases List.mem_cons.mp belongs with rfl | guarded
        · change leadingRow row 0 q.hole = false
          rwa [probe_zero]
        · cases yes : requireFive
          · simp [Request.probes,yes] at guarded
          · simp [Request.probes,yes] at guarded
            subst read
            exact first yes
    · intro q used
      obtain ⟨dead,_,cell⟩ := interiors q used
      exact (bit_exact q row false dead).symm.trans ((bit_exact q row high dead).trans cell)

theorem fits_iff (readings : List ThreeLines.Reading) (requests : List Request) (row : Row p) (high : Bool) :
    Fits readings requests row ↔ ThreeLines.Fits readings row ∧ ∀ q ∈ requests,
      row (residue p q.hole) = false ∧ leadingRow row 2 (q.offset 3) = true ∧
      (fifthReplay (planarRule high) (fun y => row (residue p y)) 6).2 (q.offset 1) = q.live := by
  simpa using fits_byScope_iff readings requests row high true

theorem fitsAdjacent_iff (readings : List ThreeLines.Reading) (requests : List Request) (row : Row p) (high : Bool) :
    Fits readings requests row false ↔ ThreeLines.Fits readings row ∧ ∀ q ∈ requests,
      row (residue p q.hole) = false ∧
      (fifthReplay (planarRule high) (fun y => row (residue p y)) 6).2 (q.offset 1) = q.live := by
  simpa using fits_byScope_iff readings requests row high false

theorem compile_complete (p : Nat) (origin : Int) (readings : List ThreeLines.Reading) (requests : List Request) (requireFive : Bool := true) :
    (compile p origin readings requests requireFive).isSome = true ↔ ∃ row : Row p, Fits readings requests row requireFive := by
  constructor
  · intro success
    obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp success
    obtain ⟨holes,chosen,_⟩ := Option.map_eq_some'.mp hit
    exact ⟨_,(solveHoles_sound chosen).2⟩
  · rintro ⟨row,fit⟩
    obtain ⟨holes,chosen,_⟩ := solveHoles_le p readings requests row fit
    simp [compile,chosen]

theorem compile_optimal {p : Nat} {origin : Int} {readings : List ThreeLines.Reading} {requests : List Request}
    {requireFive : Bool} {program : FrontProgram p} (hit : compile p origin readings requests requireFive = some program) (row : Row p)
    (fit : Fits readings requests row requireFive) : FrontInverse.zeroCount program.row.alive ≤ FrontInverse.zeroCount row := by
  obtain ⟨holes,chosen,rfl⟩ := Option.map_eq_some'.mp hit
  obtain ⟨other,found,bound⟩ := solveHoles_le p readings requests row fit
  rw [TrailColumns.zeroCount_exact holes (solveHoles_sound chosen).1,Option.some.inj (chosen.symm.trans found)]
  exact bound

theorem compile_physical {p : Nat} {origin : Int} {readings : List ThreeLines.Reading} {requests : List Request}
    {requireFive : Bool} {program : FrontProgram p} (hit : compile p origin readings requests requireFive = some program) (high : Bool) :
    (∀ q ∈ readings, evolve (planarRule high) q.age program.initial (q.site origin) = q.live) ∧
    (∀ q ∈ requests, evolve (planarRule high) 6 program.initial (q.site origin) = q.live) := by
  obtain ⟨holes,chosen,rfl⟩ := Option.map_eq_some'.mp hit
  have fit := (fits_byScope_iff _ _ _ high requireFive).mp (solveHoles_sound chosen).2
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

open OrderedRangeFold (Interval taggedAt restrictTagged)

private def labelBands (start : Fin (p+1)) : List (Interval × Fin 4) :=
  [(⟨start.val+1,start.val+4⟩,0),(⟨start.val+4,start.val+6⟩,1),
    (⟨start.val+6,start.val+8⟩,2),(⟨start.val+8,p+1⟩,3)]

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
  by_cases long : stop.val-start.val < 8
  · refine ⟨⟨start.val+6,start.val+8⟩,by simp [labelBands,label,short,middle,long],?_⟩
    simp [Interval.contains] <;> omega
  · refine ⟨⟨start.val+8,p+1⟩,by simp [labelBands,label,short,middle,long],?_⟩
    simp [Interval.contains] <;> omega

private theorem permits_local (requests : List Request) (start : Fin (p+1)) (incoming outgoing : Fin 4) :
    ((requests.filter fun q => residue p q.hole == start).all fun q => tagBit incoming outgoing q.left == q.live) =
      permits requests start incoming outgoing := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_filter, beq_iff_eq, permits]
  constructor
  · intro accepts q used
    split
    · rename_i present
      exact beq_iff_eq.mpr (accepts q ⟨used,present⟩)
    · rfl
  · rintro accepts q ⟨used,present⟩
    simpa [present] using accepts q used

private structure RangeRow (start : Fin (p+1)) (readings : List ThreeLines.Reading) where
  gap : ThreeLines.GapIndex start readings
  permission : Vector (Vector Bool 4) 4
  bands : Vector (List (Interval × Fin 4)) 4
  exactBands : ∀ state : Fin 4, bands[state.val] =
    restrictTagged gap.forward (fun tag => permission[state.val][tag.val]) (labelBands start)

private def prepareRangeRow (start : Fin (p+1)) (readings : List ThreeLines.Reading) (requests : List Request) :
    RangeRow start readings :=
  let gap := ThreeLines.GapIndex.prepare start readings
  let nearby := requests.filter fun q => residue p q.hole == start
  let permission := Vector.ofFn fun incoming : Fin 4 =>
    Vector.ofFn fun outgoing : Fin 4 => nearby.all fun q => tagBit incoming outgoing q.left == q.live
  let bands (state : Fin 4) := restrictTagged gap.forward (fun tag => permission[state.val][tag.val]) (labelBands start)
  ⟨gap,permission,Vector.ofFn bands,fun _ => Vector.getElem_ofFn ..⟩

private def RangeRow.step {start : Fin (p+1)} (row : RangeRow start readings) (stop : Fin (p+1))
    (incoming : Fin 4) : Option (Fin 4) :=
  let outgoing := label (Gap.mk start stop).width
  if row.gap.allows stop && row.permission[incoming.val][outgoing.val] then some outgoing else none

private theorem prepareRangeRow_step (start stop : Fin (p+1)) (readings : List ThreeLines.Reading)
    (requests : List Request) (requireFive : Bool) (incoming : Fin 4) :
    (prepareRangeRow start (augmented readings requests requireFive) requests).step stop incoming =
      step readings requests start stop incoming requireFive := by
  simp only [prepareRangeRow,RangeRow.step,step,ThreeLines.GapIndex.allows_exact,Vector.getElem_ofFn,permits_local]

private theorem RangeRow.ordered {start : Fin (p+1)} (row : RangeRow start readings) (incoming : Fin 4) :
    (row.bands[incoming.val]).Pairwise (fun a b => a.1.hi ≤ b.1.lo) := by
  rw [row.exactBands]
  exact OrderedRangeFold.restrictTagged_ordered _ _ _ row.gap.forward_ordered (labelBands_ordered start)

private theorem RangeRow.bandCount {start : Fin (p+1)} (row : RangeRow start readings) (incoming : Fin 4) :
    row.bands[incoming.val].length ≤ 4*(row.gap.widths.size+1) := by
  rw [row.exactBands]
  exact Nat.le_trans (OrderedRangeFold.restrictTagged_length _ _ _) (Nat.mul_le_mul_left 4 row.gap.forward_length)

private theorem RangeRow.forward {start : Fin (p+1)} (row : RangeRow start readings) (stop : Fin (p+1))
    (incoming : Fin 4) (forward : start.val < stop.val) :
    taggedAt row.bands[incoming.val] stop.val = row.step stop incoming := by
  rw [row.exactBands,OrderedRangeFold.restrictTagged_exact _ _ _ _ row.gap.forward_ordered (labelBands_ordered start),
    labelBands_exact _ _ forward,ThreeLines.GapIndex.forward_exact _ _ forward]
  rfl

private def solveFromRanges (pool : List (Fin (p+1))) (readings : List ThreeLines.Reading)
    (requests : List Request) (requireFive : Bool) : Option (List (Fin (p+1))) :=
  let ordinary := augmented readings requests requireFive
  let prepared := pool.map fun start =>
    (⟨start,prepareRangeRow start ordinary requests⟩ : Σ start : Fin (p+1), RangeRow start ordinary)
  (OrderedCycles.WithState.solveByRanges (fun a => a.1.val) (fun a b => a.2.step b.1)
    (fun a state => a.2.bands[state.val]) prepared).map (List.map Sigma.fst)

private theorem solveFromRanges_exact (pool : List (Fin (p+1))) (readings : List ThreeLines.Reading)
    (requests : List Request) (requireFive : Bool) (ordered : pool.Pairwise (fun a b => a.val < b.val)) :
    solveFromRanges pool readings requests requireFive =
      OrderedCycles.WithState.solve (fun a b s => step readings requests a b s requireFive) pool := by
  let ordinary := augmented readings requests requireFive
  let prep (start : Fin (p+1)) : Σ a : Fin (p+1), RangeRow a ordinary :=
    ⟨start,prepareRangeRow start ordinary requests⟩
  change (OrderedCycles.WithState.solveByRanges (fun a => a.1.val) (fun a b => a.2.step b.1)
    (fun a state => a.2.bands[state.val]) (pool.map prep)).map (List.map Sigma.fst) = _
  have sorted : (pool.map prep).Pairwise (fun a b => a.1.val < b.1.val) := List.pairwise_map.mpr ordered
  rw [OrderedCycles.WithState.solveByRanges_exact _ _ _ _ sorted (fun a s => a.2.ordered s)
    (fun a b s before => a.2.forward b.1 s before)]
  let edge := fun (a b : Σ a : Fin (p+1), RangeRow a ordinary) => a.2.step b.1
  rw [OrderedCycles.WithState.solve_map prep edge pool,Option.map_map]
  have erase (holes : List (Fin (p+1))) : (holes.map prep).map Sigma.fst = holes := by
    simp [List.map_map,Function.comp_def,prep]
  have project : List.map Sigma.fst ∘ List.map prep = id := funext erase
  rw [project,Option.map_id_fun]
  exact OrderedCycles.WithState.solve_congr _ _ _ fun a b state =>
    prepareRangeRow_step a b readings requests requireFive state

/-- Prepare tagged intervals once per candidate and reuse them across all choices of closing state. -/
def solveHolesByRanges (p : Nat) (readings : List ThreeLines.Reading) (requests : List Request)
    (requireFive : Bool := true) : Option (List (Fin (p+1))) :=
  match requests with
  | [] => ThreeLines.solveHolesDirect p readings
  | _::_ => solveFromRanges (candidates p readings requests requireFive) readings requests requireFive

theorem solveHolesByRanges_exact (p : Nat) (readings : List ThreeLines.Reading) (requests : List Request)
    (requireFive : Bool := true) :
    solveHolesByRanges p readings requests requireFive = solveHoles p readings requests requireFive := by
  cases requests with
  | nil => rfl
  | cons q rest => exact solveFromRanges_exact _ _ _ _ (TrailColumns.candidatesAtCuts_ordered p _)

def compileByRanges (p : Nat) (origin : Int) (readings : List ThreeLines.Reading) (requests : List Request)
    (requireFive : Bool := true) : Option (FrontProgram p) :=
  (solveHolesByRanges p readings requests requireFive).map fun holes => ⟨SparseRow.ofZeros p holes,origin,0⟩

theorem compileByRanges_exact (p : Nat) (origin : Int) (readings : List ThreeLines.Reading)
    (requests : List Request) (requireFive : Bool := true) :
    compileByRanges p origin readings requests requireFive = compile p origin readings requests requireFive := by
  simp only [compileByRanges,solveHolesByRanges_exact,compile]

private def seventhWitnessEnd (live : Bool) : Fin 24 := if live then 8 else 9

private def seventhWitnessRow (live : Bool) : Row 23 :=
  fun i => i != 0 && i != seventhWitnessEnd live

private theorem seventhWitness_gaps (live : Bool) :
    let finish := seventhWitnessEnd live
    let row := seventhWitnessRow live
    (Gap.mk finish 0).Clear row ∧ (Gap.mk 0 finish).Clear row ∧
      label (Gap.mk finish 0).width = 3 ∧ label (Gap.mk 0 finish).width = 3 := by
  cases live <;> unfold Gap.Clear <;> decide +kernel

set_option maxRecDepth 4096 in
private theorem seventhWitness_read (high live : Bool) :
    (fifthReplay (planarRule high) (fun y => seventhWitnessRow live (residue 23 y)) 7).2 2 = live := by
  change (FifthRows.column (fifthReplay (planarRule high) (fun y => seventhWitnessRow live (residue 23 y)) 7) 2).fifth = live
  rw [← congrArg FifthColumn.fifth (fifthCone_exact (planarRule high)
    (fun y => seventhWitnessRow live (residue 23 y)) 7 2)]
  cases high <;> cases live <;> decide +kernel

/-- The two labels that suffice at age six cannot determine the second
interior cell at age seven, even with a fixed period and seed hole. -/
theorem ageSeven_second_not_four_labels (high : Bool) :
    ¬ ∃ read : Fin 4 → Fin 4 → Bool, ∀ (previous next : Fin 24) (row : Row 23),
      (Gap.mk previous 0).Clear row → (Gap.mk 0 next).Clear row →
      read (label (Gap.mk previous 0).width) (label (Gap.mk 0 next).width) =
        (fifthReplay (planarRule high) (fun y => row (residue 23 y)) 7).2 2 := by
  rintro ⟨read,correct⟩
  have value (live : Bool) : read 3 3 = live := by
    obtain ⟨before,after,incoming,outgoing⟩ := seventhWitness_gaps live
    have output := correct _ _ (seventhWitnessRow live) before after
    rw [incoming,outgoing,seventhWitness_read high live] at output
    exact output
  have unequal := (value false).symm.trans (value true)
  contradiction

end CVLab.PeriodicColumns.FifthEdgeAuto
