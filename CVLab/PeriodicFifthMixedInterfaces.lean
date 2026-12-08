import CVLab.PeriodicFifthEdgeAuto

namespace CVLab.PeriodicColumns.FifthMixedInterfaces

open FifthInterfaces (GapClass Seam classify pulse)
open FifthEdgeInverse (toward secondCell_seven_gap)

inductive Observation where
  | firstAtSix
  | secondAtSeven
  deriving DecidableEq

def Observation.age : Observation → Nat
  | .firstAtSix => 6
  | .secondAtSeven => 7

def Observation.offset : Observation → Int
  | .firstAtSix => 1
  | .secondAtSeven => 2

def Observation.site (q : Observation) (origin anchor : Int) (left upper : Bool) : Point :=
  (toward anchor left q.offset,if upper then origin+q.age-4 else origin-q.age+4)

/-- Thresholds use half-open arc lengths, including one dead cell. -/
def label (width : Nat) : Fin 6 :=
  if width < 4 then 0 else if width < 6 then 1 else if width < 7 then 2
  else if width < 8 then 3 else if width < 9 then 4 else 5

def ageSixLabel (tag : Fin 6) : Fin 4 :=
  if tag = 0 then 0 else if tag = 1 then 1 else if tag.val < 4 then 2 else 3

theorem ageSixLabel_exact (width : Nat) : ageSixLabel (label width) = FifthEdgeAuto.label width := by
  by_cases short : width < 4
  · simp [label,ageSixLabel,FifthEdgeAuto.label,short]
  by_cases middle : width < 6
  · simp [label,ageSixLabel,FifthEdgeAuto.label,short,middle]
  by_cases five : width < 7
  · simp [label,ageSixLabel,FifthEdgeAuto.label,short,middle,five,show width < 8 by omega]
  by_cases six : width < 8
  · simp [label,ageSixLabel,FifthEdgeAuto.label,short,middle,five,six] <;> decide
  by_cases seven : width < 9 <;> simp [label,ageSixLabel,FifthEdgeAuto.label,short,middle,five,six,seven] <;> decide

private def pulseLabel (tag : Fin 6) : GapClass :=
  if tag = 0 then .short else if tag = 1 then .middle else .long

private theorem pulseLabel_exact (width : Nat) : pulseLabel (label width) = classify width := by
  by_cases short : width < 4
  · simp [label,pulseLabel,classify,short]
  by_cases middle : width < 6
  · simp [label,pulseLabel,classify,short,middle]
  by_cases five : width < 7
  · simp [label,pulseLabel,classify,short,middle,five]
  by_cases six : width < 8
  · simp [label,pulseLabel,classify,short,middle,five,six]
  by_cases seven : width < 9 <;> simp [label,pulseLabel,classify,short,middle,five,six,seven]

def seamPulse (incoming outgoing : Fin 6) : Bool := pulse (pulseLabel incoming) (pulseLabel outgoing)

theorem seamPulse_exact (seam : Seam p) (row : Row p) (anchor : Int)
    (placed : residue p anchor = seam.outgoing.start)
    (incoming : seam.incoming.Clear row) (outgoing : seam.outgoing.Clear row) :
    seamPulse (label seam.incoming.width) (label seam.outgoing.width) =
      fifthPulse (fun y => row (residue p y)) anchor := by
  simpa [seamPulse,pulseLabel_exact,Seam.bit] using seam.bit_exact row anchor placed incoming outgoing

theorem label_two (width : Nat) : label width = 2 ↔ width = 6 := by
  by_cases short : width < 4
  · simp [label,short,show width ≠ 6 by omega]
  by_cases middle : width < 6
  · simp [label,short,middle,show width ≠ 6 by omega]
  by_cases five : width < 7
  · simp [label,short,middle,five,show width = 6 by omega]
  by_cases six : width < 8
  · simp [label,short,middle,five,six,show width ≠ 6 by omega]
  by_cases seven : width < 9 <;> simp [label,short,middle,five,six,seven,show width ≠ 6 by omega]

/-- Both observables use the same two labels at the same seed hole. -/
def read (q : Observation) (incoming outgoing : Fin 6) (left : Bool) : Bool :=
  match q with
  | .firstAtSix => FifthEdgeAuto.tagBit (ageSixLabel incoming) (ageSixLabel outgoing) left
  | .secondAtSeven =>
    let selected := if left then incoming else outgoing
    let port := seamPulse incoming outgoing
    if selected = 2 then port else if selected = 4 then !port else false

private theorem seventh_byLabel (width : Nat) (port : Bool) :
    (if label width = 2 then port else if label width = 4 then !port else false) =
      secondSevenBit (width-1) port := by
  have fiveCells : width-1 = 5 ↔ width = 6 := by omega
  have sevenCells : width-1 = 7 ↔ width = 8 := by omega
  by_cases short : width < 4
  · simp [label,short,secondSevenBit,fiveCells,sevenCells,show width ≠ 6 by omega,show width ≠ 8 by omega]
  by_cases middle : width < 6
  · simp [label,short,middle,secondSevenBit,fiveCells,sevenCells,show width ≠ 6 by omega,show width ≠ 8 by omega]
  by_cases five : width < 7
  · simp [label,short,middle,five,secondSevenBit,fiveCells,show width = 6 by omega]
  by_cases six : width < 8
  · simp [label,short,middle,five,six,secondSevenBit,fiveCells,sevenCells,show width ≠ 6 by omega,show width ≠ 8 by omega]
  by_cases seven : width < 9
  · simp [label,short,middle,five,six,seven,secondSevenBit,fiveCells,sevenCells,show width = 8 by omega]
  · simp [label,short,middle,five,six,seven,secondSevenBit,fiveCells,sevenCells,show width ≠ 6 by omega,show width ≠ 8 by omega]

/-- In the selected arc, the age-seven read is the age-six read restricted
to arc lengths six and eight. -/
theorem second_read_filter (a b : Fin 6) (left : Bool) :
    read .secondAtSeven a b left =
      let selected := if left then a else b
      read .firstAtSix a b left && (selected == 2 || selected == 4) := by
  revert a b left
  decide +kernel

theorem read_exact (q : Observation) (seam : Seam p) (row : Row p) (high : Bool) (anchor : Int)
    (left : Bool) (placed : residue p anchor = seam.outgoing.start)
    (incoming : seam.incoming.Clear row) (outgoing : seam.outgoing.Clear row) :
    read q (label seam.incoming.width) (label seam.outgoing.width) left =
      (fifthReplay (planarRule high) (fun y => row (residue p y)) q.age).2 (toward anchor left q.offset) := by
  cases q with
  | firstAtSix =>
    simpa only [read,ageSixLabel_exact,Observation.age,Observation.offset] using
      FifthEdgeAuto.tagBit_exact seam row high anchor left placed incoming outgoing
  | secondAtSeven =>
    let gap := if left then seam.incoming else seam.outgoing
    have second : (fifthReplay (planarRule high) (fun y => row (residue p y)) 7).2 (toward anchor left 2) =
        secondSevenBit (gap.width-1) (fifthPulse (fun y => row (residue p y)) anchor) := by
      cases left
      · exact secondCell_seven_gap _ row high anchor false placed outgoing
      · exact secondCell_seven_gap _ row high anchor true (placed.trans seam.joined.symm) incoming
    have selected : (if left then label seam.incoming.width else label seam.outgoing.width) = label gap.width := by
      cases left <;> rfl
    simp only [Observation.age,Observation.offset,second,← seam.bit_exact row anchor placed incoming outgoing,
      read,selected,seamPulse,pulseLabel_exact,Seam.bit]
    exact seventh_byLabel gap.width seam.bit

theorem read_physical (q : Observation) (seam : Seam p) (row : Row p) (high : Bool)
    (origin anchor : Int) (left upper : Bool) (placed : residue p anchor = seam.outgoing.start)
    (incoming : seam.incoming.Clear row) (outgoing : seam.outgoing.Clear row) :
    read q (label seam.incoming.width) (label seam.outgoing.width) left =
      evolve (planarRule high) q.age (rowSeed origin (fun y => row (residue p y)))
        (q.site origin anchor left upper) := by
  rw [read_exact q seam row high anchor left placed incoming outgoing]
  cases upper
  · exact fifth_exact _ (ruleChoice high) _ origin q.age _
  · exact fifth_above _ (ruleChoice high) _ origin q.age _

theorem label_context_eq (a b : Fin 6) :
    (∀ other : Fin 6, ∀ left : Bool,
      read .firstAtSix a other left = read .firstAtSix b other left ∧
      read .secondAtSeven a other left = read .secondAtSeven b other left) ↔ a = b := by
  revert a b
  decide +kernel

theorem incoming_summary_injective {Summary : Type} (encode : Fin 6 → Summary)
    (decode : Observation → Summary → Fin 6 → Bool → Bool)
    (exactRead : ∀ q a other left, decode q (encode a) other left = read q a other left) :
    ∀ a b, encode a = encode b → a = b := by
  intro a b same
  apply (label_context_eq a b).mp
  intro other left
  constructor <;> rw [← exactRead _ a,← exactRead _ b,same]

/-- A positive arc width in each label class. -/
def representative (tag : Fin 6) : Nat :=
  #[1,4,6,7,8,9][tag.val]'tag.isLt

theorem representatives_bounded : ∀ tag : Fin 6, 0 < representative tag ∧ representative tag ≤ 9 := by
  decide +kernel

private def witnessSeam (a b : Fin 6) : Seam 18 :=
  let before : Fin 19 := ⟨19-representative a,by have h := (representatives_bounded a).1; omega⟩
  let after : Fin 19 := ⟨representative b,by have h := (representatives_bounded b).2; omega⟩
  ⟨⟨before,0⟩,⟨0,after⟩,rfl⟩

private def witnessRow (a b : Fin 6) : Row 18 :=
  let seam := witnessSeam a b
  fun i => i != 0 && i != seam.incoming.start && i != seam.outgoing.stop

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem witness_labels :
    ∀ a b : Fin 6,
      let seam := witnessSeam a b
      let row := witnessRow a b
      seam.incoming.Clear row ∧ seam.outgoing.Clear row ∧
        label seam.incoming.width = a ∧ label seam.outgoing.width = b := by
  unfold TrailColumns.Gap.Clear
  decide +kernel

/-- All contexts are realized in period nineteen, at a common anchor,
for both times, both directions and both planar rules. -/
theorem read_realized (a b : Fin 6) :
    ∃ row : Row 18, row (residue 18 0) = false ∧ ∀ q high left,
      read q a b left =
        (fifthReplay (planarRule high) (fun y => row (residue 18 y)) q.age).2 (toward 0 left q.offset) := by
  obtain ⟨incoming,outgoing,codeA,codeB⟩ := witness_labels a b
  have placed : residue 18 0 = (witnessSeam a b).outgoing.start := rfl
  refine ⟨witnessRow a b,placed ▸ outgoing.1,?_⟩
  intro q high left
  have exactRead := read_exact q (witnessSeam a b) (witnessRow a b) high 0 left placed incoming outgoing
  rwa [codeA,codeB] at exactRead

private def eighthSeam : Seam 23 := ⟨⟨18,0⟩,⟨0,6⟩,rfl⟩

private def eighthSeed (live : Bool) : Row 23 := fun i =>
  i != 0 && i != 6 && i != 18 && i != (if live then 10 else 12)

private theorem eighthSeed_clear (live : Bool) :
    eighthSeam.incoming.Clear (eighthSeed live) ∧ eighthSeam.outgoing.Clear (eighthSeed live) := by
  cases live <;> unfold TrailColumns.Gap.Clear <;> decide +kernel

set_option maxRecDepth 4096 in
private theorem eighthSeed_read (high live : Bool) :
    (fifthReplay (planarRule high) (fun x => eighthSeed live (residue 23 x)) 8).2 3 = live := by
  change (FifthRows.column (fifthReplay (planarRule high) (fun x => eighthSeed live (residue 23 x)) 8) 3).fifth = live
  rw [← congrArg FifthColumn.fifth (fifthCone_exact (planarRule high) (fun x => eighthSeed live (residue 23 x)) 8 3)]
  cases high <;> cases live <;> decide +kernel

/-- Even the full two certified arcs at the anchor cannot determine the
age-eight read three columns away. Varying the next arc changes the bit. -/
theorem eighth_third_needs_more_than_seam (high : Bool) :
    ¬ ∃ decode : Seam 23 → Bool, ∀ (seam : Seam 23) (row : Row 23),
      seam.outgoing.start = 0 → seam.incoming.Clear row → seam.outgoing.Clear row →
      decode seam = (fifthReplay (planarRule high) (fun x => row (residue 23 x)) 8).2 3 := by
  rintro ⟨decode,correct⟩
  have answer (live : Bool) : decode eighthSeam = live := by
    obtain ⟨before,after⟩ := eighthSeed_clear live
    exact (correct eighthSeam (eighthSeed live) rfl before after).trans (eighthSeed_read high live)
  exact Bool.noConfusion ((answer false).symm.trans (answer true))

end CVLab.PeriodicColumns.FifthMixedInterfaces
