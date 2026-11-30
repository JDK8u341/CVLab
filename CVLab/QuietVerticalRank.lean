import CVLab.ObservationPivots
import CVLab.QuietVerticalSignatures

namespace CVLab

/-- A feature list permits a linear readout at every shared column, for every
    fixed quiet neighbor, with correctness required on all quiet parents. -/
def QuietVerticalLinearCover (width : Nat) (features : List Nat) : Prop :=
  ∀ (neighbor : QuietVerticalParent width), quietVerticalQuiet neighbor = true →
    ∀ site : Fin width, ∃ read : Observation (QuietVerticalParent width),
      rowSpan (2^(width+2)) features read ∧
      ∀ parent, quietVerticalQuiet parent = true →
        read parent = (quietVerticalOutput parent neighbor).val.testBit site.val

private def quietRankIndicator {width : Nat} (query : Bool × Fin width) :
    Observation (QuietVerticalParent width) :=
  fun parent => quietVerticalQuiet parent &&
    (quietVerticalSignature parent query.2.val == 1+bit query.1)

private def quietRankQueries (width : Nat) : List (Bool × Fin width) :=
  ((List.finRange width).map fun x => (false,x)) ++
    ((List.finRange width).map fun x => (true,x))

private theorem quietRankQueries_length (width : Nat) :
    (quietRankQueries width).length = 2*width := by simp [quietRankQueries]; omega

private theorem quietRankQueries_mem {width : Nat} (query : Bool × Fin width) :
    query ∈ quietRankQueries width := by
  rcases query with ⟨two,site⟩
  cases two
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨site,mem_finRange _,rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨site,mem_finRange _,rfl⟩)

private theorem quietRankIndicator_read {width : Nat} (query : Bool × Fin width)
    (parent neighbor : QuietVerticalParent width) (quiet : quietVerticalQuiet parent = true)
    (count : quietVerticalSignature neighbor query.2.val = 1+bit (!query.1)) :
    quietRankIndicator query parent = (quietVerticalOutput parent neighbor).val.testBit query.2.val := by
  rw [quietVerticalOutput_bit,quietVerticalCount_signatures,count]
  have fact : ∀ (two : Bool) (value : Nat),
      (value == 1+bit two) = (value+(1+bit (!two)) == 3) := by
    intro two value
    cases two <;> apply Bool.eq_iff_iff.mpr <;> simp [bit,beq_iff_eq] <;> omega
  simpa only [quietRankIndicator,quiet,Bool.true_and] using fact query.1 (quietVerticalSignature parent query.2.val)

private theorem quietVerticalLinearCover_upper (width : Nat) :
    ∃ features : List Nat, features.length = 2*width ∧ QuietVerticalLinearCover width features := by
  let features := (quietRankQueries width).map (fun query => tabulate (quietRankIndicator query))
  have spans (query : Bool × Fin width) : rowSpan _ features (quietRankIndicator query) :=
    .generator ⟨_,List.mem_map.mpr ⟨query,quietRankQueries_mem _,rfl⟩,(tabulate_observation _).symm⟩
  refine ⟨features,by simp [features,quietRankQueries_length],?_⟩
  intro neighbor quiet site
  have allowed := quietVerticalSignature_le_two neighbor quiet site.val
  have cases : quietVerticalSignature neighbor site.val = 0 ∨
      quietVerticalSignature neighbor site.val = 1 ∨ quietVerticalSignature neighbor site.val = 2 := by omega
  rcases cases with zero | one | two
  · refine ⟨zeroObservation,.zero,fun parent parentQuiet => ?_⟩
    rw [quietVerticalOutput_bit,quietVerticalCount_signatures,zero,Nat.add_zero,zeroObservation]
    symm
    apply Bool.eq_false_iff.mpr
    intro live
    have atThree := beq_iff_eq.mp live
    have cap := quietVerticalSignature_le_two parent parentQuiet site.val
    omega
  · exact ⟨quietRankIndicator (true,site),spans _,fun parent parentQuiet =>
      quietRankIndicator_read (true,site) parent neighbor parentQuiet one⟩
  · exact ⟨quietRankIndicator (false,site),spans _,fun parent parentQuiet =>
      quietRankIndicator_read (false,site) parent neighbor parentQuiet two⟩

private def quietRankSampleRow {width : Nat} (query : Bool × Fin width) (x : Int) : Bool :=
  decide (x = (query.2.val : Int)-1 ∨ (query.1 = true ∧ x = (query.2.val : Int)))

private def quietRankSample {width : Nat} (query : Bool × Fin width) : QuietVerticalParent width :=
  quietVerticalClip width (quietRankSampleRow query)

private theorem quietRankSample_quiet {width : Nat} (query : Bool × Fin width) :
    quietVerticalQuiet (quietRankSample query) = true := by
  apply quietVerticalQuiet_clip
  intro x
  apply Bool.eq_false_iff.mpr
  intro live
  have west := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp live).1).1
  have east := (Bool.and_eq_true_iff.mp live).2
  simp only [quietRankSampleRow,decide_eq_true_eq] at west east
  omega

private theorem quietRankSample_count {width : Nat} (query : Bool × Fin width) (x : Fin width) :
    quietVerticalSignature (quietRankSample query) x.val =
      bit (quietRankSampleRow query ((x.val : Int)-1)) + bit (quietRankSampleRow query x.val) +
        bit (quietRankSampleRow query ((x.val : Int)+1)) := by
  have bound := x.isLt
  unfold quietVerticalSignature quietRankSample
  rw [quietVerticalRead_clip width _ ((x.val : Int)-1) (by omega),
    quietVerticalRead_clip width _ (x.val : Int) (by omega),
    quietVerticalRead_clip width _ ((x.val : Int)+1) (by omega)]

private theorem quietRankSample_diagonal {width : Nat} (query : Bool × Fin width) :
    quietRankIndicator query (quietRankSample query) = true := by
  rcases query with ⟨two,x⟩
  simp only [quietRankIndicator,quietRankSample_quiet,Bool.true_and,quietRankSample_count]
  cases two <;> simp [quietRankSampleRow,bit,show (x.val : Int)-1 ≠ x.val by omega,
    show (x.val : Int) ≠ (x.val : Int)-1 by omega,show (x.val : Int)+1 ≠ (x.val : Int)-1 by omega,
    show (x.val : Int)+1 ≠ x.val by omega]

private theorem quietRankSample_later {width : Nat} (two : Bool) (i j : Fin width) (later : i.val < j.val) :
    quietRankIndicator (two,j) (quietRankSample (two,i)) = false := by
  have noFirst : (j.val : Int)-1 ≠ (i.val : Int)-1 := by omega
  have noCenter : (j.val : Int) ≠ (i.val : Int)-1 := by omega
  have noLast : (j.val : Int)+1 ≠ (i.val : Int)-1 := by omega
  have noThird : (j.val : Int)+1 ≠ (i.val : Int) := by omega
  have noMiddle : (j.val : Int) ≠ (i.val : Int) := by omega
  simp only [quietRankIndicator,quietRankSample_quiet,Bool.true_and,quietRankSample_count]
  cases two
  · simp [quietRankSampleRow,bit,noFirst,noCenter,noLast]
  · simp only [quietRankSampleRow,Prod.fst,Prod.snd,noFirst,noCenter,noLast,noThird,noMiddle,
      false_or,and_false,decide_false,bit]
    split <;> decide

private theorem quietRankSample_one_cross {width : Nat} (i j : Fin width) :
    quietRankIndicator (true,j) (quietRankSample (false,i)) = false := by
  simp only [quietRankIndicator,quietRankSample_quiet,Bool.true_and,quietRankSample_count,
    quietRankSampleRow,Prod.fst,Prod.snd,Bool.false_eq_true,false_and,or_false,bit]
  by_cases left : (j.val : Int)-1 = (i.val : Int)-1
  · have middle : (j.val : Int) ≠ (i.val : Int)-1 := by omega
    have right : (j.val : Int)+1 ≠ (i.val : Int)-1 := by omega
    simp [left,middle,right]
  · by_cases middle : (j.val : Int) = (i.val : Int)-1
    · have right : (j.val : Int)+1 ≠ (i.val : Int)-1 := by omega
      simp [left,middle,right,show (i.val : Int)-1 ≠ i.val by omega,show (i.val : Int) ≠ (i.val : Int)-1 by omega]
    · by_cases right : (j.val : Int)+1 = (i.val : Int)-1 <;> simp [left,middle,right]

private theorem quietRankQueries_ordered (width : Nat) :
    (quietRankQueries width).Pairwise (fun a b => quietRankIndicator b (quietRankSample a) = false) := by
  have group (two : Bool) : ((List.finRange width).map fun x => (two,x)).Pairwise
      (fun a b => quietRankIndicator b (quietRankSample a) = false) := by
    apply List.pairwise_map.mpr
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj earlier
    rw [List.getElem_finRange,List.getElem_finRange]
    exact quietRankSample_later two _ _ earlier
  apply List.pairwise_append.mpr
  refine ⟨group false,group true,?_⟩
  intro a aPresent b bPresent
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp aPresent
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp bPresent
  exact quietRankSample_one_cross i j

def gateObservation {n : Nat} (gate : Fin n → Bool) (f : Observation (Fin n)) : Observation (Fin n) :=
  fun state => gate state && f state

theorem rowSpan_gate {n : Nat} (gate : Fin n → Bool) {features : List Nat} {f : Observation (Fin n)}
    (spans : rowSpan n features f) :
    rowSpan n (features.map fun row => tabulate (gateObservation gate (rowObservation n row))) (gateObservation gate f) := by
  induction spans with
  | zero =>
    have empty : gateObservation gate zeroObservation = zeroObservation := by funext x; simp [gateObservation,zeroObservation]
    rw [empty]
    exact .zero
  | generator seed =>
    obtain ⟨row,listed,rfl⟩ := seed
    exact .generator ⟨_,List.mem_map.mpr ⟨row,listed,rfl⟩,(tabulate_observation _).symm⟩
  | @add f g _ _ first second =>
    have same : gateObservation gate (addObservation f g) =
        addObservation (gateObservation gate f) (gateObservation gate g) := by
      funext state
      cases choice : gate state <;> simp [gateObservation,addObservation,choice]
    rw [same]
    exact .add first second

/-- Independently of width, exactly two GF(2) features per observed column
    suffice and are necessary for all quiet-neighbor readouts at a cut. -/
theorem quietVerticalLinearRank_exact (width : Nat) :
    (∃ features : List Nat, features.length = 2*width ∧ QuietVerticalLinearCover width features) ∧
      ∀ features : List Nat, QuietVerticalLinearCover width features → 2*width ≤ features.length := by
  refine ⟨quietVerticalLinearCover_upper width,?_⟩
  intro features cover
  let basis := (quietRankQueries width).map (observationPivot quietRankSample quietRankIndicator)
  have checked : triangular (2^(width+2)) basis = true :=
    observationPivots_triangular _ _ _ (fun query _ => quietRankSample_diagonal query)
      (quietRankQueries_ordered width)
  let gated := features.map fun row => tabulate (gateObservation quietVerticalQuiet (rowObservation (2^(width+2)) row))
  have captured (query : Bool × Fin width) : rowSpan _ gated (quietRankIndicator query) := by
    let neighbor := verticalSignatureProbe query.2 (!query.1)
    have count := verticalSignatureProbe_read query.2 (!query.1)
    obtain ⟨read,spans,agrees⟩ :=
      cover neighbor (verticalSignatureProbe_quiet query.2 (!query.1)) query.2
    have gatedSpan := rowSpan_gate quietVerticalQuiet spans
    have same : gateObservation quietVerticalQuiet read = quietRankIndicator query := by
      funext parent
      by_cases quiet : quietVerticalQuiet parent = true
      · simp only [gateObservation,quiet,Bool.true_and]
        rw [agrees parent quiet,quietRankIndicator_read query parent neighbor quiet count]
      · have loud : quietVerticalQuiet parent = false := Bool.eq_false_iff.mpr quiet
        simp [gateObservation,quietRankIndicator,loud]
    rwa [same] at gatedSpan
  have rank := rank_le_linear_features (2^(width+2)) basis gated checked (by
    intro p present
    obtain ⟨query,_,rfl⟩ := List.mem_map.mp present
    change rowSpan _ gated (rowObservation _ (tabulate (quietRankIndicator query)))
    rw [tabulate_observation]
    exact captured query)
  simpa only [basis,gated,List.length_map,quietRankQueries_length] using rank

end CVLab
