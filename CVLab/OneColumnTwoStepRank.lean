import CVLab.OneColumnTwoStepCode
import CVLab.ObservationFeatures
import CVLab.Certificates.OneColumnTwoStepRankData

namespace CVLab.CausalColumnSeam.ExteriorCut.OneColumnTwoStep.AffineRank

abbrev Column := Nat → Bool
abbrev LocalRow := Nat × Nat
abbrev BasisRow := Nat × LocalRow

def localResponse (east : Window) (west : Fin 32) : Bool :=
  Bool.xor ((response (label (BitVec.ofFin west))).testBit east.toNat)
    ((response (label 0)).testBit east.toNat)

def probe (origin : Nat) (line : Column) : Window :=
  pack (fun j : Fin 5 => line (origin+j.val))

def atRow (origin table : Nat) : Observation Column :=
  fun line => table.testBit (probe origin line).toNat

def observe (entry : BasisRow) : Observation Column := atRow entry.1 entry.2.2

private def inputRows : List Nat :=
  (List.finRange 32).map fun east => tabulate (localResponse (BitVec.ofFin east))

private def fourRows (right : Bool) (west : Fin 32) : BitVec 4 :=
  pack (fun j : Fin 4 => west.val.testBit (j.val + if right then 1 else 0))

private def widen (right : Bool) (table : Nat) : Nat :=
  tabulate fun west : Fin 32 => table.testBit (fourRows right west).toNat

private theorem widen_shift (origin table : Nat) :
    atRow origin (widen true table) = atRow (origin+1) (widen false table) := by
  funext line
  unfold atRow widen
  change rowObservation 32 (tabulate _) (probe origin line).toFin =
    rowObservation 32 (tabulate _) (probe (origin+1) line).toFin
  rw [tabulate_observation,tabulate_observation]
  have shared : fourRows true (probe origin line).toFin = fourRows false (probe (origin+1) line).toFin := by
    unfold fourRows
    apply congrArg pack
    funext j
    have left := congrFun (bits_pack (fun i : Fin 5 => line (origin+i.val)))
      (⟨j.val+1,by have := j.isLt; omega⟩ : Fin 5)
    have right := congrFun (bits_pack (fun i : Fin 5 => line (origin+1+i.val)))
      (⟨j.val,by have := j.isLt; omega⟩ : Fin 5)
    change (probe origin line).getLsbD (j.val+1) = line (origin+(j.val+1)) at left
    change (probe (origin+1) line).getLsbD j.val = line (origin+1+j.val) at right
    change (probe origin line).toNat.testBit (j.val+1) = (probe (origin+1) line).toNat.testBit j.val
    rw [show (probe origin line).toNat.testBit (j.val+1) = _ from left,
      show (probe (origin+1) line).toNat.testBit j.val = _ from right]
    congr 1
    omega
  rw [shared]

private def frontier : Nat → List LocalRow
  | 0 => []
  | 1 => RankData.frontier1
  | _+2 => RankData.frontier2

private def emitted : Nat → List LocalRow
  | 0 => RankData.emitted0
  | _+1 => RankData.emitted1

private def pending (origin : Nat) : List BasisRow :=
  (frontier origin).map fun row => (origin,row.1,widen false row.2)

private def outgoing (origin : Nat) : List BasisRow :=
  (emitted origin).map fun row => (origin,row)

def basisFrom (origin : Nat) : Nat → List BasisRow
  | 0 => pending origin
  | h+1 => outgoing origin ++ basisFrom (origin+1) h

def basis (height : Nat) : List BasisRow := basisFrom 0 height

private def probesFrom (origin : Nat) : Nat → List (Observation Column)
  | 0 => []
  | h+1 => inputRows.map (atRow origin) ++ probesFrom (origin+1) h

private def inclusionCheck (source target witnesses : List Nat) : Bool :=
  (source.length == witnesses.length) &&
    (source.zip witnesses).all fun (row,pattern) => xorMask target pattern == row

private theorem inclusion_sound {source target witnesses : List Nat}
    (checked : inclusionCheck source target witnesses = true)
    (row : Nat) (member : row ∈ source) : rowSpan 32 target (rowObservation 32 row) := by
  simp only [inclusionCheck,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at checked
  obtain ⟨index,bound,value⟩ := List.mem_iff_getElem.mp member
  have patternBound : index < witnesses.length := checked.1 ▸ bound
  have combined := checked.2 (source[index],witnesses[index])
    (List.mem_iff_getElem.mpr ⟨index,by simp [checked.1,patternBound],by simp⟩)
  change xorMask target witnesses[index] = source[index] at combined
  rw [value] at combined
  rw [← combined]
  exact xorMask_mem _ _ _

private def before (origin : Nat) : List Nat :=
  (frontier origin).map (widen false ∘ Prod.snd) ++ inputRows

private def after (origin : Nat) : List Nat :=
  (emitted origin).map Prod.snd ++ (frontier (origin+1)).map (widen true ∘ Prod.snd)

private def forwardWitness : Nat → List Nat
  | 0 => RankData.forward0
  | 1 => RankData.forward1
  | _+2 => RankData.forward2

private def reverseWitness : Nat → List Nat
  | 0 => RankData.reverse0
  | 1 => RankData.reverse1
  | _+2 => RankData.reverse2

private theorem step_checked (row : Nat) :
    inclusionCheck (before row) (after row) (forwardWitness row) = true ∧
    inclusionCheck (after row) (before row) (reverseWitness row) = true := by
  cases row with
  | zero => decide +kernel
  | succ row =>
    cases row with
    | zero => decide +kernel
    | succ row =>
      change inclusionCheck (before 2) (after 2) (forwardWitness 2) = true ∧
        inclusionCheck (after 2) (before 2) (reverseWitness 2) = true
      decide +kernel

private theorem step_span (row : Nat) (f : Observation Column) :
    FeatureSpan ((pending row).map observe ++ inputRows.map (atRow row)) f ↔
      FeatureSpan ((outgoing row).map observe ++ (pending (row+1)).map observe) f := by
  have same_before : (pending row).map observe ++ inputRows.map (atRow row) = (before row).map (atRow row) := by
    simp only [pending,before,List.map_append,List.map_map]
    rfl
  have same_after : (outgoing row).map observe ++ (pending (row+1)).map observe = (after row).map (atRow row) := by
    simp only [outgoing,pending,after,List.map_append,List.map_map]
    congr 1
    apply List.map_congr_left
    intro entry _
    exact (widen_shift row entry.2).symm
  rw [same_before,same_after]
  constructor <;> apply FeatureSpan.replace
  · intro g member
    obtain ⟨table,present,rfl⟩ := List.mem_map.mp member
    exact FeatureSpan.pull_rows (fun line => (probe row line).toFin)
      (inclusion_sound (step_checked row).1 table present)
  · intro g member
    obtain ⟨table,present,rfl⟩ := List.mem_map.mp member
    exact FeatureSpan.pull_rows (fun line => (probe row line).toFin)
      (inclusion_sound (step_checked row).2 table present)

private theorem basis_span_from (height origin : Nat) (f : Observation Column) :
    FeatureSpan ((pending origin).map observe ++ probesFrom origin height) f ↔
      FeatureSpan ((basisFrom origin height).map observe) f := by
  induction height generalizing origin f with
  | zero => simp [probesFrom,basisFrom]
  | succ height prior =>
    simp only [probesFrom,basisFrom,List.map_append,← List.append_assoc]
    refine (FeatureSpan.append_replace (step_span origin) f).trans ?_
    rw [List.append_assoc]
    exact FeatureSpan.prepend_replace (prior (origin+1)) f

private theorem basis_span (height : Nat) (f : Observation Column) :
    FeatureSpan (probesFrom 0 height) f ↔ FeatureSpan ((basis height).map observe) f :=
  basis_span_from height 0 f

private theorem basis_length_stable (height origin : Nat) (steady : 2 ≤ origin) :
    (basisFrom origin height).length = 14*height+8 := by
  induction height generalizing origin with
  | zero =>
    have form : origin = (origin-2)+2 := by omega
    rw [form]
    rfl
  | succ height prior =>
    have form : origin = (origin-2)+2 := by omega
    rw [basisFrom,List.length_append,prior (origin+1) (by omega)]
    have count : (outgoing origin).length = 14 := by rw [form]; rfl
    omega

def dimension : Nat → Nat
  | 0 => 0
  | 1 => 20
  | h+2 => 14*(h+2)+8

theorem basis_length (height : Nat) : (basis height).length = dimension height := by
  cases height with
  | zero => rfl
  | succ height =>
    cases height with
    | zero => rfl
    | succ height =>
      change (outgoing 0 ++ (outgoing 1 ++ basisFrom 2 height)).length = _
      rw [List.length_append,List.length_append,basis_length_stable height 2 (by decide)]
      change 14+(14+(14*height+8)) = 14*(height+2)+8
      omega


private def point (half : Fin 16) (low : Bool) : Fin 32 :=
  ⟨2*half.val+(if low then 1 else 0),by cases low <;> simp <;> have := half.isLt <;> omega⟩

private def sampleGroup (pivot : Nat) (half : Fin 16) : List (Fin 32) :=
  if half.val &&& (pivot/2) == half.val then
    if pivot.testBit 0 then [point half false,point half true] else [point half false]
  else []

private def sampleWords (pivot : Nat) : List (Fin 32) :=
  (List.finRange 16).flatMap (sampleGroup pivot)

private def sampleLine (origin : Nat) (point : Fin 32) : Column :=
  fun i => if origin ≤ i then point.val.testBit (i-origin) else false

private def samples (entry : BasisRow) : List Column :=
  (sampleWords entry.2.1).map (sampleLine entry.1)

private def localParity (pivot table : Nat) : Bool :=
  observationParity (sampleWords pivot) (rowObservation 32 table)

private theorem probe_sample (origin : Nat) (point : Fin 32) :
    (probe origin (sampleLine origin point)).toFin = point := by
  have same : probe origin (sampleLine origin point) = BitVec.ofFin point := by
    apply BitVec.eq_of_getLsbD_eq
    intro i within
    have packed := congrFun (bits_pack (fun j : Fin 5 => sampleLine origin point (origin+j.val))) ⟨i,within⟩
    change (probe origin (sampleLine origin point)).getLsbD i = _ at packed
    rw [packed]
    simp only [sampleLine,Fin.val_mk,Nat.le_add_right,if_true,Nat.add_sub_cancel_left]
    rfl
  exact congrArg BitVec.toFin same

private theorem parity_map {A B : Type} (items : List A) (lift : A → B) (f : Observation B) :
    observationParity (items.map lift) f = observationParity items (f ∘ lift) := by
  simp only [observationParity,List.foldr_map,Function.comp_def]

private theorem parity_same_row (origin : Nat) (pivot table : Nat) :
    observationParity ((sampleWords pivot).map (sampleLine origin)) (atRow origin table) =
      localParity pivot table := by
  rw [parity_map]
  unfold localParity
  congr 1
  funext word
  change rowObservation 32 table (probe origin (sampleLine origin word)).toFin = _
  rw [probe_sample]

private theorem paired_point (half : Fin 16) (i : Nat) (positive : 0 < i) :
    (point half false).val.testBit i = (point half true).val.testBit i := by
  let j := i-1
  have succ : i = j+1 := by dsimp [j]; omega
  rw [succ,Nat.testBit_add_one,Nat.testBit_add_one]
  have division : (point half false).val / 2 = (point half true).val / 2 := by
    change (2*half.val+0)/2 = (2*half.val+1)/2
    omega
  rw [division]

private theorem future_agrees (start row table : Nat) (ordered : start < row) (half : Fin 16) :
    atRow row table (sampleLine start (point half false)) =
      atRow row table (sampleLine start (point half true)) := by
  unfold atRow probe
  apply congrArg (fun word : Window => table.testBit word.toNat)
  apply congrArg pack
  funext i
  have reached : start ≤ row+i.val := by omega
  simp only [sampleLine,if_pos reached]
  exact paired_point half _ (by omega)

private theorem parity_later (start row pivot table : Nat) (ordered : start < row)
    (containsFirst : pivot.testBit 0 = true) :
    observationParity ((sampleWords pivot).map (sampleLine start)) (atRow row table) = false := by
  rw [parity_map]
  unfold sampleWords
  generalize List.finRange 16 = halves
  induction halves with
  | nil => rfl
  | cons half rest prior =>
    simp only [List.flatMap_cons,sampleGroup,containsFirst,if_true]
    split
    · simp only [observationParity,List.cons_append,List.foldr_cons,Function.comp_apply]
      rw [future_agrees _ _ _ ordered]
      simp only [← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
      exact prior
    · exact prior

private def localDiagonal (rows : List LocalRow) : Bool :=
  rows.all fun (pivot,table) => localParity pivot table

private def localTriangular : List LocalRow → Bool
  | [] => true
  | first::rest =>
    rest.all (fun next => !localParity first.1 next.2) && localTriangular rest

private theorem localTriangular_exact (rows : List LocalRow) (checked : localTriangular rows = true) :
    rows.Pairwise (fun a b => localParity a.1 b.2 = false) := by
  induction rows with
  | nil => exact .nil
  | cons first rest prior =>
    simp only [localTriangular,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true'] at checked
    exact .cons checked.1 (prior checked.2)

private theorem emitted_checked (row : Nat) :
    localDiagonal (emitted row) = true ∧ localTriangular (emitted row) = true ∧
      (emitted row).all (fun entry => entry.1.testBit 0) = true := by
  cases row with
  | zero => decide +kernel
  | succ row =>
    change localDiagonal (emitted 1) = true ∧ localTriangular (emitted 1) = true ∧
      (emitted 1).all (fun entry => entry.1.testBit 0) = true
    decide +kernel

private def widenedFrontier (row : Nat) : List LocalRow :=
  (frontier row).map (fun entry => (entry.1,widen false entry.2))

private theorem frontier_checked (row : Nat) :
    localDiagonal (widenedFrontier row) = true ∧ localTriangular (widenedFrontier row) = true := by
  cases row with
  | zero => decide +kernel
  | succ row =>
    cases row with
    | zero => decide +kernel
    | succ row =>
      change localDiagonal (widenedFrontier 2) = true ∧ localTriangular (widenedFrontier 2) = true
      decide +kernel

private theorem same_row_diagonal (origin : Nat) (rows : List LocalRow)
    (checked : localDiagonal rows = true) (entry : BasisRow) (present : entry ∈ rows.map (origin,·)) :
    observationParity (samples entry) (observe entry) = true := by
  obtain ⟨entry,found,rfl⟩ := List.mem_map.mp present
  exact (parity_same_row _ _ _).trans (List.all_eq_true.mp checked _ found)

private theorem same_row_pairwise (origin : Nat) (rows : List LocalRow)
    (checked : localTriangular rows = true) :
    (rows.map (origin,·)).Pairwise (fun a b => observationParity (samples a) (observe b) = false) := by
  apply List.pairwise_map.mpr
  apply (localTriangular_exact rows checked).imp
  intro a b apart
  exact (parity_same_row _ _ _).trans apart

private theorem basis_rows_at_least (height origin : Nat) (entry : BasisRow)
    (member : entry ∈ basisFrom origin height) : origin ≤ entry.1 := by
  induction height generalizing origin with
  | zero =>
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp member
    exact Nat.le_refl _
  | succ height prior =>
    rcases List.mem_append.mp member with localRows|later
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp localRows
      exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_succ _) (prior (origin+1) later)

private theorem basis_diagonal (height origin : Nat) (entry : BasisRow) (member : entry ∈ basisFrom origin height) :
    observationParity (samples entry) (observe entry) = true := by
  induction height generalizing origin with
  | zero =>
    apply same_row_diagonal origin (widenedFrontier origin) (frontier_checked origin).1
    simpa only [widenedFrontier,List.map_map] using member
  | succ height prior =>
    rcases List.mem_append.mp member with localRows|later
    · exact same_row_diagonal origin (emitted origin) (emitted_checked origin).1 entry localRows
    · exact prior (origin+1) later

private theorem basis_pairwise (height origin : Nat) :
    (basisFrom origin height).Pairwise (fun a b => observationParity (samples a) (observe b) = false) := by
  induction height generalizing origin with
  | zero =>
    simpa only [basisFrom,pending,widenedFrontier,List.map_map] using
      same_row_pairwise origin (widenedFrontier origin) (frontier_checked origin).2
  | succ height prior =>
    apply List.pairwise_append.mpr
    refine ⟨same_row_pairwise origin (emitted origin) (emitted_checked origin).2.1,
      prior (origin+1),?_⟩
    intro a early b late
    obtain ⟨localRow,listed,rfl⟩ := List.mem_map.mp early
    have starts := basis_rows_at_least height (origin+1) b late
    exact parity_later origin b.1 localRow.1 b.2.2 (by omega)
      (List.all_eq_true.mp (emitted_checked origin).2.2 _ listed)


private def probeTable (east : Window) : Nat := tabulate (localResponse east)

private theorem probesFrom_exact (start height : Nat) (f : Observation Column) :
    f ∈ probesFrom start height ↔
      ∃ row, start ≤ row ∧ row < start+height ∧ ∃ east, f = atRow row (probeTable east) := by
  induction height generalizing start with
  | zero =>
    constructor
    · intro listed
      exact False.elim (List.not_mem_nil listed)
    · rintro ⟨row,lo,hi,_,_⟩
      omega
  | succ height prior =>
    have localExact :
        f ∈ inputRows.map (atRow start) ↔ ∃ east, f = atRow start (probeTable east) := by
      simp only [inputRows,List.map_map,List.mem_map]
      constructor
      · rintro ⟨east,_,rfl⟩
        exact ⟨BitVec.ofFin east,rfl⟩
      · rintro ⟨east,rfl⟩
        exact ⟨east.toFin,mem_finRange _,rfl⟩
    rw [probesFrom,List.mem_append,localExact,prior]
    constructor
    · rintro (⟨east,rfl⟩|⟨row,lower,upper,east,rfl⟩)
      · exact ⟨start,Nat.le_refl _,by omega,east,rfl⟩
      · exact ⟨row,by omega,by omega,east,rfl⟩
    · rintro ⟨row,lower,upper,east,rfl⟩
      by_cases head : row = start
      · subst row
        exact Or.inl ⟨east,rfl⟩
      · exact Or.inr ⟨row,by omega,by omega,east,rfl⟩

private def truncate (height : Nat) (line : Column) : Port height := fun j => line j.val

private def pad (port : Port height) : Column :=
  fun j => if inside : j < height+4 then port ⟨j,inside⟩ else false

private theorem truncate_pad (port : Port height) : truncate height (pad port) = port := by
  funext j
  exact dif_pos j.isLt

private def measuredAt (high : Bool) (east : Int → Row 1) (row : Fin height) : Observation (Port height) :=
  fun port => measured high port east row

private theorem zero_slice (row : Fin height) : slice (fun _ => false) row = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  have atBit := congrFun (bits_pack (fun _ : Fin 5 => false)) ⟨i,inside⟩
  change (slice (fun _ => false) row).getLsbD i = false at atBit
  change (slice (fun _ => false) row).getLsbD i = (0#5).getLsbD i
  rw [atBit,BitVec.getLsbD_zero]

private theorem measured_centered (high : Bool) (east : Int → Row 1) (row : Fin height) :
    FeatureSpan.centered (fun _ => false) (measuredAt high east row) ∘ truncate height =
      atRow row.val (probeTable (eastSlice east row)) := by
  funext line
  simp only [Function.comp_apply,FeatureSpan.centered,measuredAt]
  rw [measured_exact,measured_exact,zero_slice,read_response,read_response]
  change _ = rowObservation 32 (tabulate (localResponse (eastSlice east row))) (probe row.val line).toFin
  rw [tabulate_observation]
  rfl

/-- Every requested row and continuation has an affine decoder using these features. -/
def Answers (high : Bool) (height : Nat) (features : List (Observation (Port height))) : Prop :=
  ∀ (east : Int → Row 1) (row : Fin height),
    FeatureSpan (FeatureSpan.constant true :: features) (measuredAt high east row)

/-- Compile basis functions by evaluating a five-row table, with a four-row final boundary. -/
def features (height : Nat) : List (Observation (Port height)) :=
  (basis height).map fun entry => observe entry ∘ pad

theorem features_length (height : Nat) : (features height).length = dimension height := by
  simp only [features,List.length_map,basis_length]

theorem features_answer (high : Bool) (height : Nat) :
    Answers high height (features height) := by
  intro east row
  let readout := measuredAt high east row
  let base : Port height := fun _ => false
  have localMember : atRow row.val (probeTable (eastSlice east row)) ∈ probesFrom 0 height :=
    (probesFrom_exact _ _ _).mpr ⟨row.val,Nat.zero_le _,by have := row.isLt; omega,eastSlice east row,rfl⟩
  have linear := (basis_span height _).mp (.generator localMember)
  rw [← measured_centered high east row] at linear
  have readback := FeatureSpan.pull (pad : Port height → Column) linear
  have centered : FeatureSpan (features height) (FeatureSpan.centered base readout) := by
    simpa only [features,List.map_map,Function.comp_def,truncate_pad] using readback
  change FeatureSpan (FeatureSpan.constant true :: features height) readout
  rw [← FeatureSpan.restore base readout]
  apply BoolSpan.add
  · exact FeatureSpan.replace (fun _ used => .generator (List.mem_cons_of_mem _ used)) centered
  · exact FeatureSpan.const_affine (features height) (readout base)

/-- Any affine decoder, even with arbitrary nonlinear input features, needs this many coordinates. -/
theorem features_lower (high : Bool) (height : Nat) (other : List (Observation (Port height)))
    (answers : Answers high height other) : dimension height ≤ other.length := by
  let base : Port height := fun _ => false
  let pulled := (other.map (FeatureSpan.centered base)).map (fun f => f ∘ truncate height)
  have mapsAll (f : Observation Column) (listed : f ∈ probesFrom 0 height) : FeatureSpan pulled f := by
    obtain ⟨row,_,below,east,rfl⟩ := (probesFrom_exact _ _ _).mp listed
    let index : Fin height := ⟨row,by simpa using below⟩
    let completion := eastWitness index east
    have centered := (FeatureSpan.affine_iff base other _).mp (answers completion index)
    have pulledRead := FeatureSpan.pull (truncate height) centered
    rw [measured_centered high completion index,eastWitness_slice] at pulledRead
    exact pulledRead
  have witnessSpan (entry : BasisRow) (listed : entry ∈ basis height) : FeatureSpan pulled (observe entry) := by
    apply FeatureSpan.replace mapsAll
    exact (basis_span height _).mpr (.generator (List.mem_map_of_mem listed))
  have lower := rank_le_observation_features (basis height) observe samples
    (basis_diagonal height 0) (basis_pairwise height 0) pulled witnessSpan
  simpa only [basis_length,pulled,List.length_map] using lower

theorem minimum_features (high : Bool) (height : Nat) :
    (∃ bank : List (Observation (Port height)), bank.length = dimension height ∧ Answers high height bank) ∧
      ∀ bank : List (Observation (Port height)), Answers high height bank → dimension height ≤ bank.length :=
  ⟨⟨features height,features_length height,features_answer high height⟩,fun bank => features_lower high height bank⟩


private def xorValues : List Bool → Nat → Bool
  | [], _ => false
  | value::rest, choice =>
    if choice.testBit 0 then Bool.xor value (xorValues rest (choice/2))
    else xorValues rest (choice/2)

private theorem xorValues_exact (rows : List Nat) (choice index : Nat) :
    xorValues (rows.map (fun table => table.testBit index)) choice = (xorMask rows choice).testBit index := by
  induction rows generalizing choice with
  | nil => simp [xorValues,xorMask]
  | cons head rest prior =>
    cases use : choice.testBit 0 <;>
      simp only [List.map_cons,xorValues,xorMask,use,if_false,if_true,Bool.false_eq_true,prior,Nat.testBit_xor]

private theorem inclusion_values (source target witnesses : List Nat) (index : Nat)
    (checked : inclusionCheck source target witnesses = true) :
    witnesses.map (xorValues (target.map fun table => table.testBit index)) =
      source.map (fun table => table.testBit index) := by
  simp only [inclusionCheck,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at checked
  apply List.ext_getElem
  · simpa only [List.length_map] using checked.1.symm
  · intro i inWitness inSource
    simp only [List.length_map] at inWitness inSource
    have verified := checked.2 (source[i],witnesses[i])
      (List.mem_iff_getElem.mpr ⟨i,by simp [checked.1,inWitness],by simp⟩)
    change xorMask target witnesses[i] = source[i] at verified
    simp only [List.getElem_map,xorValues_exact,verified]

private def values (rows : List BasisRow) (line : Column) : List Bool :=
  rows.map (fun entry => observe entry line)

private def outputsFrom (origin : Nat) (line : Column) : Nat → List (List Bool)
  | 0 => []
  | h+1 => inputRows.map (fun table => atRow origin table line) :: outputsFrom (origin+1) line h

private def replay (origin : Nat) : Nat → List Bool → List Bool × List (List Bool)
  | 0, features => (features,[])
  | h+1, features =>
    let tail := replay (origin+1) h (features.drop 14)
    let combined := features.take 14 ++ tail.1
    let here := (forwardWitness origin).map (xorValues combined)
    let boundary := (frontier origin).length
    (here.take boundary,here.drop boundary :: tail.2)

private theorem outgoing_length (origin : Nat) : (outgoing origin).length = 14 := by
  cases origin <;> rfl

private theorem replay_exact (height origin : Nat) (line : Column) :
    replay origin height (values (basisFrom origin height) line) =
      (values (pending origin) line,outputsFrom origin line height) := by
  induction height generalizing origin with
  | zero => rfl
  | succ height prior =>
    have partition : values (basisFrom origin (height+1)) line =
        values (outgoing origin) line ++ values (basisFrom (origin+1) height) line := by
      simp only [basisFrom,values,List.map_append]
    have firstLength : (values (outgoing origin) line).length = 14 := by
      simp only [values,List.length_map,outgoing_length]
    have cut := inclusion_values (before origin) (after origin) (forwardWitness origin)
      (probe origin line).toNat (step_checked origin).1
    have lower : (before origin).map (fun table => table.testBit (probe origin line).toNat) =
        values (pending origin) line ++ inputRows.map (fun table => atRow origin table line) := by
      simp only [before,pending,values,List.map_append,List.map_map]
      rfl
    have upper : (after origin).map (fun table => table.testBit (probe origin line).toNat) =
        values (outgoing origin) line ++ values (pending (origin+1)) line := by
      simp only [after,outgoing,pending,values,List.map_append,List.map_map]
      congr 1
      apply List.map_congr_left
      intro entry _
      exact congrFun (widen_shift origin entry.2) line
    rw [lower,upper] at cut
    have boundary : (values (pending origin) line).length = (frontier origin).length := by
      simp only [values,pending,List.length_map]
    rw [partition,replay,← firstLength,List.take_left,List.drop_left,prior (origin+1)]
    change (( (forwardWitness origin).map _).take _, ((forwardWitness origin).map _).drop _ :: _) = _
    rw [cut,← boundary,List.take_left,List.drop_left]
    rfl

/-- Values of the optimal feature bank, in the same order as its local basis. -/
def encodeValues (port : Port height) : List Bool :=
  (features height).map (fun f => f port)

/-- Each list entry holds 32 normalized continuation reads for one row. -/
def decodeValues (height : Nat) (encoded : List Bool) : List (List Bool) :=
  (replay 0 height encoded).2

private theorem outputsFrom_get (origin height : Nat) (line : Column) (row : Fin height) :
    (outputsFrom origin line height)[row.val]?.getD [] =
      inputRows.map (fun table => atRow (origin+row.val) table line) := by
  induction height generalizing origin with
  | zero => exact Fin.elim0 row
  | succ height prior =>
    cases row using Fin.cases with
    | zero => rfl
    | succ row =>
      change (outputsFrom (origin+1) line height)[row.val]?.getD [] = _
      rw [prior (origin+1) row]
      have ordered : origin+1+row.val = origin+(row.val+1) := by omega
      rw [ordered]
      rfl

/-- Read a selected continuation from the normalized observation lists, restoring its constant. -/
def decodeRead (height : Nat) (encoded : List Bool) (row : Fin height) (east : Window) : Bool :=
  Bool.xor (((decodeValues height encoded)[row.val]?.getD [])[east.toNat]?.getD false)
    ((response (label 0)).testBit east.toNat)

theorem decodeRead_exact (high : Bool) (port : Port height) (east : Int → Row 1) (row : Fin height) :
    decodeRead height (encodeValues port) row (eastSlice east row) = measured high port east row := by
  let window := eastSlice east row
  have forward : encodeValues port = values (basis height) (pad port) := by
    simp only [encodeValues,features,values,List.map_map]
    rfl
  have normalized (line : Column) :
      ((inputRows.map (fun table => atRow row.val table line))[window.toNat]?.getD false) =
        atRow row.val (probeTable window) line := by
    have bound : window.toNat < (inputRows.map (fun table => atRow row.val table line)).length := by
      simp only [List.length_map,inputRows,List.length_finRange]
      exact window.isLt
    rw [List.getElem?_eq_getElem bound]
    simp only [Option.getD_some,List.getElem_map,inputRows,List.getElem_finRange,probeTable]
    have same : BitVec.ofFin (Fin.cast (by simp) (⟨window.toNat,by
        simpa only [List.length_finRange] using window.isLt⟩ : Fin (List.finRange 32).length)) = window := by
      apply BitVec.eq_of_toNat_eq
      rfl
    exact congrArg (fun w => atRow row.val (tabulate (localResponse w)) line) same
  change decodeRead height (encodeValues port) row window = _
  simp only [decodeRead,decodeValues,forward,basis,replay_exact,outputsFrom_get,Nat.zero_add,normalized]
  have readNow := congrFun (measured_centered high east row) (pad port)
  simp only [Function.comp_apply,truncate_pad,FeatureSpan.centered,measuredAt] at readNow
  change _ = atRow row.val (probeTable window) (pad port) at readNow
  rw [← readNow,measured_exact high (fun _ => false),zero_slice,read_response]
  change Bool.xor (Bool.xor _ ((response (label 0)).testBit window.toNat)) _ = _
  simp only [Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

end CVLab.CausalColumnSeam.ExteriorCut.OneColumnTwoStep.AffineRank
