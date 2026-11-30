import CVLab.QuietVerticalRank
import CVLab.QuietVerticalWidthFiveTable
import CVLab.Certificates.QuietWidthFiveRank

namespace CVLab

/-- Features may compute arbitrary Boolean coordinates of a parent. A word
    query then uses a linear readout of whether that continuation is possible. -/
def QuietVerticalFutureCover (width : Nat) (queries : List (QuietVerticalLabel width) → Prop)
    (features : List Nat) : Prop :=
  ∀ word, queries word → ∃ read : Observation (QuietVerticalParent width),
    rowSpan (2^(width+2)) features read ∧
    ∀ parent, quietVerticalQuiet parent = true → (read parent = true ↔ QuietVerticalFrom parent word)

set_option Elab.async false
set_option maxRecDepth 45000
set_option maxHeartbeats 50000000

private theorem quietFiveRankData_checked :
    quietFiveRankData.all (fun row => row.1.length ≤ 4 &&
      row.1.reverse.foldl widthFiveAdvance widthFiveInitialPool == row.2) = true := by
  decide +kernel

private theorem quietFiveRankBasis_checked :
    verifyBasis 128 (quietFiveRankData.map Prod.snd) quietFiveRankBasis = true := by
  decide +kernel

private theorem quietFiveRankBasis_size : quietFiveRankBasis.length = 67 := by decide +kernel

private theorem quietVerticalFuture_lower_five (features : List Nat)
    (keeps : QuietVerticalFutureCover 5 (fun word => word.length ≤ 4) features) :
    67 ≤ features.length := by
  let gate := @quietVerticalQuiet 5
  let gated := features.map fun row => tabulate (gateObservation gate (rowObservation 128 row))
  have generated (row : Nat) (listed : row ∈ quietFiveRankData.map Prod.snd) :
      rowSpan 128 gated (rowObservation 128 row) := by
    obtain ⟨⟨word,mask⟩,member,rfl⟩ := List.mem_map.mp listed
    have checked := List.all_eq_true.mp quietFiveRankData_checked _ member
    obtain ⟨length,values⟩ := Bool.and_eq_true_iff.mp checked
    have bank : quietVerticalPackedRun (width := 5) (quietVerticalPackedInitial 5) word.reverse = mask := by
      simpa only [widthFiveAdvance_eq,← widthFiveInitial_verified,quietVerticalPackedRun] using beq_iff_eq.mp values
    obtain ⟨read,spans,agrees⟩ := keeps word (of_decide_eq_true length)
    have same : gateObservation gate read = rowObservation 128 mask := by
      funext parent
      have known := quietVerticalFrom_iff_bit (width := 5) parent word
      rw [bank] at known
      by_cases clean : quietVerticalQuiet (width := 5) parent = true
      · apply Bool.eq_iff_iff.mpr
        simpa only [gateObservation,gate,rowObservation,clean,Bool.true_and] using (agrees parent clean).trans known
      · have clear : mask.testBit parent.val = false :=
          Bool.eq_false_iff.mpr (fun h => clean (known.mpr h).1)
        simp [gateObservation,gate,rowObservation,clear,Bool.eq_false_iff.mpr clean]
    rw [← same]
    exact rowSpan_gate gate spans
  have checks := quietFiveRankBasis_checked
  have independent := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checks).1).1
  have rank := rank_le_linear_features 128 quietFiveRankBasis gated independent (by
    intro pivot present
    apply rowSpan_trans generated
    apply (verifyBasis_span checks _).mpr
    exact .generator ⟨pivot.row,List.mem_map.mpr ⟨pivot,present,rfl⟩,rfl⟩)
  simpa only [quietFiveRankBasis_size,gated,List.length_map] using rank

private def profileOfFive (parent : QuietVerticalParent 5) : List Nat :=
  (List.finRange 5).map fun site => quietVerticalSignature parent site.val

private theorem profileOfFive_observations (a b : QuietVerticalParent 5)
    (same : profileOfFive a = profileOfFive b) :
    ∀ site : Fin 5, quietVerticalSignature a site.val = quietVerticalSignature b site.val := by
  intro site
  have equal := congrArg (fun row : List Nat => row[site.val]?.getD 0) same
  unfold profileOfFive at equal
  have bound : site.val < ((List.finRange 5).map fun s => quietVerticalSignature a s.val).length := by simp
  have bound' : site.val < ((List.finRange 5).map fun s => quietVerticalSignature b s.val).length := by simp
  simp only [List.getElem?_eq_getElem bound,List.getElem?_eq_getElem bound',Option.getD_some,
    List.getElem_map,List.getElem_finRange] at equal
  exact equal

private theorem quietFiveProfiles_cover :
    ∀ p : QuietVerticalParent 5, quietVerticalQuiet p = true → profileOfFive p ∈ quietVerticalSignatures 5 := by
  decide +kernel

private theorem quietFiveProfiles_unique : (quietVerticalSignatures 5).Nodup := by
  decide +kernel

private def codeFeature {n : Nat} {Code : Type} [DecidableEq Code] (active : Fin n → Bool)
    (code : Fin n → Code) (name : Code) : Observation (Fin n) :=
  fun state => active state && decide (code state = name)

private theorem rowSpan_code_functions {n : Nat} {Code : Type} [DecidableEq Code]
    (active : Fin n → Bool) (code : Fin n → Code) (answers : Code → Bool)
    (names : List Code) (unique : names.Nodup) :
    rowSpan n (names.map fun name => tabulate (codeFeature active code name))
      (fun state => if code state ∈ names then active state && answers (code state) else false) := by
  induction names with
  | nil =>
    have same : (fun state => if code state ∈ ([] : List Code) then active state && answers (code state) else false) =
        zeroObservation := by funext p; simp [zeroObservation]
    rw [same]
    exact .zero
  | cons name tail ih =>
    obtain ⟨fresh,remaining⟩ := List.nodup_cons.mp unique
    let rest : Observation (Fin n) := fun state =>
      if code state ∈ tail then active state && answers (code state) else false
    have after : rowSpan n ((name::tail).map fun l => tabulate (codeFeature active code l)) rest :=
      rowSpan_mono (fun _ seen => List.mem_cons_of_mem _ seen) (ih remaining)
    have first : rowSpan n ((name::tail).map fun l => tabulate (codeFeature active code l))
        (codeFeature active code name) := .generator ⟨_,List.mem_cons_self,(tabulate_observation _).symm⟩
    by_cases answer : answers name = true
    · have fused : (fun state => if code state ∈ name::tail then active state && answers (code state) else false) =
          addObservation (codeFeature active code name) rest := by
        funext state
        by_cases here : code state = name
        · simp [here,fresh,answer,addObservation,codeFeature,rest]
        · simp [here,addObservation,codeFeature,rest]
      rw [fused]
      exact .add first after
    · have no : answers name = false := Bool.eq_false_iff.mpr answer
      have omitted : (fun state => if code state ∈ name::tail then active state && answers (code state) else false) =
          rest := by
        funext state
        by_cases here : code state = name <;> simp [here,fresh,no,rest]
      rwa [omitted]

private theorem quietVerticalFuture_upper_five :
    ∃ features : List Nat, features.length = 67 ∧ QuietVerticalFutureCover 5 (fun _ => True) features := by
  let names := quietVerticalSignatures 5
  let active := @quietVerticalQuiet 5
  let features := names.map fun name => tabulate (codeFeature active profileOfFive name)
  refine ⟨features,by simp only [features,names,List.length_map,quietVerticalSignatures_five],?_⟩
  intro word _
  let answer (code : List Nat) : Bool := (List.finRange 128).any fun parent =>
    quietVerticalQuiet (width := 5) parent && decide (profileOfFive parent = code) &&
      (quietVerticalPackedRun (width := 5) (quietVerticalPackedInitial 5) word.reverse).testBit parent.val
  refine ⟨_,rowSpan_code_functions active profileOfFive answer names quietFiveProfiles_unique,?_⟩
  intro parent clean
  have present := quietFiveProfiles_cover parent clean
  simp only [names,if_pos present,active,clean,Bool.true_and,answer,List.any_eq_true,
    mem_finRange,true_and,Bool.and_eq_true_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨other,⟨q,profile⟩,read⟩
    have reaches := (quietVerticalFrom_iff_bit (width := 5) other word).mpr read
    exact (quietVerticalFrom_signature other parent q clean (profileOfFive_observations _ _ profile) word).mp reaches
  · intro reaches
    exact ⟨parent,⟨clean,rfl⟩,(quietVerticalFrom_iff_bit (width := 5) parent word).mp reaches⟩

/-- At width five, the full continuation language has exact GF(2) readout
    rank 67. Words of at most four labels already force the lower bound. -/
theorem quietVerticalFutureRank_five_exact :
    (∃ features : List Nat, features.length = 67 ∧ QuietVerticalFutureCover 5 (fun _ => True) features) ∧
    ∀ features : List Nat, QuietVerticalFutureCover 5 (fun word => word.length ≤ 4) features → 67 ≤ features.length :=
  ⟨quietVerticalFuture_upper_five,quietVerticalFuture_lower_five⟩

end CVLab
