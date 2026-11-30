import CVLab.MiddleRowAlgebra
import CVLab.QuietRowEvolution
import CVLab.RankDimension
import CVLab.ObservationPivots

namespace CVLab

def quietProfile {interior : Nat} (state : MiddleRowState (interior+2)) : Int → Bool :=
  erodeRow (readBits state.val)

def quietPair {interior : Nat} (x : Int) : Observation (MiddleRowState (interior+2)) :=
  fun state => quietProfile state x && quietProfile state (x+1)

def quietReadAt (rule : Rule) {interior : Nat} (tick : Nat) (site : Fin interior) :
    Observation (MiddleRowState (interior+2)) := fun state =>
  evolve rule tick (middleRows (fun _ => false) (readBits state.val) (fun _ => false)) ((site.val : Int)+1,0)

def QuietTemporalCover (rule : Rule) (interior : Nat) (features : List Nat) : Prop :=
  ∀ site : Fin interior, rowSpan (2^(interior+2)) features (quietReadAt rule 1 site) ∧
    rowSpan (2^(interior+2)) features (quietReadAt rule 2 site) ∧
    rowSpan (2^(interior+2)) features (quietReadAt rule 3 site)

private theorem quietProfile_supported {interior : Nat} (state : MiddleRowState (interior+2)) :
    ErosionOutputSupported (interior+2) (quietProfile state) := by
  have witness := (erodeRow_image_iff (interior+2) (quietProfile state)).mp
    ⟨readBits state.val, fun x far => middleValue_outside x state far,rfl⟩
  exact witness.1

private theorem quietVisible_first (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {interior : Nat} (site : Fin interior) :
    quietReadAt rule 1 site = (fun state => quietProfile state ((site.val : Int)+1)) := by
  funext state
  exact (isolatedMiddle_visible_next rule supported _ _).1

private theorem endpoints_pair_algebra (a b c : Bool) :
    (b && Bool.xor a c) = Bool.xor (a && b) (b && c) :=
  (by decide : ∀ a b c : Bool, (b && Bool.xor a c) = Bool.xor (a && b) (b && c)) a b c

private theorem quietVisible_second (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {interior : Nat} (site : Fin interior) :
    quietReadAt rule 2 site =
      addObservation (quietPair (site.val : Int)) (quietPair ((site.val : Int)+1)) := by
  funext state
  change step rule (step rule (middleRows (fun _ => false) (readBits state.val) (fun _ => false)))
    ((site.val : Int)+1,0) = _
  rw [isolatedMiddle_full_step rule supported]
  have read := (threeRows_visible_one rule supported (quietProfile state) ((site.val : Int)+1)).1
  change step rule (threeIdenticalRows (quietProfile state)) ((site.val : Int)+1,0) = _
  rw [read, rowEndpoints, endpoints_pair_algebra, Int.add_sub_cancel]
  rfl

private theorem quietVisible_third (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {interior : Nat} (site : Fin interior) :
    quietReadAt rule 3 site = quietReadAt rule 1 site := by
  rw [quietVisible_first rule supported]
  funext state
  change evolve rule (1+2) (middleRows (fun _ => false) (readBits state.val) (fun _ => false))
    ((site.val : Int)+1,0) = _
  rw [evolve_add]
  change evolve rule 2 (step rule (middleRows (fun _ => false) (readBits state.val) (fun _ => false)))
    ((site.val : Int)+1,0) = _
  rw [isolatedMiddle_full_step rule supported]
  have read := (threeRows_visible_two rule supported (quietProfile state)
    (erodeRow_shortGapFree _) ((site.val : Int)+1)).1
  exact read

private def quietColumn {interior : Nat} (index : Nat) : Observation (MiddleRowState (interior+2)) :=
  fun state => quietProfile state ((index : Int)+1)

def quietTemporalObservations (interior : Nat) : List (Observation (MiddleRowState (interior+2))) :=
  (List.range interior).map quietColumn ++
    (List.range (interior-1)).map (fun i : Nat => quietPair ((i : Int)+1))

def quietTemporalFeatures (interior : Nat) : List Nat := (quietTemporalObservations interior).map tabulate

theorem quietTemporalFeatures_size (interior : Nat) :
    (quietTemporalFeatures interior).length = interior + (interior-1) := by
  simp [quietTemporalFeatures, quietTemporalObservations]

private theorem quietTemporalGenerator (interior : Nat) (f : Observation (MiddleRowState (interior+2)))
    (listed : f ∈ quietTemporalObservations interior) : rowSpan _ (quietTemporalFeatures interior) f :=
  .generator ⟨tabulate f,List.mem_map.mpr ⟨f,listed,rfl⟩,(tabulate_observation _).symm⟩

private theorem quietPairAvailable (interior : Nat) (x : Int) :
    rowSpan _ (quietTemporalFeatures interior) (quietPair (interior := interior) x) := by
  by_cases there : 1 ≤ x ∧ x+1 ≤ (interior : Int)
  · apply quietTemporalGenerator
    apply List.mem_append_right
    let index := (x-1).toNat
    have fits : index < interior-1 := by dsimp [index]; omega
    have atColumn : (index : Int)+1 = x := by dsimp [index]; omega
    exact List.mem_map.mpr ⟨index,List.mem_range.mpr fits,by rw [atColumn]⟩
  · have empty : quietPair (interior := interior) x = zeroObservation := by
      funext state
      by_cases early : x ≤ 0
      · simp [quietPair, zeroObservation, quietProfile_supported state x (Or.inl early)]
      · have late : (interior+2 : Nat) - (1 : Int) ≤ x+1 := by omega
        simp [quietPair, zeroObservation, quietProfile_supported state (x+1) (Or.inr late)]
    rw [empty]
    exact .zero

theorem quietTemporalFeatures_cover (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (interior : Nat) : QuietTemporalCover rule interior (quietTemporalFeatures interior) := by
  intro site
  rw [quietVisible_third rule supported, quietVisible_first rule supported, quietVisible_second rule supported]
  have column : rowSpan (2^(interior+2)) (quietTemporalFeatures interior) (quietColumn site.val) := by
    apply quietTemporalGenerator
    exact List.mem_append_left _ (List.mem_map.mpr ⟨site.val,List.mem_range.mpr site.isLt,rfl⟩)
  exact ⟨column,.add (quietPairAvailable interior site.val) (quietPairAvailable interior ((site.val : Int)+1)),column⟩

private theorem quietPair_recover (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {interior : Nat} {features : List Nat} (keeps : QuietTemporalCover rule interior features)
    (i : Nat) (inside : i < interior-1) :
    rowSpan _ features (quietPair (interior := interior) ((i : Int)+1)) := by
  induction i with
  | zero =>
    have available := (keeps ⟨0,by omega⟩).2.1
    rw [quietVisible_second rule supported] at available
    have empty : quietPair (interior := interior) 0 = zeroObservation := by
      funext state
      simp [quietPair, zeroObservation, quietProfile_supported state 0 (Or.inl (by omega))]
    change rowSpan _ features (addObservation (quietPair 0) (quietPair 1)) at available
    rw [empty] at available
    have neutral : addObservation zeroObservation (quietPair (interior := interior) 1) = quietPair 1 := by
      funext state
      simp [addObservation,zeroObservation]
    rwa [neutral] at available
  | succ i ih =>
    have prev := ih (by omega)
    have next := (keeps ⟨i+1,by omega⟩).2.1
    rw [quietVisible_second rule supported] at next
    have cancel (a b : Bool) : Bool.xor a (Bool.xor a b) = b := by cases a <;> cases b <;> decide
    have eq : addObservation (quietPair (interior := interior) ((i : Int)+1))
        (addObservation (quietPair ((i : Int)+1)) (quietPair (((i+1 : Nat) : Int)+1))) =
        quietPair (((i+1 : Nat) : Int)+1) := by
      funext state
      exact cancel _ _
    rw [← eq]
    apply BoolSpan.add prev
    have cast := show ((i+1 : Nat) : Int) = (i : Int)+1 by omega
    simpa only [cast] using next

theorem quietTemporalObservations_recover (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {interior : Nat} {features : List Nat} (keeps : QuietTemporalCover rule interior features)
    (f : Observation (MiddleRowState (interior+2))) (listed : f ∈ quietTemporalObservations interior) :
    rowSpan _ features f := by
  rcases List.mem_append.mp listed with single | pair
  · obtain ⟨i,valid,rfl⟩ := List.mem_map.mp single
    have current := (keeps ⟨i,List.mem_range.mp valid⟩).1
    rw [quietVisible_first rule supported] at current
    exact current
  · obtain ⟨i,valid,rfl⟩ := List.mem_map.mp pair
    exact quietPair_recover rule supported keeps i (List.mem_range.mp valid)

private def quietRunSample (interior start length : Nat) : MiddleRowState (interior+2) :=
  ⟨packBits (fun i => decide (start ≤ i ∧ i < start+length)) 0 (interior+2), packBits_bound _ _⟩

private theorem quietRunSample_read {interior start length : Nat} (valid : start+length ≤ interior+2) (x : Int) :
    readBits (quietRunSample interior start length).val x =
      decide ((start : Int) ≤ x ∧ x < ((start+length : Nat) : Int)) := by
  by_cases nonneg : 0 ≤ x
  · by_cases inside : x.toNat < interior+2
    · simp only [quietRunSample, readBits, if_pos nonneg, testBit_packBits, Nat.zero_le, Nat.zero_add, true_and,
        if_pos inside]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      omega
    · have outside : ¬ ((start : Int) ≤ x ∧ x < ((start+length : Nat) : Int)) := by omega
      simp only [quietRunSample, readBits, if_pos nonneg, testBit_packBits, Nat.zero_le, Nat.zero_add, true_and,
        if_neg inside, decide_eq_false outside]
  · have outside : ¬ ((start : Int) ≤ x ∧ x < ((start+length : Nat) : Int)) := by omega
    simp only [readBits, if_neg nonneg, decide_eq_false outside]

private theorem quietRunSample_profile {interior start length : Nat} (valid : start+length ≤ interior+2) (x : Int) :
    quietProfile (quietRunSample interior start length) x =
      decide ((start : Int)+1 ≤ x ∧ x+1 < ((start+length : Nat) : Int)) := by
  simp only [quietProfile, erodeRow, rowLiveTriple, quietRunSample_read valid]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true_iff, decide_eq_true_eq]
  omega

private def quietRankProbes (interior : Nat) : List (Sum Nat Nat) :=
  (List.range interior).map Sum.inl ++ (List.range (interior-1)).map Sum.inr

private def quietSample (interior : Nat) : Sum Nat Nat → MiddleRowState (interior+2)
  | .inl i => quietRunSample interior i 3
  | .inr i => quietRunSample interior i 4

private def quietProbeObservation (interior : Nat) : Sum Nat Nat → Observation (MiddleRowState (interior+2))
  | .inl i => quietColumn i
  | .inr i => quietPair ((i : Int)+1)

private theorem quietProbe_layout (interior : Nat) :
    (quietRankProbes interior).map (quietProbeObservation interior) = quietTemporalObservations interior := by
  simp only [quietRankProbes, quietTemporalObservations, List.map_append, List.map_map, Function.comp_apply]
  rfl

private theorem quietSingle_on_single {interior i : Nat} (valid : i < interior) (j : Nat) :
    quietProbeObservation interior (.inl j) (quietSample interior (.inl i)) = decide (i = j) := by
  simp only [quietProbeObservation, quietSample, quietColumn, quietRunSample_profile (by omega : i+3 ≤ interior+2)]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

private theorem quietPair_on_single {interior i : Nat} (valid : i < interior) (j : Nat) :
    quietProbeObservation interior (.inr j) (quietSample interior (.inl i)) = false := by
  simp only [quietProbeObservation, quietSample, quietPair, quietRunSample_profile (by omega : i+3 ≤ interior+2)]
  apply Bool.eq_false_iff.mpr
  intro both
  simp only [Bool.and_eq_true_iff, decide_eq_true_eq] at both
  omega

private theorem quietPair_on_pair {interior i : Nat} (valid : i < interior-1) (j : Nat) :
    quietProbeObservation interior (.inr j) (quietSample interior (.inr i)) = decide (i = j) := by
  simp only [quietProbeObservation, quietSample, quietPair, quietRunSample_profile (by omega : i+4 ≤ interior+2)]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true_iff, decide_eq_true_eq]
  omega

private theorem quietProbes_diagonal (interior : Nat) (item : Sum Nat Nat) (listed : item ∈ quietRankProbes interior) :
    quietProbeObservation interior item (quietSample interior item) = true := by
  rcases List.mem_append.mp listed with singles | pairs
  · obtain ⟨i,valid,rfl⟩ := List.mem_map.mp singles
    rw [quietSingle_on_single (List.mem_range.mp valid)]
    simp
  · obtain ⟨i,valid,rfl⟩ := List.mem_map.mp pairs
    rw [quietPair_on_pair (List.mem_range.mp valid)]
    simp

private theorem quietProbes_ordered (interior : Nat) :
    (quietRankProbes interior).Pairwise
      (fun earlier later => quietProbeObservation interior later (quietSample interior earlier) = false) := by
  apply List.pairwise_append.mpr
  refine ⟨?_,?_,?_⟩
  · apply List.pairwise_map.mpr
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj earlier
    have valid : i < interior := by simpa using hi
    simp only [List.getElem_range]
    rw [quietSingle_on_single valid]
    exact decide_eq_false (Nat.ne_of_lt earlier)
  · apply List.pairwise_map.mpr
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj earlier
    have valid : i < interior-1 := by simpa using hi
    simp only [List.getElem_range]
    rw [quietPair_on_pair valid]
    exact decide_eq_false (Nat.ne_of_lt earlier)
  · intro earlier single later pair
    obtain ⟨i,valid,rfl⟩ := List.mem_map.mp single
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp pair
    exact quietPair_on_single (List.mem_range.mp valid) j

/-- Taken together, generations two, three, and four of the quiet reachable family
    require exactly one feature per interior column and one per adjacent pair. -/
theorem quietTemporal_rank_exact (rule : Rule) (supported : rule = life ∨ rule = highLife) (interior : Nat) :
    (∃ features : List Nat, features.length = interior+(interior-1) ∧ QuietTemporalCover rule interior features) ∧
    ∀ features : List Nat, QuietTemporalCover rule interior features → interior+(interior-1) ≤ features.length := by
  refine ⟨⟨quietTemporalFeatures interior,quietTemporalFeatures_size interior,
    quietTemporalFeatures_cover rule supported interior⟩,?_⟩
  intro features keeps
  let basis := (quietRankProbes interior).map (observationPivot (quietSample interior) (quietProbeObservation interior))
  have checked : triangular (2^(interior+2)) basis = true :=
    observationPivots_triangular _ _ _ (quietProbes_diagonal interior) (quietProbes_ordered interior)
  have size : basis.length = interior+(interior-1) := by
    simp [basis, quietRankProbes]
  rw [← size]
  apply rank_le_linear_features _ basis _ checked
  intro probe present
  obtain ⟨source,listed,rfl⟩ := List.mem_map.mp present
  have relevant : quietProbeObservation interior source ∈ quietTemporalObservations interior := by
    rw [← quietProbe_layout interior]
    exact List.mem_map.mpr ⟨source,listed,rfl⟩
  change rowSpan (2^(interior+2)) features (rowObservation _ (tabulate (quietProbeObservation interior source)))
  rw [tabulate_observation]
  exact quietTemporalObservations_recover rule supported keeps _ relevant

end CVLab
