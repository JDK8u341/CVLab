import CVLab.MiddleRowAlgebra
import CVLab.QuietRowRuleSeparation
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

private theorem rowRunProduct_live (row : Int → Bool) (x : Int) (n : Nat) :
    rowRunProduct row x n = true ↔ ∀ i < n, row (x+(i : Int)) = true := by
  simp only [rowRunProduct,List.all_eq_true,List.mem_range]

/-- The additional stencil that contributes to the fifth-generation observations. -/
def quietFifthStencil (row : Int → Bool) (x : Int) : Bool :=
  Bool.xor (rowRunProduct row (x+1) 3)
    (Bool.xor (rowRunProduct row x 3) (Bool.xor (rowRunProduct row (x-1) 3)
      (Bool.xor (rowRunProduct row x 4) (rowRunProduct row (x-1) 4))))

private theorem fifthRowReadout_factor (row : Int → Bool) (x : Int) :
    fifthRowReadout row x =
      Bool.xor (rowRunProduct row (x-1) 2) (Bool.xor (rowRunProduct row x 2)
        (Bool.xor (quietFifthStencil row x) (quietFifthStencil row (x-2)))) := by
  have cancel : ∀ a b c d e f g h i j k : Bool,
      (a ^^ (b ^^ (c ^^ (d ^^ (e ^^ (f ^^ (g ^^ (h ^^ (i ^^ j))))))))) =
      (a ^^ (b ^^ ((f ^^ (e ^^ (k ^^ (j ^^ i)))) ^^ (k ^^ (d ^^ (c ^^ (h ^^ g))))))) := by
    decide +kernel
  simpa [fifthRowReadout,fifthRowTerms, quietFifthStencil,
    show x+(-3) = x-3 by omega, show x+(-2) = x-2 by omega, show x+(-1) = x-1 by omega,
    show x-2+1 = x-1 by omega, show x-2-1 = x-3 by omega] using
    cancel (rowRunProduct row (x-1) 2) (rowRunProduct row x 2) (rowRunProduct row (x-3) 3)
      (rowRunProduct row (x-2) 3) (rowRunProduct row x 3) (rowRunProduct row (x+1) 3)
      (rowRunProduct row (x-3) 4) (rowRunProduct row (x-2) 4) (rowRunProduct row (x-1) 4)
      (rowRunProduct row x 4) (rowRunProduct row (x-1) 3)

/-- The fifth generation counts from the two-parent input, with the isolated middle
    configuration already at generation one. -/
def quietReadFive (rule : Rule) {interior : Nat} (x y : Int) :
    Observation (MiddleRowState (interior+2)) := fun state =>
  evolve rule 4 (middleRows (fun _ => false) (readBits state.val) (fun _ => false)) (x,y)

def quietStencil {interior : Nat} (x : Int) : Observation (MiddleRowState (interior+2)) :=
  fun state => quietFifthStencil (quietProfile state) x

private theorem quietRunProduct_eq_pair {interior : Nat} (x : Int) (state : MiddleRowState (interior+2)) :
    rowRunProduct (quietProfile state) x 2 = quietPair x state := by
  have entries : List.range 2 = [0,1] := rfl
  simp [rowRunProduct,entries,quietPair]

theorem quietReadFive_factor (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {interior : Nat} (x y : Int) (visible : y = 0 ∨ y = 2) :
    quietReadFive rule (interior := interior) x y =
      addObservation (quietPair (x-1)) (addObservation (quietPair x)
        (addObservation (quietStencil x) (quietStencil (x-2)))) := by
  funext state
  have fifth := quietFifth_visible_formula rule supported (quietProfile state) (erodeRow_shortGapFree _) x
  unfold quietReadFive
  rw [show 4 = 1+3 by decide,evolve_add]
  change evolve rule 3 (step rule (middleRows (fun _ => false) (readBits state.val) (fun _ => false))) (x,y) = _
  rw [isolatedMiddle_full_step rule supported]
  change evolve rule 3 (threeIdenticalRows (quietProfile state)) (x,y) = _
  have read : evolve rule 3 (threeIdenticalRows (quietProfile state)) (x,y) =
      fifthRowReadout (quietProfile state) x := by
    rcases visible with rfl | rfl
    · exact fifth.1
    · exact fifth.2
  rw [read]
  simp only [fifthRowReadout_factor,quietRunProduct_eq_pair,addObservation,quietStencil]

private theorem quietStencil_outside {interior : Nat} (x : Int) (outside : x < 0 ∨ (interior : Int) ≤ x) :
    quietStencil (interior := interior) x = zeroObservation := by
  funext state
  have support (z : Int) (far : z < 1 ∨ (interior : Int) < z) :
      quietProfile state z = false := by
    apply quietProfile_supported
    omega
  have empty (z : Int) (n : Nat) (positive : 0 < n) (far : z < 1 ∨ (interior : Int) < z+(n : Int)-1) :
      rowRunProduct (quietProfile state) z n = false := by
    apply Bool.eq_false_iff.mpr
    intro live
    have all := (rowRunProduct_live _ _ _).mp live
    rcases far with low | high
    · have first := all 0 positive
      rw [Int.ofNat_zero,Int.add_zero,support z (Or.inl low)] at first
      contradiction
    · have last := all (n-1) (by omega)
      rw [support _ (Or.inr (by omega))] at last
      contradiction
  unfold quietStencil quietFifthStencil zeroObservation
  rw [empty (x+1) 3 (by decide) (by omega),empty x 3 (by decide) (by omega),
    empty (x-1) 3 (by decide) (by omega),empty x 4 (by decide) (by omega),
    empty (x-1) 4 (by decide) (by omega)]
  rfl

def QuietFifthCover (rule : Rule) (interior : Nat) (features : List Nat) : Prop :=
  QuietTemporalCover rule interior features ∧
    ∀ x y : Int, y = 0 ∨ y = 2 → rowSpan (2^(interior+2)) features (quietReadFive rule x y)

def quietFifthFeatures (interior : Nat) : List Nat :=
  quietTemporalFeatures interior ++
    (List.range interior).map (fun x : Nat => tabulate (quietStencil (interior := interior) x))

theorem quietFifthFeatures_size (interior : Nat) :
    (quietFifthFeatures interior).length = interior+(interior-1)+interior := by
  simp [quietFifthFeatures,quietTemporalFeatures_size]

theorem quietFifthFeatures_cover (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (interior : Nat) : QuietFifthCover rule interior (quietFifthFeatures interior) := by
  have mono (f : Observation (MiddleRowState (interior+2)))
      (spans : rowSpan _ (quietTemporalFeatures interior) f) :
      rowSpan _ (quietFifthFeatures interior) f :=
    rowSpan_mono (fun _ present => List.mem_append_left _ present) spans
  constructor
  · intro site
    obtain ⟨first,second,third⟩ := quietTemporalFeatures_cover rule supported interior site
    exact ⟨mono _ first,mono _ second,mono _ third⟩
  · have available (x : Int) : rowSpan _ (quietFifthFeatures interior) (quietStencil (interior := interior) x) := by
      by_cases inside : 0 ≤ x ∧ x < (interior : Int)
      · refine .generator ⟨tabulate (quietStencil x),?_,(tabulate_observation _).symm⟩
        apply List.mem_append_right
        refine List.mem_map.mpr ⟨x.toNat,List.mem_range.mpr (by omega),?_⟩
        rw [Int.toNat_of_nonneg inside.1]
      · rw [quietStencil_outside x (by omega)]
        exact .zero
    intro x y visible
    rw [quietReadFive_factor rule supported x y visible]
    exact .add (mono _ (quietPairAvailable interior (x-1)))
      (.add (mono _ (quietPairAvailable interior x)) (.add (available x) (available (x-2))))

private theorem quietPair_recover_all (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {interior : Nat} {features : List Nat} (keeps : QuietTemporalCover rule interior features) (x : Int) :
    rowSpan _ features (quietPair (interior := interior) x) := by
  apply rowSpan_trans ?_ (quietPairAvailable interior x)
  intro row listed
  obtain ⟨f,present,rfl⟩ := List.mem_map.mp listed
  rw [tabulate_observation]
  exact quietTemporalObservations_recover rule supported keeps f present

private theorem quietStencil_recover (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {interior : Nat} {features : List Nat} (keeps : QuietFifthCover rule interior features) (n : Nat) :
    rowSpan _ features (quietStencil (interior := interior) n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    let x : Int := n
    have delayed : rowSpan _ features (quietStencil (interior := interior) (x-2)) := by
      by_cases nonneg : 2 ≤ n
      · have natCast : ((n-2 : Nat) : Int) = x-2 := by dsimp [x]; omega
        rw [← natCast]
        exact ih (n-2) (by omega)
      · rw [quietStencil_outside (x-2) (Or.inl (by dsimp [x]; omega))]
        exact .zero
    have reads := keeps.2 x 0 (Or.inl rfl)
    let p := quietPair (interior := interior) (x-1)
    let q := quietPair (interior := interior) x
    let delay := quietStencil (interior := interior) (x-2)
    have reconstruct : quietStencil (interior := interior) x =
        addObservation p (addObservation q (addObservation delay (quietReadFive rule x 0))) := by
      rw [quietReadFive_factor rule supported x 0 (Or.inl rfl)]
      funext state
      exact (by decide : ∀ a b c d : Bool, d = (a ^^ (b ^^ (c ^^ (a ^^ (b ^^ (d ^^ c)))))))
        (p state) (q state) (delay state) (quietStencil (interior := interior) x state)
    change rowSpan _ features (quietStencil (interior := interior) x)
    rw [reconstruct]
    exact .add (quietPair_recover_all rule supported keeps.1 _)
      (.add (quietPair_recover_all rule supported keeps.1 _) (.add delayed reads))

private theorem quietRunProduct_sample {interior start length n : Nat}
    (valid : start+length ≤ interior+2) (positive : 0 < n) (x : Int) :
    rowRunProduct (quietProfile (quietRunSample interior start length)) x n =
      decide ((start : Int)+1 ≤ x ∧ x+(n : Int) < ((start+length : Nat) : Int)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [rowRunProduct_live,quietRunSample_profile valid,decide_eq_true_eq]
  constructor
  · intro all
    have first := all 0 positive
    have last := all (n-1) (by omega)
    omega
  · intro both i inside
    omega

private theorem quietStencil_short {interior start length : Nat}
    (valid : start+length ≤ interior+2) (short : length ≤ 4) (x : Int) :
    quietStencil x (quietRunSample interior start length) = false := by
  have none (z : Int) (n : Nat) (atLeast : 3 ≤ n) :
      rowRunProduct (quietProfile (quietRunSample interior start length)) z n = false := by
    rw [quietRunProduct_sample valid (by omega),decide_eq_false (by omega)]
  simp only [quietStencil,quietFifthStencil,none _ 3 (by decide),none _ 4 (by decide),Bool.xor_self]

private theorem quietStencil_on_five {interior start : Nat} (valid : start+5 ≤ interior+2) (x : Int) :
    quietStencil x (quietRunSample interior start 5) = decide ((start : Int) ≤ x ∧ x < (start : Int)+3) := by
  simp only [quietStencil,quietFifthStencil,quietRunProduct_sample valid (by decide : 0 < 3),
    quietRunProduct_sample valid (by decide : 0 < 4)]
  have cases : x < (start : Int) ∨ x = (start : Int) ∨ x = (start : Int)+1 ∨
      x = (start : Int)+2 ∨ (start : Int)+3 ≤ x := by omega
  rcases cases with h | h | h | h | h <;>
    repeat first | rw [decide_eq_true (by omega)] | rw [decide_eq_false (by omega)]
  all_goals decide

private theorem quietStencil_on_six {interior start : Nat} (valid : start+6 ≤ interior+2) (x : Int) :
    quietStencil x (quietRunSample interior start 6) = decide ((start : Int) ≤ x ∧ x < (start : Int)+4) := by
  simp only [quietStencil,quietFifthStencil,quietRunProduct_sample valid (by decide : 0 < 3),
    quietRunProduct_sample valid (by decide : 0 < 4)]
  have cases : x < (start : Int) ∨ x = (start : Int) ∨ x = (start : Int)+1 ∨
      x = (start : Int)+2 ∨ x = (start : Int)+3 ∨ (start : Int)+4 ≤ x := by omega
  rcases cases with h | h | h | h | h | h <;>
    repeat first | rw [decide_eq_true (by omega)] | rw [decide_eq_false (by omega)]
  all_goals decide

private abbrev QuietFifthProbe := Sum (Sum Nat Nat) Nat

private def quietFifthProbes (interior : Nat) : List QuietFifthProbe :=
  (quietRankProbes interior).map Sum.inl ++ (List.range interior).map Sum.inr

private def quietFifthProbeObservation (interior : Nat) :
    QuietFifthProbe → Observation (MiddleRowState (interior+2))
  | .inl item => quietProbeObservation interior item
  | .inr i => quietStencil i

private def quietFifthSamples (interior : Nat) : QuietFifthProbe → List (MiddleRowState (interior+2))
  | .inl item => [quietSample interior item]
  | .inr i =>
    if i < 2 then [quietRunSample interior i 6,quietRunSample interior (i+1) 5]
    else [quietRunSample interior (i-2) 5]

private theorem quietFifth_read_new {interior i j : Nat} (wide : 5 ≤ interior)
    (valid : i < interior) (later : i ≤ j) :
    observationParity (quietFifthSamples interior (.inr i)) (quietFifthProbeObservation interior (.inr j)) =
      decide (i = j) := by
  by_cases early : i < 2
  · have long : i+6 ≤ interior+2 := by omega
    have rest : (i+1)+5 ≤ interior+2 := by omega
    simp only [quietFifthSamples,quietFifthProbeObservation,if_pos early,observationParity,List.foldr_cons,
      List.foldr_nil, Bool.xor_false, quietStencil_on_six long, quietStencil_on_five rest]
    rcases Nat.eq_or_lt_of_le later with same | greater
    · rw [decide_eq_true same,decide_eq_true (by omega),decide_eq_false (by omega)]
      decide
    · rw [decide_eq_false (Nat.ne_of_lt greater)]
      have bounds : ((i : Int) ≤ (j : Int) ∧ (j : Int) < (i : Int)+4) ↔
          (((i+1 : Nat) : Int) ≤ (j : Int) ∧ (j : Int) < ((i+1 : Nat) : Int)+3) := by omega
      simp only [bounds,Bool.xor_self]
  · have fits : (i-2)+5 ≤ interior+2 := by omega
    simp only [quietFifthSamples,quietFifthProbeObservation,if_neg early,observationParity,List.foldr_cons,
      List.foldr_nil, Bool.xor_false, quietStencil_on_five fits]
    congr 1
    apply propext
    omega

private theorem quietFifth_late_on_early (interior : Nat) (item : Sum Nat Nat)
    (listed : item ∈ quietRankProbes interior) (j : Nat) :
    observationParity (quietFifthSamples interior (.inl item)) (quietFifthProbeObservation interior (.inr j)) =
      false := by
  rcases List.mem_append.mp listed with singles | pairs
  · obtain ⟨i,valid,rfl⟩ := List.mem_map.mp singles
    have lim := List.mem_range.mp valid
    simpa only [quietFifthSamples,quietFifthProbeObservation,quietSample,observationParity,List.foldr_cons,
      List.foldr_nil,Bool.xor_false] using
      quietStencil_short (by omega : i+3 ≤ interior+2) (by decide : 3 ≤ 4) j
  · obtain ⟨i,valid,rfl⟩ := List.mem_map.mp pairs
    have lim := List.mem_range.mp valid
    simpa only [quietFifthSamples,quietFifthProbeObservation,quietSample,observationParity,List.foldr_cons,
      List.foldr_nil,Bool.xor_false] using
      quietStencil_short (by omega : i+4 ≤ interior+2) (by decide : 4 ≤ 4) j

private theorem quietFifth_diagonal (interior : Nat) (wide : 5 ≤ interior) :
    ∀ item ∈ quietFifthProbes interior,
      observationParity (quietFifthSamples interior item) (quietFifthProbeObservation interior item) = true := by
  intro item listed
  rcases List.mem_append.mp listed with old | added
  · obtain ⟨p,present,rfl⟩ := List.mem_map.mp old
    simpa only [quietFifthSamples,quietFifthProbeObservation,observationParity,List.foldr_cons,List.foldr_nil,
      Bool.xor_false] using quietProbes_diagonal interior p present
  · obtain ⟨i,present,rfl⟩ := List.mem_map.mp added
    rw [quietFifth_read_new wide (List.mem_range.mp present) (Nat.le_refl i),decide_eq_true rfl]

private theorem quietFifth_ordered (interior : Nat) (wide : 5 ≤ interior) :
    (quietFifthProbes interior).Pairwise (fun earlier later =>
      observationParity (quietFifthSamples interior earlier) (quietFifthProbeObservation interior later) =
        false) := by
  apply List.pairwise_append.mpr
  refine ⟨?_,?_,?_⟩
  · apply List.pairwise_map.mpr
    simpa only [quietFifthSamples,quietFifthProbeObservation,observationParity,List.foldr_cons,List.foldr_nil,
      Bool.xor_false] using quietProbes_ordered interior
  · apply List.pairwise_map.mpr
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj earlier
    have valid : i < interior := by simpa using hi
    simp only [List.getElem_range]
    rw [quietFifth_read_new wide valid (Nat.le_of_lt earlier),decide_eq_false (Nat.ne_of_lt earlier)]
  · intro x old y added
    obtain ⟨item,listed,rfl⟩ := List.mem_map.mp old
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp added
    exact quietFifth_late_on_early interior item listed j

/-- The cumulative second through fifth generation observations have exact
    GF(2) dimension 3m-1 for at least five interior columns. -/
theorem quietFifth_rank_exact (rule : Rule) (supported : rule = life ∨ rule = highLife) (interior : Nat)
    (wide : 5 ≤ interior) :
    (∃ features : List Nat, features.length = 3*interior-1 ∧ QuietFifthCover rule interior features) ∧
      ∀ features : List Nat, QuietFifthCover rule interior features → 3*interior-1 ≤ features.length := by
  constructor
  · refine ⟨quietFifthFeatures interior,?_,quietFifthFeatures_cover rule supported interior⟩
    rw [quietFifthFeatures_size]
    omega
  · intro features keeps
    have size : (quietFifthProbes interior).length = 3*interior-1 := by
      simp [quietFifthProbes,quietRankProbes]
      omega
    rw [← size]
    apply rank_le_parity_sample_features _ (quietFifthSamples interior) (quietFifthProbeObservation interior)
      (quietFifth_diagonal interior wide) (quietFifth_ordered interior wide)
    intro p listed
    rcases List.mem_append.mp listed with old | added
    · obtain ⟨item,present,rfl⟩ := List.mem_map.mp old
      apply quietTemporalObservations_recover rule supported keeps.1
      rw [← quietProbe_layout interior]
      exact List.mem_map.mpr ⟨item,present,rfl⟩
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp added
      exact quietStencil_recover rule supported keeps i

end CVLab
