import CVLab.MiddleRowAlgebra
import CVLab.RankDimension

namespace CVLab

private def probeState (width : Nat) (cells : List Int) : MiddleRowState width :=
  ⟨packBits (fun i => cells.contains (i : Int)) 0 width, packBits_bound _ _⟩

private def CellsInWidth (width : Nat) (cells : List Int) : Prop :=
  ∀ x ∈ cells, 0 ≤ x ∧ x < (width : Int)

private theorem probeState_read {width : Nat} (cells : List Int) (supported : CellsInWidth width cells)
    (x : Int) : middleValue x (probeState width cells) = cells.contains x := by
  by_cases within : 0 ≤ x ∧ x < (width : Int)
  · have inside : x.toNat < width := by omega
    simp [middleValue, readBits, within.1, probeState, testBit_packBits, inside, Int.toNat_of_nonneg within.1]
  · rw [middleValue_outside x _ (by omega)]
    symm
    apply Bool.eq_false_iff.mpr
    intro member
    exact within (supported x (List.contains_iff_mem.mp member))

private theorem probeSecond_short {width : Nat} (cells : List Int) (inWidth : CellsInWidth width cells)
    (length : cells.length ≤ 1) (x : Int) : middleSecond x (probeState width cells) = false := by
  apply Bool.eq_false_iff.mpr
  intro alive
  have options := (middleSecond_on x _).mp alive
  simp only [probeState_read cells inWidth, List.contains_iff_mem] at options
  cases cells with
  | nil => simp at options
  | cons head tail =>
    have empty : tail = [] := by
      apply List.length_eq_zero_iff.mp
      simp only [List.length_cons] at length
      omega
    subst tail
    simp only [List.mem_cons, List.not_mem_nil, or_false] at options
    omega

private theorem probeThird_short {width : Nat} (cells : List Int) (inWidth : CellsInWidth width cells)
    (length : cells.length ≤ 2) (x : Int) : middleThird x (probeState width cells) = false := by
  apply Bool.eq_false_iff.mpr
  intro alive
  have options := (middleThird_on x _).mp alive
  simp only [probeState_read cells inWidth, List.contains_iff_mem] at options
  cases cells with
  | nil => simp at options
  | cons head tail =>
    cases tail with
    | nil =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at options
      omega
    | cons next rest =>
      have empty : rest = [] := by
        apply List.length_eq_zero_iff.mp
        simp only [List.length_cons] at length
        omega
      subst rest
      simp only [List.mem_cons, List.not_mem_nil, or_false] at options
      omega

private theorem probeSecond_pair {width : Nat} (left right : Int) (different : left ≠ right)
    (inWidth : CellsInWidth width [left,right]) (x : Int) :
    middleSecond x (probeState width [left,right]) = true ↔
      x-1 ≤ left ∧ left ≤ x+1 ∧ x-1 ≤ right ∧ right ≤ x+1 := by
  rw [middleSecond_on]
  simp only [probeState_read [left,right] inWidth, List.contains_iff_mem, List.mem_cons,
    List.not_mem_nil, or_false]
  omega

private theorem probeThird_triple {width : Nat} (y : Int)
    (inWidth : CellsInWidth width [y-1,y,y+1]) (x : Int) :
    middleThird x (probeState width [y-1,y,y+1]) = true ↔ x = y := by
  rw [middleThird_on]
  simp only [probeState_read [y-1,y,y+1] inWidth, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false]
  omega

private structure MiddleRankProbe (width : Nat) where
  observe : Observation (MiddleRowState width)
  cells : List Int

private def constantProbe (width : Nat) : MiddleRankProbe width := ⟨middleConstant, []⟩
private def bitProbe (width i : Nat) : MiddleRankProbe width := ⟨middleValue (i : Int), [i]⟩
private def pairProbe (width i : Nat) : MiddleRankProbe width :=
  ⟨middleSecond (i : Int), [(i : Int)-1,(i : Int)+1]⟩
private def leftProbe (width : Nat) : MiddleRankProbe width := ⟨middleSecond 0, [0,1]⟩
private def rightProbe (width : Nat) : MiddleRankProbe width :=
  ⟨middleSecond ((width : Int)-1), [(width : Int)-2,(width : Int)-1]⟩
private def tripleProbe (width i : Nat) : MiddleRankProbe width :=
  ⟨middleThird (i : Int), [(i : Int)-1,i,(i : Int)+1]⟩

private def probeBits (width : Nat) : List (MiddleRankProbe width) :=
  (List.range width).map (bitProbe width)
private def probePairs (width : Nat) : List (MiddleRankProbe width) :=
  (middleCoreColumns width).map (pairProbe width)
private def probeEdges (width : Nat) : List (MiddleRankProbe width) := [leftProbe width, rightProbe width]
private def probeTriples (width : Nat) : List (MiddleRankProbe width) :=
  (middleCoreColumns width).map (tripleProbe width)

private def allProbes (width : Nat) : List (MiddleRankProbe width) :=
  [constantProbe width] ++ probeBits width ++ probePairs width ++ probeEdges width ++ probeTriples width

private theorem probe_layout (width : Nat) : (allProbes width).map MiddleRankProbe.observe =
    middleLinearObservations width := by
  simp only [allProbes, middleLinearObservations, List.map_append, probeBits, probePairs, probeEdges,
    probeTriples, List.map_map, List.map_cons, List.map_nil, Function.comp_apply]
  rfl

private theorem probeBit_support {width i : Nat} (valid : i < width) :
    CellsInWidth width (bitProbe width i).cells := by
  intro x included
  simp only [bitProbe, List.mem_cons, List.not_mem_nil, or_false] at included
  omega

private theorem probePair_support {width i : Nat} (valid : i ∈ middleCoreColumns width) :
    CellsInWidth width (pairProbe width i).cells := by
  have bounds := middleCoreColumns_mem.mp valid
  intro x included
  simp only [pairProbe, List.mem_cons, List.not_mem_nil, or_false] at included
  omega

private theorem probeLeft_support {width : Nat} (enough : 3 ≤ width) :
    CellsInWidth width (leftProbe width).cells := by
  intro x included
  simp only [leftProbe, List.mem_cons, List.not_mem_nil, or_false] at included
  omega

private theorem probeRight_support {width : Nat} (enough : 3 ≤ width) :
    CellsInWidth width (rightProbe width).cells := by
  intro x included
  simp only [rightProbe, List.mem_cons, List.not_mem_nil, or_false] at included
  omega

private theorem probeTriple_support {width i : Nat} (valid : i ∈ middleCoreColumns width) :
    CellsInWidth width (tripleProbe width i).cells := by
  have bounds := middleCoreColumns_mem.mp valid
  intro x included
  simp only [tripleProbe, List.mem_cons, List.not_mem_nil, or_false] at included
  omega

private theorem everyProbe_supported {width : Nat} (enough : 3 ≤ width) (probe : MiddleRankProbe width)
    (listed : probe ∈ allProbes width) : CellsInWidth width probe.cells := by
  simp only [allProbes, probeBits, probePairs, probeEdges, probeTriples,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with ((((rfl | bits) | pairs) | (rfl | rfl)) | triples)
  · intro x absent
    cases absent
  · obtain ⟨i,valid,rfl⟩ := List.mem_map.mp bits
    exact probeBit_support (List.mem_range.mp valid)
  · obtain ⟨i,valid,rfl⟩ := List.mem_map.mp pairs
    exact probePair_support valid
  · exact probeLeft_support enough
  · exact probeRight_support enough
  · obtain ⟨i,valid,rfl⟩ := List.mem_map.mp triples
    exact probeTriple_support valid

private def probeTest {width : Nat} (probe : MiddleRankProbe width) : MiddleRowState width :=
  probeState width probe.cells

private theorem probes_diagonal {width : Nat} (enough : 3 ≤ width) (probe : MiddleRankProbe width)
    (listed : probe ∈ allProbes width) : probe.observe (probeTest probe) = true := by
  have inWidth := everyProbe_supported enough probe listed
  simp only [allProbes, probeBits, probePairs, probeEdges, probeTriples,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with ((((rfl | bits) | pairs) | (rfl | rfl)) | triples)
  · rfl
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp bits
    change middleValue (i : Int) (probeState width [i]) = true
    rw [probeState_read [(i : Int)] inWidth]
    simp
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp pairs
    change middleSecond (i : Int) (probeState width [(i : Int)-1,(i : Int)+1]) = true
    exact (probeSecond_pair _ _ (by omega) inWidth _).mpr (by omega)
  · change middleSecond (0 : Int) (probeState width [0,1]) = true
    exact (probeSecond_pair _ _ (by omega) inWidth _).mpr (by omega)
  · change middleSecond ((width : Int)-1) (probeState width [(width : Int)-2,(width : Int)-1]) = true
    exact (probeSecond_pair _ _ (by omega) inWidth _).mpr (by omega)
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp triples
    change middleThird (i : Int) (probeState width [(i : Int)-1,i,(i : Int)+1]) = true
    exact (probeThird_triple _ inWidth _).mpr rfl

private def ProbeOrder {width : Nat} (earlier later : MiddleRankProbe width) : Prop :=
  later.observe (probeTest earlier) = false

private theorem probeBits_ordered (width : Nat) : (probeBits width).Pairwise ProbeOrder := by
  apply List.pairwise_map.mpr
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj before
  have left : (List.range width)[i] = i := by simp
  have right : (List.range width)[j] = j := by simp
  have included : i < width := by simpa using hi
  change ProbeOrder (bitProbe width (List.range width)[i]) (bitProbe width (List.range width)[j])
  rw [left,right]
  change middleValue (j : Int) (probeState width [i]) = false
  rw [probeState_read [(i : Int)] (probeBit_support included)]
  simp [show (j : Int) ≠ i by omega]

private theorem coreProbe_ordered {width : Nat} (probe : Nat → MiddleRankProbe width)
    (different : ∀ a b, a ∈ middleCoreColumns width → b ∈ middleCoreColumns width → a ≠ b →
      ProbeOrder (probe a) (probe b)) :
    ((middleCoreColumns width).map probe).Pairwise ProbeOrder := by
  apply List.pairwise_map.mpr
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj before
  apply different _ _ (List.getElem_mem _) (List.getElem_mem _)
  simp only [middleCoreColumns, List.getElem_range', Nat.mul_one]
  omega

private theorem probePairs_ordered (width : Nat) : (probePairs width).Pairwise ProbeOrder := by
  apply coreProbe_ordered
  intro i j supportI _ different
  change middleSecond (j : Int) (probeState width [(i : Int)-1,(i : Int)+1]) = false
  apply Bool.eq_false_iff.mpr
  intro alive
  have selected := (probeSecond_pair _ _ (by omega) (probePair_support supportI) (j : Int)).mp alive
  omega

private theorem probeEdges_ordered (width : Nat) (enough : 3 ≤ width) : (probeEdges width).Pairwise ProbeOrder := by
  apply List.pairwise_cons.mpr
  refine ⟨?_, by simp⟩
  intro item listed
  have equal := List.mem_singleton.mp listed
  subst item
  change middleSecond ((width : Int)-1) (probeState width [0,1]) = false
  apply Bool.eq_false_iff.mpr
  intro alive
  have chosen := (probeSecond_pair _ _ (by omega) (probeLeft_support enough) ((width : Int)-1)).mp alive
  omega

private theorem probeTriples_ordered (width : Nat) : (probeTriples width).Pairwise ProbeOrder := by
  apply coreProbe_ordered
  intro i j supportI _ different
  change middleThird (j : Int) (probeState width [(i : Int)-1,i,(i : Int)+1]) = false
  apply Bool.eq_false_iff.mpr
  intro alive
  have chosen := (probeThird_triple _ (probeTriple_support supportI) (j : Int)).mp alive
  omega

private theorem probes_ordered (width : Nat) (enough : 3 ≤ width) : (allProbes width).Pairwise ProbeOrder := by
  unfold allProbes
  have throughBits : ([constantProbe width] ++ probeBits width).Pairwise ProbeOrder := by
    refine List.pairwise_append.mpr ⟨by simp,probeBits_ordered width,?_⟩
    intro earlier hEarlier later hLater
    obtain rfl := List.mem_singleton.mp hEarlier
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hLater
    change middleValue (j : Int) (probeState width []) = false
    rw [probeState_read _ (by intro x absent; cases absent)]
    rfl
  have bitsSize (p : MiddleRankProbe width) (listed : p ∈ [constantProbe width] ++ probeBits width) :
      p.cells.length ≤ 1 ∧ CellsInWidth width p.cells := by
    rcases List.mem_append.mp listed with constant | bits
    · obtain rfl := List.mem_singleton.mp constant
      exact ⟨by simp [constantProbe], by intro x absent; cases absent⟩
    · obtain ⟨i,valid,rfl⟩ := List.mem_map.mp bits
      exact ⟨by simp [bitProbe], probeBit_support (List.mem_range.mp valid)⟩
  have throughPairs : (([constantProbe width] ++ probeBits width) ++ probePairs width).Pairwise ProbeOrder := by
    refine List.pairwise_append.mpr ⟨throughBits,probePairs_ordered width,?_⟩
    intro earlier included later pairs
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp pairs
    exact probeSecond_short _ (bitsSize earlier included).2 (bitsSize earlier included).1 i
  have throughEdges : (([constantProbe width] ++ probeBits width) ++ probePairs width ++ probeEdges width).Pairwise ProbeOrder := by
    refine List.pairwise_append.mpr ⟨throughPairs,probeEdges_ordered width enough,?_⟩
    intro earlier included later edge
    have edgeCases : later = leftProbe width ∨ later = rightProbe width := by simpa [probeEdges] using edge
    rcases List.mem_append.mp included with bits | pairs
    · rcases edgeCases with rfl | rfl
      · exact probeSecond_short _ (bitsSize earlier bits).2 (bitsSize earlier bits).1 0
      · exact probeSecond_short _ (bitsSize earlier bits).2 (bitsSize earlier bits).1 ((width : Int)-1)
    · obtain ⟨i,valid,rfl⟩ := List.mem_map.mp pairs
      have bound := middleCoreColumns_mem.mp valid
      rcases edgeCases with rfl | rfl
      · change middleSecond 0 (probeState width [(i : Int)-1,(i : Int)+1]) = false
        apply Bool.eq_false_iff.mpr
        intro alive
        have chosen := (probeSecond_pair _ _ (by omega) (probePair_support valid) _).mp alive
        omega
      · change middleSecond ((width : Int)-1) (probeState width [(i : Int)-1,(i : Int)+1]) = false
        apply Bool.eq_false_iff.mpr
        intro alive
        have chosen := (probeSecond_pair _ _ (by omega) (probePair_support valid) _).mp alive
        omega
  refine List.pairwise_append.mpr ⟨throughEdges,probeTriples_ordered width,?_⟩
  intro earlier included later triple
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp triple
  have support := everyProbe_supported enough earlier
    (show earlier ∈ allProbes width from List.mem_append_left _ included)
  have length : earlier.cells.length ≤ 2 := by
    rcases List.mem_append.mp included with beforeEdges | edge
    · rcases List.mem_append.mp beforeEdges with bits | pair
      · have limited := (bitsSize earlier bits).1
        omega
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp pair
        simp [pairProbe]
    · have edgeCases : earlier = leftProbe width ∨ earlier = rightProbe width := by simpa [probeEdges] using edge
      rcases edgeCases with rfl | rfl <;> simp [leftProbe, rightProbe]
  exact probeThird_short _ support length j

private def probePivot {width : Nat} (probe : MiddleRankProbe width) : PivotRow :=
  ⟨(probeTest probe).val,tabulate probe.observe,0⟩

private theorem probePivot_read {width : Nat} (sample feature : MiddleRankProbe width) :
    (probePivot feature).row.testBit (probePivot sample).pivot = feature.observe (probeTest sample) :=
  congrFun (tabulate_observation feature.observe) (probeTest sample)

private theorem probes_triangular {width : Nat} (probes : List (MiddleRankProbe width))
    (diagonal : ∀ p ∈ probes, p.observe (probeTest p) = true) (ordered : probes.Pairwise ProbeOrder) :
    triangular (2^width) (probes.map probePivot) = true := by
  induction probes with
  | nil => rfl
  | cons head rest ih =>
    have direction := List.pairwise_cons.mp ordered
    simp only [List.map_cons, triangular, Bool.and_eq_true_iff, decide_eq_true_eq]
    have fits : (probePivot head).pivot < 2^width := (probeTest head).isLt
    have bitSet : (probePivot head).row.testBit (probePivot head).pivot = true := by
      rw [probePivot_read, diagonal _ List.mem_cons_self]
    have noLater : (rest.map probePivot).all (fun q => !q.row.testBit (probePivot head).pivot) = true := by
      apply List.all_eq_true.mpr
      intro later included
      obtain ⟨source,within,rfl⟩ := List.mem_map.mp included
      rw [probePivot_read, direction.1 source within]
      rfl
    exact ⟨⟨⟨fits,bitSet⟩,noLater⟩,ih (fun p member => diagonal p (List.mem_cons_of_mem _ member)) direction.2⟩

/-- Width at least three gives exactly 3*width-1 GF(2) features for the complete
    one-step interface, including contexts with an initially live observed center. -/
theorem middleLinear_rank_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (width : Nat) (enough : 3 ≤ width) :
    (∃ features : List Nat, features.length = 3*width-1 ∧ MiddleLinearCover rule width features) ∧
    ∀ features : List Nat, MiddleLinearCover rule width features → 3*width-1 ≤ features.length := by
  refine ⟨⟨middleLinearFeatures width,middleLinearFeatures_size width enough,middleLinearFeatures_cover rule width⟩, ?_⟩
  intro features keeps
  let basis := (allProbes width).map probePivot
  have triangles : triangular (2^width) basis = true :=
    probes_triangular _ (probes_diagonal enough) (probes_ordered width enough)
  have size : basis.length = 3*width-1 := by
    rw [← middleLinearFeatures_size width enough]
    simp only [basis, List.length_map, middleLinearFeatures, ← probe_layout width]
  rw [← size]
  apply rank_le_linear_features (2^width) basis features triangles
  intro row listed
  obtain ⟨probe,valid,rfl⟩ := List.mem_map.mp listed
  have observe : probe.observe ∈ middleLinearObservations width := by
    rw [← probe_layout width]
    exact List.mem_map.mpr ⟨probe,valid,rfl⟩
  change rowSpan (2^width) features (rowObservation (2^width) (tabulate probe.observe))
  rw [tabulate_observation]
  exact middleLinearObservations_recover rule supported keeps _ observe

end CVLab
