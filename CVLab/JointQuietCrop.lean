import CVLab.JointQuietRows

namespace CVLab

def JointQuietCrop (rule : Rule) (word : List JointQuietLabel) (rows : JointQuietParents) : Prop :=
  jointParentsQuiet rows ∧ ∀ j : Fin word.length,
    step rule (jointParentConfig rows) ((j.val : Int),1) = word[j.val].val.testBit 0 ∧
      step rule (jointParentConfig rows) ((j.val : Int),3) = word[j.val].val.testBit 1

def JointWindowAccepts (word : List JointQuietLabel) : Prop :=
  ∃ p, p ∈ windowRun jointQuietEdge (windowPairs 8) word

private theorem jointQuietColumns_decode (columns : Int → JointQuietColumn) (x : Int) :
    jointQuietColumns (fun i x => jointQuietInputBit (columns x) i.val) x = columns x := by
  apply Fin.ext
  exact (by decide : ∀ a : Fin 8,
      bit (jointQuietInputBit a 0) + 2*bit (jointQuietInputBit a 1) + 4*bit (jointQuietInputBit a 2) = a.val)
    (columns x)

theorem jointWindowAccepts_of_crop (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (word : List JointQuietLabel) (rows : JointQuietParents) (crop : JointQuietCrop rule word rows) :
    JointWindowAccepts word := by
  let column := jointQuietColumns rows
  have law (j : Fin word.length) : jointQuietEdge (column ((j.val : Int)-1)) (column (j.val : Int))
      (column ((j.val : Int)+1)) word[j.val] = true :=
    (jointParent_edge_iff rule supported rows _ _).mpr ⟨fun i => crop.1 i _,crop.2 j⟩
  obtain ⟨suffix,finish,path⟩ := windowPath_of_columns jointQuietEdge column 0 word
    (by simpa only [Int.zero_add] using law)
  exact ⟨finish,path.end_mem _ (windowPairs_complete _)⟩

/-- Acceptance of a crop gives finite input rows. The output is specified inside the crop,
    and the even rows are still dead everywhere. -/
theorem jointWindowAccepts_realizes (word : List JointQuietLabel) (accepted : JointWindowAccepts word) :
    ∃ rows : JointQuietParents,
      (∀ i x, x < -1 ∨ (word.length : Int) < x → rows i x = false) ∧
      ∀ rule : Rule, (rule = life ∨ rule = highLife) → JointQuietCrop rule word rows := by
  obtain ⟨finish,present⟩ := accepted
  obtain ⟨column,far,edge⟩ := windowRun_finite_columns jointQuietEdge 0 0 word finish present
  let rows : JointQuietParents := fun i x => jointQuietInputBit (column x) i.val
  have decoded (x) : jointQuietColumns rows x = column x := jointQuietColumns_decode column x
  refine ⟨rows, ?_, ?_⟩
  · intro i x outside
    change jointQuietInputBit (column x) i.val = false
    rw [far x outside]
    simp [jointQuietInputBit]
  · intro rule supported
    constructor
    · intro i x
      apply (jointTripleQuiet_iff (column (x-1)) (column x) (column (x+1))).mp ?_ i
      by_cases inside : 0 ≤ x ∧ x < (word.length : Int)
      · let j : Fin word.length := ⟨x.toNat, by omega⟩
        have exactColumn : (j.val : Int) = x := Int.toNat_of_nonneg inside.1
        have here := edge j
        rw [exactColumn] at here
        exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp here).1).1
      · by_cases before : x < 0
        · simp [jointTripleQuiet, far (x-1) (by omega)]
        · simp [jointTripleQuiet, far (x+1) (by omega)]
    · intro j
      apply ((jointParent_edge_iff rule supported rows (j.val : Int) word[j.val]).mp ?_).2
      simpa only [decoded] using edge j

theorem jointQuietCrop_iff_window (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (word : List JointQuietLabel) :
    (∃ rows, JointQuietCrop rule word rows) ↔ JointWindowAccepts word := by
  constructor
  · rintro ⟨rows,crop⟩
    exact jointWindowAccepts_of_crop rule supported word rows crop
  · intro accepted
    obtain ⟨rows,_,holds⟩ := jointWindowAccepts_realizes word accepted
    exact ⟨rows,holds rule supported⟩

end CVLab
