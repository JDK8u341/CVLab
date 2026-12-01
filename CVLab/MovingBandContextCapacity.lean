import CVLab.MovingBandContextAutomaton
import CVLab.MovingBandSpacedCapacity
import CVLab.LocalDfaCountCache

namespace CVLab.CausalColumnSeam.ExteriorCut.MovingBand.OneStepSeam

open CVLab.ContiguousSeam.CountTransfer.ContextGraph (generatedMachine)

abbrev LegalRow (width : Nat) := {row : Nat → Bool // Admissible width row}

def classCount (width : Nat) : Nat := generatedMachine.count (width+1) 0

private theorem codeWord_length (width : Nat) (row : Nat → Bool) :
    (readWord (contextCode width row)).length = width+1 := by
  simp only [readWord,List.length_map,contextCode_length]

private def wordOf (width : Nat) (row : LegalRow width) : LocalDfaCode.Word 4 (width+1) :=
  let symbols := (readWord (contextCode width row.val)).toArray
  fun i => symbols[i.val]'(by simpa only [symbols,List.size_toArray,codeWord_length] using i.isLt)

private theorem wordOf_list (width : Nat) (row : LegalRow width) :
    List.ofFn (wordOf width row) = readWord (contextCode width row.val) := by
  apply List.ext_getElem
  · rw [List.length_ofFn,codeWord_length]
  · intro i left right
    simp only [List.getElem_ofFn,wordOf,Fin.val_mk,List.getElem_toArray]

private def acceptedWord (width : Nat) (row : LegalRow width) :
    LocalDfaCode.Accepted generatedMachine (width+1) 0 := by
  refine ⟨wordOf width row,?_⟩
  change generatedMachine.accepts (width+1) 0 (wordOf width row) = true
  rw [LocalDfaCode.Machine.accepts_ofFn,wordOf_list]
  exact (contextCode_word width row.val row.property).1

/-- Rank the canonical compatibility behavior, with no search over donors. -/
def rank (width : Nat) (row : LegalRow width) : Fin (classCount width) :=
  (generatedMachine.prepareCounts (width+1)).encode (width+1) (Nat.le_refl _) 0 (acceptedWord width row)

/-- A rank is a well-formed mask word. Reading it does not reconstruct a donor. -/
def unrankMasks (width : Nat) (i : Fin (classCount width)) :=
  realizeWord ((generatedMachine.prepareCounts (width+1)).decodeList (width+1) (Nat.le_refl _) 0 i)

def rankRead (width : Nat) (i : Fin (classCount width)) (context : Nat → Bool) : Bool :=
  contextAccept (unrankMasks width i) context

theorem rank_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (width : Nat) (positive : 0 < width) (row : LegalRow width) (upper : Nat → Bool) :
    rankRead width (rank width row) upper = true ↔ Admissible width upper ∧
      checkPair rule 0 (windowDonor width row.val) (windowContext width upper) = true := by
  unfold rankRead unrankMasks rank
  rw [LocalDfaCode.Machine.CountCache.decodeList_exact,LocalDfaCode.Machine.CountCache.encode_exact,
    LocalDfaCode.Machine.decode_encode]
  change contextAccept (realizeWord (List.ofFn (wordOf width row))) upper = true ↔ _
  rw [wordOf_list,(contextCode_word width row.val row.property).2]
  exact contextAccept_exact rule supported width positive row.val upper row.property

theorem rankRead_legal (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (width : Nat) (positive : 0 < width) (row upper : LegalRow width) :
    rankRead width (rank width row) upper.val =
      checkPair rule 0 (windowDonor width row.val) (windowContext width upper.val) := by
  apply Bool.eq_iff_iff.mpr
  exact (rank_exact rule supported width positive row upper.val).trans
    ⟨And.right,fun accepted => ⟨upper.property,accepted⟩⟩

theorem rank_realized (width : Nat) (i : Fin (classCount width)) :
    ∃ row : LegalRow width, rank width row = i := by
  let decoded := generatedMachine.decode (width+1) 0 i
  let word := List.ofFn decoded.val
  have accepts : generatedMachine.final (generatedMachine.scan 0 word) = true := by
    rw [← LocalDfaCode.Machine.accepts_ofFn]
    exact decoded.property
  obtain ⟨row,legal,found⟩ := (accept_contextWord width word (List.length_ofFn ..)).mp accepts
  let donor : LegalRow width := ⟨row,legal⟩
  have same : List.ofFn (wordOf width donor) = word := by
    rw [wordOf_list,← found,read_realizeWord]
  have recovered : acceptedWord width donor = decoded := by
    apply Subtype.ext
    funext j
    have joined : (List.ofFn (wordOf width donor))[j.val]? = (List.ofFn decoded.val)[j.val]? :=
      congrArg (fun word : List (Fin 4) => word[j.val]?) same
    simp only [List.getElem?_ofFn,dif_pos j.isLt] at joined
    exact Option.some.inj joined
  refine ⟨donor,?_⟩
  rw [rank,LocalDfaCode.Machine.CountCache.encode_exact,recovered]
  exact generatedMachine.encode_decode (width+1) 0 i

theorem rank_equiv (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (width : Nat) (positive : 0 < width) (a b : LegalRow width) :
    rank width a = rank width b ↔
      ∀ upper : LegalRow width, checkPair rule 0 (windowDonor width a.val) (windowContext width upper.val) =
        checkPair rule 0 (windowDonor width b.val) (windowContext width upper.val) := by
  constructor
  · intro same upper
    apply Bool.eq_iff_iff.mpr
    have aa := rank_exact rule supported width positive a upper.val
    have bb := rank_exact rule supported width positive b upper.val
    rw [same] at aa
    simpa only [upper.property,true_and] using aa.symm.trans bb
  · intro same
    have equal := (contextCode_exact rule supported width positive a.val b.val a.property b.property).mpr
      (fun upper legal => same ⟨upper,legal⟩)
    have words : acceptedWord width a = acceptedWord width b := by
      apply Subtype.ext
      funext j
      change wordOf width a j = wordOf width b j
      simp only [wordOf,List.getElem_toArray]
      exact List.getElem_of_eq (congrArg readWord equal) _
    unfold rank
    rw [words]

private theorem read_cast {count classes : Nat} (enough : count ≤ classes) (i : Fin count)
    (read : Fin count → Bool) :
    (if fits : (i.castLE enough).val < count then read ⟨(i.castLE enough).val,fits⟩ else false) = read i := by
  simp only [Fin.coe_castLE,dif_pos i.isLt,Fin.eta]

/-- Exact one-sided information capacity for the family of legal single rows.
    The decoder receives the actual opposing row and can use any algorithm. -/
theorem singleRow_capacity (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (width : Nat) (positive : 0 < width) (classes : Nat) :
    (∃ (encode : LegalRow width → Fin classes) (decode : Fin classes → LegalRow width → Bool),
      ∀ a b, decode (encode a) b = checkPair rule 0 (windowDonor width a.val) (windowContext width b.val)) ↔
      classCount width ≤ classes := by
  constructor
  · rintro ⟨encode,decode,exactness⟩
    classical
    let representative (i : Fin (classCount width)) := Classical.choose (rank_realized width i)
    have finds (i : Fin (classCount width)) : rank width (representative i) = i :=
      Classical.choose_spec (rank_realized width i)
    let labels := (List.finRange (classCount width)).map (encode ∘ representative)
    have distinct : labels.Nodup := by
      apply List.pairwise_map.mpr
      refine (finRange_distinct _).imp (fun {i j} different same => different ?_)
      have sameBehavior := (rank_equiv rule supported width positive (representative i) (representative j)).mpr
        (fun upper => by
          rw [← exactness,← exactness]
          exact congrArg (fun key => decode key upper) same)
      exact (finds i).symm.trans (sameBehavior.trans (finds j))
    have enough := nodup_length_of_subset labels (List.finRange classes) distinct (fun label _ => mem_finRange label)
    simpa only [labels,List.length_map,List.length_finRange] using enough
  · intro enough
    let encode (row : LegalRow width) : Fin classes := (rank width row).castLE enough
    let decode (key : Fin classes) (context : LegalRow width) :=
      if fits : key.val < classCount width then rankRead width ⟨key.val,fits⟩ context.val else false
    refine ⟨encode,decode,fun a b => ?_⟩
    exact (read_cast enough (rank width a) (fun key => rankRead width key b.val)).trans
      (rankRead_legal rule supported width positive a b)

end CVLab.CausalColumnSeam.ExteriorCut.MovingBand.OneStepSeam
