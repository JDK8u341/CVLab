import CVLab.QuietBandCrop
import CVLab.PackedWindow

namespace CVLab

def quietTripleWord : List (QuietBandLabel 3) :=
  [5,7,5,7,2,5,5,7,5]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 48000 in
theorem quietTripleWord_packed :
    windowPackedRun (@quietBandEdge 3) (windowPoolFull 16) quietTripleWord = 0 := by
  decide +kernel

theorem quietTripleWord_rejected : ¬ QuietBandAccepts quietTripleWord := by
  rintro ⟨finish,reaches⟩
  have bitSet := (windowPackedRun_full (@quietBandEdge 3) quietTripleWord finish).mp reaches
  rw [quietTripleWord_packed] at bitSet
  simp at bitSet

private def quietTripleCompletion (dropped : Fin 3) : List (QuietBandLabel 3) :=
  match dropped.val with
  | 0 => [5,6,5,6,3,4,4,6,4]
  | 1 => [7,7,7,7,0,7,7,7,7]
  | _ => [1,7,1,7,6,5,1,7,5]

private def quietTripleParents (dropped : Fin 3) : List (QuietBandColumn 3) :=
  match dropped.val with
  | 0 => [0,11,13,2,9,15,4,3,15,8,0]
  | 1 => [0,10,15,0,10,15,5,0,15,5,0]
  | _ => [4,14,11,0,10,15,1,8,11,6,4]

private theorem quietTripleCompletion_length (dropped : Fin 3) :
    (quietTripleCompletion dropped).length = quietTripleWord.length :=
  (by decide +kernel : ∀ i : Fin 3, (quietTripleCompletion i).length = quietTripleWord.length) dropped

private theorem quietTripleCompletion_agrees (dropped : Fin 3) (j : Fin quietTripleWord.length) (i : Fin 3)
    (needed : i ≠ dropped) :
    ((quietTripleCompletion dropped)[j.val]'(by rw [quietTripleCompletion_length]; exact j.isLt)).val.testBit i.val =
      quietTripleWord[j.val].val.testBit i.val :=
  (by decide +kernel : ∀ (dropped : Fin 3) (j : Fin quietTripleWord.length) (i : Fin 3), i ≠ dropped →
    ((quietTripleCompletion dropped)[j.val]'(by rw [quietTripleCompletion_length]; exact j.isLt)).val.testBit i.val =
      quietTripleWord[j.val].val.testBit i.val) dropped j i needed

private theorem quietTripleCompletion_accepted (dropped : Fin 3) :
    QuietBandAccepts (quietTripleCompletion dropped) := by
  let col := finiteRowWord (quietTripleParents dropped) (-1) (0 : QuietBandColumn 3)
  have edges : ∀ (dropped : Fin 3) (j : Fin (quietTripleCompletion dropped).length),
      let col := finiteRowWord (quietTripleParents dropped) (-1) (0 : QuietBandColumn 3)
      quietBandEdge (col (0+(j.val : Int)-1)) (col (0+(j.val : Int)))
        (col (0+(j.val : Int)+1)) (quietTripleCompletion dropped)[j.val] = true := by
    decide +kernel
  obtain ⟨trail,finish,path⟩ := windowPath_of_columns quietBandEdge col 0 _ (edges dropped)
  exact ⟨finish,path.end_mem _ (windowPairs_complete _)⟩

/-- All proper subsets of the three specified output rows can be realized in
    the same four-parent geometry, while requiring all three makes it impossible. -/
theorem quietTripleWord_pairwise_insufficient (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    (∀ dropped : Fin 3, ∃ rows : QuietBandParents 3,
      (∀ i x, x < -1 ∨ (quietTripleWord.length : Int) < x → rows i x = false) ∧
      QuietBandParentsQuiet rows ∧
      ∀ (j : Fin quietTripleWord.length) (i : Fin 3), i ≠ dropped →
        step rule (quietBandConfig rows) (j.val,2*(i.val : Int)+1) = quietTripleWord[j.val].val.testBit i.val) ∧
    ¬ ∃ rows, QuietBandCrop rule quietTripleWord rows := by
  refine ⟨?_,fun full => quietTripleWord_rejected ((quietBandCrop_iff_window rule supported _).mp full)⟩
  intro dropped
  obtain ⟨rows,finite,realizes⟩ :=
    quietBandAccepts_realizes (quietTripleCompletion dropped) (quietTripleCompletion_accepted dropped)
  have crop := realizes rule supported
  refine ⟨rows,?_,crop.1,?_⟩
  · simpa only [quietTripleCompletion_length] using finite
  · intro j i needed
    let jj : Fin (quietTripleCompletion dropped).length := ⟨j.val,by rw [quietTripleCompletion_length]; exact j.isLt⟩
    exact (crop.2 jj i).trans (quietTripleCompletion_agrees dropped j i needed)

end CVLab
