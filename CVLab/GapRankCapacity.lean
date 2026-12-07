import CVLab.GapRankSelection
import CVLab.InteractionExamples

namespace CVLab

/-- Arbitrary total readouts require one code per legal word. The
sufficiency direction uses the verified rank decoder. -/
theorem gapRank_code_capacity (memory : GapMemory) (width classes : Nat) :
    (∃ (encode : Fin (gapCount memory width) → Fin classes) (read : Fin classes → List Bool),
      ∀ i, read (encode i) = decodeGapRank memory width i) ↔ gapCount memory width ≤ classes := by
  constructor
  · rintro ⟨encode,read,correct⟩
    let labels := (List.finRange (gapCount memory width)).map encode
    have distinct : labels.Nodup := by
      apply List.pairwise_map.mpr
      exact (finRange_distinct _).imp (fun different same => different
        (decodeGapRank_injective memory width _ _ ((correct _).symm.trans
          ((congrArg read same).trans (correct _)))))
    have fits := nodup_length_of_subset labels (List.finRange classes) distinct
      (fun label _ => mem_finRange label)
    simpa only [labels,List.length_map,List.length_finRange] using fits
  · intro room
    refine ⟨fun rank => rank.castLE room, fun label =>
      if inside : label.val < gapCount memory width then decodeGapRank memory width ⟨label.val,inside⟩
      else [], ?_⟩
    intro rank
    dsimp only
    have inside : (rank.castLE room).val < gapCount memory width := rank.isLt
    rw [dif_pos inside]
    exact congrArg (decodeGapRank memory width) (Fin.ext rfl)

end CVLab
