import CVLab.SpatialEndpointRecognizer

namespace CVLab

open BoundaryMachine
set_option maxRecDepth 18000
set_option maxHeartbeats 90000000

def lifeSpatialCompression : SpatialCompression 23 where
  masks := [1, 31, 0, 62, 14, 20, 4, 12, 63, 7, 6, 10, 8, 15, 16, 3, 30, 2, 59, 56, 57, 38, 24, 35, 39]
  letters := [0, 4, 6, 13, 16, 20, 22, 29, 32, 36, 45, 48, 52, 61, 64, 68, 70, 77, 80, 84, 86, 93, 96, 100, 109, 112, 116, 125]
  representatives := #[1, 31, 0, 62, 14, 20, 4, 12, 7, 6, 10, 8, 15, 16, 3, 2, 59, 56, 57, 38, 24, 35, 39]
  lookup := #[2, 0, 15, 14, 6, 0, 9, 8, 11, 0, 10, 0, 7, 0, 4, 12, 13, 0, 0, 0, 5, 0, 0, 0,
    20, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 21, 0, 0, 19, 22, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 16, 0, 0, 3, 3]

private def lifeSpatialPrefixes : Array (List (Fin 128)) :=
  #[[], [0], [1], [4], [6], [13], [32], [36],
    [0, 20], [0, 22], [0, 84], [0, 86], [4, 20], [6, 13], [6, 20], [6, 84],
    [13, 4], [32, 4], [0, 22, 4], [0, 86, 4], [0, 86, 68], [6, 13, 4], [0, 86, 68, 4]]

private def lifeSpatialProbes : List (List (Fin 128)) :=
  [[], [6], [13], [16], [77], [80], [13, 6], [77, 6],
    [48], [86], [32], [6, 13], [84, 13]]

private theorem lifeSpatialVerified : lifeSpatialCompression.verify lifeSpatialTable = true := by
  decide +kernel

theorem life_spatial_recognizer_exact (word : List (Fin 128)) :
    let model := lifeSpatialCompression.automaton lifeSpatialTable
    model.emit (model.run (lifeSpatialCompression.classify 1) word) = true ↔ SpatialRightReading life word :=
  lifeSpatialCompression.correct life (Or.inl rfl) lifeSpatialVerified word

private theorem lifeSpatialProfilesDistinct :
    ((List.finRange 23).map (fun i => recognitionProfiles (lifeSpatialCompression.automaton lifeSpatialTable)
      (lifeSpatialCompression.classify 1) lifeSpatialProbes lifeSpatialPrefixes[i.val]!)).Nodup := by
  decide +kernel

theorem life_spatial_minimum (model : BoundaryMachine (Fin states) (Fin 128) Bool) (start : Fin states)
    (exactLanguage : ∀ word, model.emit (model.run start word) = true ↔ SpatialRightReading life word) :
    23 ≤ states := by
  refine recognition_lower_bound_of_profiles (lifeSpatialCompression.automaton lifeSpatialTable)
    (lifeSpatialCompression.classify 1) (fun i => lifeSpatialPrefixes[i.val]!) lifeSpatialProbes
    lifeSpatialProfilesDistinct model start ?_
  intro word; exact Bool.eq_iff_iff.mpr ((exactLanguage word).trans (life_spatial_recognizer_exact word).symm)

def highLifeSpatialCompression : SpatialCompression 23 where
  masks := [1, 31, 0, 62, 14, 20, 4, 12, 63, 7, 6, 10, 8, 15, 16, 3, 30, 2, 59, 56, 57, 38, 24, 35, 39]
  letters := [0, 4, 6, 13, 16, 20, 22, 29, 32, 36, 45, 48, 52, 61, 64, 68, 70, 77, 80, 84, 86, 93, 96, 100, 109, 112, 116, 125]
  representatives := #[1, 31, 0, 62, 14, 20, 4, 12, 7, 6, 10, 8, 15, 16, 3, 2, 59, 56, 57, 38, 24, 35, 39]
  lookup := #[2, 0, 15, 14, 6, 0, 9, 8, 11, 0, 10, 0, 7, 0, 4, 12, 13, 0, 0, 0, 5, 0, 0, 0,
    20, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 21, 0, 0, 19, 22, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 16, 0, 0, 3, 3]

private def highLifeSpatialPrefixes : Array (List (Fin 128)) :=
  #[[], [0], [1], [4], [6], [13], [32], [36],
    [0, 20], [0, 22], [0, 84], [0, 86], [4, 20], [6, 13], [6, 20], [6, 84],
    [13, 4], [32, 4], [0, 22, 4], [0, 86, 4], [0, 86, 68], [6, 13, 4], [0, 86, 4, 68]]

private def highLifeSpatialProbes : List (List (Fin 128)) :=
  [[], [6], [13], [16], [77], [80], [13, 6], [77, 6],
    [48], [86], [32], [6, 13], [84, 13]]

private theorem highLifeSpatialVerified : highLifeSpatialCompression.verify highLifeSpatialTable = true := by
  decide +kernel

theorem highLife_spatial_recognizer_exact (word : List (Fin 128)) :
    let model := highLifeSpatialCompression.automaton highLifeSpatialTable
    model.emit (model.run (highLifeSpatialCompression.classify 1) word) = true ↔ SpatialRightReading highLife word :=
  highLifeSpatialCompression.correct highLife (Or.inr rfl) highLifeSpatialVerified word

private theorem highLifeSpatialProfilesDistinct :
    ((List.finRange 23).map (fun i => recognitionProfiles (highLifeSpatialCompression.automaton highLifeSpatialTable)
      (highLifeSpatialCompression.classify 1) highLifeSpatialProbes highLifeSpatialPrefixes[i.val]!)).Nodup := by
  decide +kernel

theorem highLife_spatial_minimum (model : BoundaryMachine (Fin states) (Fin 128) Bool) (start : Fin states)
    (exactLanguage : ∀ word, model.emit (model.run start word) = true ↔ SpatialRightReading highLife word) :
    23 ≤ states := by
  refine recognition_lower_bound_of_profiles (highLifeSpatialCompression.automaton highLifeSpatialTable)
    (highLifeSpatialCompression.classify 1) (fun i => highLifeSpatialPrefixes[i.val]!) highLifeSpatialProbes
    highLifeSpatialProfilesDistinct model start ?_
  intro word; exact Bool.eq_iff_iff.mpr ((exactLanguage word).trans (highLife_spatial_recognizer_exact word).symm)

end CVLab
