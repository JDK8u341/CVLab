import CVLab.ChainPadding
import CVLab.AdjacentHighLifeForbidden

namespace CVLab

open BoundaryMachine

private def tripleValues {α : Type} (a b c : α) (i : Fin 3) : α :=
  if i.val = 0 then a else if i.val = 1 then b else c

private def highTripleSeed : Fin 3 → Fin 512 := tripleValues 50 38 38
private def highTripleStart : Fin 3 → Fin 512 := tripleValues 399 326 0
private def highTriplePivot : Fin 3 → Fin 512 := tripleValues 399 6 0

private def highTripleStartup : List (Fin 8) := [0,5,4,0,3,1,0,1,1]

private abbrev highTriple := packedFourSlotChain highLife 3

set_option maxRecDepth 10000 in
set_option maxHeartbeats 18000000 in
theorem highLifeThirdTileReaches :
    chainFromSparseSeeds highLife 3 (tripleValues 399 326 0) := by
  refine ⟨highTripleSeed, by decide +kernel, highTripleStartup, ?_⟩
  funext tile
  exact (by decide +kernel : ∀ i : Fin 3, highTriple.run highTripleSeed highTripleStartup i = highTripleStart i) tile

private theorem highTriple_enter : highTriple.run highTripleStart [1] = highTriplePivot := by
  funext tile
  exact (by decide +kernel : ∀ i : Fin 3, highTriple.run highTripleStart [1] i = highTriplePivot i) tile

private theorem highTriple_loop : highTriple.advance 3 highTriplePivot = highTriplePivot := by
  funext tile
  exact (by decide +kernel : ∀ i : Fin 3, highTriple.advance 3 highTriplePivot i = highTriplePivot i) tile

def highLifeThreeSnapshot (snapshot : AdjacentTileSnapshot) : Fin 3 → Fin 128 :=
  tripleValues snapshot.1 snapshot.2 0

private theorem highTriple_start_report :
    highTriple.emit highTripleStart = highLifeThreeSnapshot highLifeAdjacentObstruction.first := by
  funext tile
  exact (by decide +kernel : ∀ i : Fin 3,
    highTriple.emit highTripleStart i = highLifeThreeSnapshot highLifeAdjacentObstruction.first i) tile

private theorem highTriple_pivot_report :
    highTriple.emit highTriplePivot = highLifeThreeSnapshot highLifeAdjacentObstruction.pulse := by
  funext tile
  exact (by decide +kernel : ∀ i : Fin 3,
    highTriple.emit highTriplePivot i = highLifeThreeSnapshot highLifeAdjacentObstruction.pulse i) tile

private theorem chainWords_equal (left right : List (Fin 3 → Fin 128))
    (same : ∀ i : Fin 3, left.map (fun s => s i) = right.map (fun s => s i)) : left = right := by
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => rfl
    | cons head tail => have falsehood := same 0; contradiction
  | cons head tail ih =>
    cases right with
    | nil => have falsehood := same 0; contradiction
    | cons first rest =>
      have agree (tile : Fin 3) : head tile = first tile ∧ tail.map (fun s => s tile) = rest.map (fun s => s tile) :=
        List.cons.inj (same tile)
      rw [show head = first from funext (fun i => (agree i).1), ih rest (fun i => (agree i).2)]

set_option maxRecDepth 10000 in
private theorem highTriple_exit :
    (highTriple.wireTrace highTriple.emit highTriplePivot [2,3,3]).tail =
      (highLifeAdjacentObstruction.approach ++ [highLifeAdjacentObstruction.last]).map highLifeThreeSnapshot := by
  apply chainWords_equal
  decide +kernel

theorem highLifeThreeHistory_accepts (repetitions : Nat) :
    sparseChainHistory highLife 3 ((highLifeAdjacentObstruction.word repetitions).map highLifeThreeSnapshot) := by
  have witness := highTriple.traceAllowed_pump highTriple.emit (chainFromSparseSeeds highLife 3)
    highTripleStart highLifeThirdTileReaches [1] [2,3,3] 3
    [highLifeThreeSnapshot highLifeAdjacentObstruction.first]
    (highLifeThreeSnapshot highLifeAdjacentObstruction.pulse)
    ((highLifeAdjacentObstruction.approach ++ [highLifeAdjacentObstruction.last]).map highLifeThreeSnapshot)
    (by simp only [wireTrace, ← show highTriple.run highTripleStart [1] = highTriple.advance 1 highTripleStart from rfl,
      highTriple_enter, highTriple_start_report, highTriple_pivot_report, List.singleton_append])
    (by rw [highTriple_enter]; exact highTriple_loop)
    (by rw [highTriple_enter]; exact highTriple_pivot_report)
    (by rw [highTriple_enter]; exact highTriple_exit) repetitions
  simpa only [sparseChainHistory, AdjacentObstruction.word, AdjacentObstruction.middle, List.map_append,
    List.map_cons, List.map_nil, List.map_replicate, List.cons_append, List.nil_append, List.append_assoc] using witness

/-- The two-tile HighLife obstruction becomes legal in every longer chain with dark visible padding. -/
theorem highLifeLongChain_accepts_previous_obstruction (extra repetitions : Nat) :
    sparseChainHistory highLife (3 + extra)
      ((highLifeAdjacentObstruction.word repetitions).map (padChainRight extra 0 ∘ highLifeThreeSnapshot)) := by
  have dark : ∀ west : Fin 4, chainRawAdvance highLife 0 west 0 0 = 0 := by decide +kernel
  simpa only [List.map_map] using
    sparseChainHistory_pad_right highLife dark extra _ (highLifeThreeHistory_accepts repetitions)

def highLifeChainFirstPair (extra : Nat) (word : Fin (3 + extra) → Fin 128) : AdjacentTileSnapshot :=
  (word ⟨0, by omega⟩, word ⟨1, by omega⟩)

/-- Projection from any longer HighLife chain contains histories forbidden in an isolated pair. -/
theorem highLife_isolated_history_strict (extra repetitions : Nat) :
    let word := highLifeAdjacentObstruction.word repetitions
    ¬ twoTileHistory highLife word ∧
      ProjectsTo (sparseChainHistory highLife (3 + extra)) (highLifeChainFirstPair extra) word := by
  refine ⟨(adjacentHighLife_forbidden_family repetitions).1.1,
    ⟨(highLifeAdjacentObstruction.word repetitions).map (padChainRight extra 0 ∘ highLifeThreeSnapshot),
      highLifeLongChain_accepts_previous_obstruction extra repetitions, ?_⟩⟩
  rw [List.map_map]
  exact List.map_id _

end CVLab
