import CVLab.AdjacentTriple
import CVLab.SparseWireObserver

namespace CVLab

open BoundaryMachine

private def rightWithErasedBit (key : Nat) : Fin 128 := ⟨key % 128, Nat.mod_lt _ (by decide)⟩

private def rightWithSetBit (key : Nat) : Fin 128 :=
  ⟨(rightWithErasedBit key).val ||| 16,
    Nat.or_lt_two_pow (n := 7) (rightWithErasedBit key).isLt (by decide)⟩

private def leftOfKey (key : Nat) : Fin 128 := ⟨(key / 128) % 128, Nat.mod_lt _ (by decide)⟩

/-- The view forgets one bit, so the geometric preimage is covered by just two full fibres. -/
def adjacentEraseRightFourFibre (key : Nat) : List AdjacentTileState :=
  adjacentFibre (leftOfKey key, rightWithErasedBit key) ++ adjacentFibre (leftOfKey key, rightWithSetBit key)

private theorem rightBitCases (right : Fin 128) :
    right.val = right.val &&& 111 ∨ right.val = (right.val &&& 111) ||| 16 := by
  exact (by decide +kernel : ∀ value : Fin 128,
    value.val = value.val &&& 111 ∨ value.val = (value.val &&& 111) ||| 16) right

private theorem rightMaskBound (right : Fin 128) : right.val &&& 111 < 128 := by
  rw [Nat.and_comm]
  exact Nat.and_lt_two_pow 111 (n := 7) right.isLt

theorem adjacentEraseRightFourFibre_covers (rule : Rule) (state : AdjacentTileState) :
    state ∈ adjacentEraseRightFourFibre (adjacentEraseRight 4 ((twoAdjacentTiles rule).emit state)) := by
  let snapshot := (twoAdjacentTiles rule).emit state
  let key := adjacentEraseRight 4 snapshot
  have keyValue : key = 128 * snapshot.1.val + (snapshot.2.val &&& 111) := rfl
  have maskBound := rightMaskBound snapshot.2
  have left : leftOfKey key = snapshot.1 := by
    apply Fin.ext
    change key / 128 % 128 = snapshot.1.val
    rw [keyValue]
    have fits := snapshot.1.isLt
    omega
  have rightValue : (rightWithErasedBit key).val = snapshot.2.val &&& 111 := by
    change key % 128 = _
    rw [keyValue]
    omega
  change state ∈ adjacentEraseRightFourFibre key
  rw [adjacentEraseRightFourFibre, left, List.mem_append]
  rcases rightBitCases snapshot.2 with low | high
  · left
    rw [show rightWithErasedBit key = snapshot.2 from Fin.ext (rightValue.trans low.symm)]
    exact adjacentFibre_covers rule state
  · right
    have value : (rightWithSetBit key).val = snapshot.2.val := by
      change (rightWithErasedBit key).val ||| 16 = _
      rw [rightValue]
      exact high.symm
    rw [show rightWithSetBit key = snapshot.2 from Fin.ext value]
    exact adjacentFibre_covers rule state

theorem adjacentFibre_size (snapshot : AdjacentTileSnapshot) : (adjacentFibre snapshot).length = 16 := by
  simp only [adjacentFibre, List.length_flatMap, List.length_map, List.length_finRange]
  decide +kernel

theorem adjacentEraseRightFourFibre_size (key : Nat) :
    (adjacentEraseRightFourFibre key).length = 32 := by
  simp only [adjacentEraseRightFourFibre, List.length_append, adjacentFibre_size]

/-- Use the geometric fibres and a checked reach index to reconstruct the initial candidate sets. -/
theorem adjacent_complete_of_indexed_check (rule : Rule)
    (table : Array (ReachCertificateRow AdjacentTileState (Fin 4))) (lookup : AdjacentTileState → Option Nat)
    (reachable : (twoAdjacentTiles rule).checkReachCertificate adjacentTileSeeds table lookup = true)
    (index : checkReachIndex table lookup = true)
    (alphabet : List AdjacentTileSnapshot)
    (alphabetCovers : ∀ state, ReachCertificateContains table lookup state = true → (twoAdjacentTiles rule).emit state ∈ alphabet)
    (catalogue : Array (SparseWindowNode (Option (List AdjacentTileState)) (Option (List AdjacentTileState))))
    (locate : SparseWindowNode (Option (List AdjacentTileState)) (Option (List AdjacentTileState)) → Option Nat)
    (order : AdjacentTileState → AdjacentTileState → Bool) (bound : Nat) (positive : 0 < bound)
    (roots : let machine := twoAdjacentTiles rule
      let hasStart := !(table.toList.map ReachCertificateRow.state).isEmpty
      checkSparseWindowRoots
        (machine.indexedWireObserver machine.emit order (reachIndexFibre table lookup machine.emit adjacentFibre) hasStart)
        (machine.indexedWireObserver (adjacentEraseRight 4 ∘ machine.emit) order
          (reachIndexFibre table lookup (adjacentEraseRight 4 ∘ machine.emit) adjacentEraseRightFourFibre) hasStart)
        (adjacentEraseRight 4) (machine.sparseIndexedWireLetters machine.emit alphabet)
        catalogue locate bound none none = true)
    (rows : let machine := twoAdjacentTiles rule
      let hasStart := !(table.toList.map ReachCertificateRow.state).isEmpty
      checkSparseWindowRows
        (machine.indexedWireObserver machine.emit order (reachIndexFibre table lookup machine.emit adjacentFibre) hasStart)
        (machine.indexedWireObserver (adjacentEraseRight 4 ∘ machine.emit) order
          (reachIndexFibre table lookup (adjacentEraseRight 4 ∘ machine.emit) adjacentEraseRightFourFibre) hasStart)
        (adjacentEraseRight 4) (machine.sparseIndexedWireLetters machine.emit alphabet)
        catalogue locate = true) :
    WindowComplete (twoTileHistory rule) [adjacentEraseRight 4] bound := by
  let machine := twoAdjacentTiles rule
  let states := table.toList.map ReachCertificateRow.state
  have exactState := machine.reachCertificate_exact adjacentTileSeeds table lookup reachable
  have closed (state : AdjacentTileState) (found : state ∈ states) (command : Fin 4) :
      machine.advance command state ∈ states :=
    (exactState _).mpr (reachFrom_next ((exactState state).mp found) command)
  have predicates : (· ∈ states) = machine.ReachFrom adjacentTileSeeds :=
    funext (fun state => propext (exactState state))
  unfold twoTileHistory
  rw [← predicates]
  have exactFull := reachIndexFibre_exact table lookup machine.emit adjacentFibre (adjacentFibre_covers rule) index
  have exactView := reachIndexFibre_exact table lookup (adjacentEraseRight 4 ∘ machine.emit)
    adjacentEraseRightFourFibre (adjacentEraseRightFourFibre_covers rule) index
  refine machine.complete_of_sparse_indexed_check machine.emit states order (adjacentEraseRight 4) closed _ _
    exactFull exactView alphabet ?_ catalogue locate bound positive roots rows
  intro symbol nonempty
  obtain ⟨state, present⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨member, reads⟩ := (exactFull symbol state).mp present
  rw [← reads]
  exact alphabetCovers state ((checkReachIndex_exact table lookup index state).mpr member)

end CVLab
