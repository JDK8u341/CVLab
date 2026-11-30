import CVLab.SparseWireObserver

namespace CVLab

open BoundaryMachine

private def binaryStep : BoundaryMachine (Fin 2) (Fin 2) Bool where
  advance u state := if state = 1 then 0 else u
  emit state := decide (state = 1)

private def binaryRows : Array (ReachCertificateRow (Fin 2) (Fin 2)) :=
  #[⟨0, none⟩, ⟨1, some (0,1)⟩]

private def binaryStates : List (Fin 2) := binaryRows.toList.map ReachCertificateRow.state
private def ascending (a b : Fin 2) : Bool := decide (a.val ≤ b.val)

private abbrev BinaryNode := SparseWindowNode (Option (List (Fin 2))) (Option (List (Fin 2)))

private def binaryCatalogue : Array BinaryNode := #[⟨some [0], none, some [0]⟩, ⟨some [1], none, some [1]⟩]

private def binaryIndex (node : BinaryNode) : Option Nat := node.joint.bind fun states => states.head?.map Fin.val

private theorem binary_table : binaryStep.checkReachCertificate [0] binaryRows (fun i => some i.val) = true := by
  decide +kernel

/-- The first-step catalogue contains two rows and is checked against the nontrivial reachability table. -/
theorem binary_sparse_catalogue_example :
    WindowComplete (binaryStep.TraceAllowed binaryStep.emit (binaryStep.ReachFrom [0])) [id] 1 := by
  refine binaryStep.complete_of_sparse_reach_check binaryStep.emit ascending id [0] binaryRows
    (fun i => some i.val) binary_table binaryCatalogue binaryIndex 1 (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel

/-- With the coarser view, a two-letter horizon allows all retained rows to synchronize. -/
theorem binary_sparse_synchronization_example :
    WindowComplete (binaryStep.TraceAllowed binaryStep.emit (binaryStep.ReachFrom [0]))
      [fun _ => true] 2 := by
  refine binaryStep.complete_of_sparse_reach_check binaryStep.emit ascending (fun _ => true) [0] binaryRows
    (fun i => some i.val) binary_table #[] (fun _ => none) 2 (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel

end CVLab
