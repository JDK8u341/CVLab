import CVLab.OneColumnRunCompiler

open CVLab
open CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns

private def tapes : List Bool := [false,true,true,false,true,false,true,true]

#guard ((compile (-2) tapes).pieces.map fun piece => (piece.lo,piece.hi)) == [(-1,0),(2,2),(4,5)]

private def lower := Frame.terminal (⟨-4,-2,by decide⟩ : Piece)
private def middle := Frame.terminal (⟨0,6,by decide⟩ : Piece)
private def upper := Frame.terminal (⟨8,11,by decide⟩ : Piece)

example :
    (lower.join middle (by decide)).join upper (by decide) =
      lower.join (middle.join upper (by decide)) (by decide) :=
  lower.join_assoc middle upper (by decide) (by decide)

#guard listOutput ((lower.join middle (by decide)).join upper (by decide)).pieces 5 3 0
#guard !(listOutput ((lower.join middle (by decide)).join upper (by decide)).pieces 5 7 0)

private def westWithPulse : Line := fun y => decide (y = -1 ∨ y = 1)
private def upperPulse : Line := pulse (-1)

#guard !(westWithPulse 0) && !(upperPulse 0)
#guard sideNeighbors westWithPulse upperPulse 0 == 3
#guard (run 1 westWithPulse upperPulse).1 0

#guard (predict 4000005 0 8000006).1 4000003
#guard !(predictHalfLine 4000005 0).1 4000003

example (blocks : Nat) :
    (run (4*blocks+5) empty (interval 0 (0+8*(blocks : Int)+6))).1 (0+4*(blocks : Int)+3) = true :=
  (contact_after_blocks blocks 0).1

example : (run 5 empty (interval (-2) 3)) = (empty,empty) :=
  short_seed_dead_at_five (-2) 3 (by decide)

#print axioms physical_permanent_row_iff
#print axioms physical_compile
#print axioms predict_exact
#print axioms contact_after_blocks
