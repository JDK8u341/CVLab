import CVLab.PeriodicPackedSixth

namespace CVLab.PeriodicColumns

set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

private theorem lifeLeft : eighthEdgeBlock false false := by decide +kernel
private theorem lifeRight : eighthEdgeBlock false true := by decide +kernel
private theorem highLeft : eighthEdgeBlock true false := by decide +kernel
private theorem highRight : eighthEdgeBlock true true := by decide +kernel

private theorem checked (high right : Bool) : eighthEdgeBlock high right := by
  cases high <;> cases right
  · exact lifeLeft
  · exact lifeRight
  · exact highLeft
  · exact highRight

theorem eighthEdgeAfterFifteen_exact (high right : Bool) (word : BitVec 14) :
    runColumnWindow (EighthColumn.next (planarRule high)) 15 15
      (Vector.ofFn fun i => ⟨⟨⟨FifthColumn.seed (runEdgeSeed 15 right word i),false⟩,false⟩,false⟩) =
    runColumnWindow (EighthColumn.next (planarRule high)) 15 15
      (Vector.ofFn fun i => ⟨⟨⟨FifthColumn.seed (runEdgeSeed 15 right 0 i),false⟩,false⟩,false⟩) :=
  eighthEdgeAfterFifteen_of_block high right (checked high right) word

end CVLab.PeriodicColumns
