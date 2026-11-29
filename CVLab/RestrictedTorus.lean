import CVLab.FiniteBoard

namespace CVLab

/- The omitted coordinate is the GF(2) sum of the eight retained ones. -/
def encodeTorusFixed (state : BoardState) : Fin 256 :=
  ⟨state.val % 256, Nat.mod_lt _ (by decide)⟩

def decodeTorusFixed (retained : Fin 256) : BoardState :=
  let parity := ((List.range 8).filter retained.val.testBit).length % 2
  ⟨retained.val + 256 * parity, by
    have bound := retained.isLt
    omega⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem torus_fixed_readout (state : BoardState) (fixed : boardStep life true state = state) :
    decodeTorusFixed (encodeTorusFixed state) = state :=
  (by decide +kernel : ∀ state : BoardState, boardStep life true state = state →
    decodeTorusFixed (encodeTorusFixed state) = state) state fixed

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem torus_stabilizes_two (state : BoardState) :
    boardStep life true (boardStep life true (boardStep life true state)) =
      boardStep life true (boardStep life true state) :=
  (by decide +kernel : ∀ state : BoardState,
    boardStep life true (boardStep life true (boardStep life true state)) =
      boardStep life true (boardStep life true state)) state

theorem torus_two_step_lift (initial : BoardState) :
    let recurrent := boardStep life true (boardStep life true initial)
    decodeTorusFixed (encodeTorusFixed recurrent) = recurrent ∧
      encodeTorusFixed (boardStep life true recurrent) = encodeTorusFixed recurrent := by
  intro recurrent
  have fixed := torus_stabilizes_two initial
  exact ⟨torus_fixed_readout recurrent fixed, congrArg encodeTorusFixed fixed⟩

end CVLab
