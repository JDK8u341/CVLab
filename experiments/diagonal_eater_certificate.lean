import CVLab.DiagonalEaterGrid

open CVLab

private def alignment (lane : Int) : Int := lane*lane-2*lane
private def armed (lane : Int) : Bool := decide (lane = -2)
private def target : Int × Int := (-2,-1000000000000)
private def emitted : Nat × Point := (16000000000001,(-3,11))
private def altered : Nat × Point := (16000000000002,(-3,12))
private def restored : Nat × Point := (16000000000004,(-3,12))

example : DiagonalEaterGrid.observationInterface alignment armed emitted = .lit target false := by decide +kernel
example : DiagonalEaterGrid.observationInterface alignment armed altered = .lit target true := by decide +kernel
example : DiagonalEaterGrid.observationInterface alignment armed restored = .const true := by decide +kernel
example : DiagonalEaterGrid.observationInterface alignment (fun _ => false) emitted = .const false := by decide +kernel

example (rule : Rule) (supported : rule = life ∨ rule = highLife) (bits : Int → Int → Bool) :
    let grid : DiagonalEaterGrid := ⟨alignment,bits,armed⟩
    evolve rule restored.1 (grid.decode 0 0) restored.2 = true := by
  let grid : DiagonalEaterGrid := ⟨alignment,bits,armed⟩
  change evolve rule restored.1 (grid.decode 0 0) restored.2 = true
  rw [← grid.observationInterface_exact rule supported restored]
  rfl
