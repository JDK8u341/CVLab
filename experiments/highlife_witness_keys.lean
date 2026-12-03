import CVLab.HighLifeWitnessKeys

open CVLab CVLab.HighLifeRowBlocks CVLab.HighLifeRowBlocks.Clause

private def portBits (mask : Nat) (i : Fin 3) : Bool := mask.testBit i.val

private def row (mask : Nat) (forced : Bool := false) : WitnessTransfer 3 1 :=
  ⟨Vector.ofFn (fun _ => forced), Vector.ofFn (fun _ => Vector.ofFn (portBits mask))⟩

private def edgeSummary : Summary 3 := summarize ([.arrow 0 1] : List (Clause (Fin 3))) id

private theorem chooseOne : (row 3).checkKey 0 edgeSummary [1] = true ∧ (row 3).checkKey 0 edgeSummary [0] = false := by decide

private def graph (mask : Nat) : List (Clause (Fin 3)) :=
  (([.arrow 0 1,.arrow 0 2,.arrow 1 0,.arrow 1 2,.arrow 2 0,.arrow 2 1] : List (Clause (Fin 3))).zipIdx).filterMap
    (fun (edge,i) => if mask.testBit i then some edge else none)

private def pinned : List (List (Clause (Fin 3))) :=
  [[],[.pin 0 true],[.pin 2 false],[.pin 0 true,.pin 2 false],[.reject]]

private def agrees (key : List (Fin 3)) (a b : Fin 3 → Bool) : Bool := key.all (fun i => a i == b i)

private def verify (table : WitnessTransfer 3 1) (models : List (Fin 3 → Bool)) (key : List (Fin 3)) : Bool :=
  models.all fun a => models.all fun b => !agrees key a b || table.run a 0 == table.run b 0

/-- Exhaustive finite comparison with pairwise checking over admitted assignments. -/
def main : IO Unit := do
  let masks := List.range 8
  let assignments := masks.map portBits
  let mut checked := 0
  for edges in List.range 64 do
    for pins in pinned do
      let s := summarize (graph edges ++ pins) id
      let models := assignments.filter s.check
      for rowMask in masks do
        for forced in [false,true] do
          let table := row rowMask forced
          for keyMask in masks do
            let key := (List.finRange 3).filter (portBits keyMask)
            unless table.checkKey 0 s key == verify table models key do
              throw (IO.userError s!"wrong key decision for graph {edges}, row {rowMask}, key {keyMask}, forced {forced}")
            checked := checked+1
  IO.println s!"Compared {checked} conditional key decisions with valuation-pair enumeration on three ports."
