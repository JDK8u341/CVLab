import CVLab.PeriodicNinthPiece

open CVLab CVLab.PeriodicColumns

private def checkPiece (width mask : Nat) : Bool :=
  let a : Int := -6
  let seed (x : Int) :=
    (x != a-1 && x != a+width) &&
      (x < a || a+width ≤ x || mask.testBit (x-a).toNat)
  let localSeed (x : Int) := (a-14 ≤ x && x < a+width+14) && seed x
  (compileNinthLifePiece (fun _ => true) a width).isNone &&
    match compileNinthLifePiece localSeed a width with
    | none => false
    | some cut =>
      (List.range 8).all fun elapsed =>
        let t := 13+elapsed
        let expected := runColumnWindow (layerColumnStep false) width t
          (Vector.ofFn fun i => erodedLayers 9 false (rowErode seed (a-t+i.val)))
        let one := cut.advance elapsed
        let two := (cut.advance (elapsed/2)).advance (elapsed-elapsed/2)
        decide (one.columns = expected) && decide (two.columns = expected)

def main : IO Unit := do
  unless [0,3,6,11].all (fun width => [0,719,2047].all (checkPiece width)) do
    throw (IO.userError "the compiled ninth-line Life piece disagrees with direct replay")
  IO.println "96 ninth-line Life snapshots agreed with direct replay and nested advance."
