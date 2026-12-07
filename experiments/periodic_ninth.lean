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

private def centeredSlab : GapLayerSlab := ⟨4,3,3,1,4,by decide⟩

private def directCentered (high : Bool) (a b : Nat) : Bool :=
  let left := (List.range 3).map fun i => (gapLaneWord 3 a).getD (2-i) false
  let right := (List.range 3).map fun i => (gapLaneWord 3 b).getD i false
  let seed := left ++ [false,false,false] ++ right
  let columns := Vector.ofFn (fun i : Fin 9 => erodedLayers 5 false (seed.getD i.val false))
  ((runColumnWindow (layerColumnStep high) 1 4 columns)[0])[4]

private def checkCentered (high : Bool) : Bool :=
  (List.range 2).all fun a =>
    (List.range 2).all fun b =>
      let block := gapSlabOrientedBlock high centeredSlab true 2 2 a b
      (List.range 16).all fun lane =>
        let left := 4*a+lane%4
        let right := 4*b+lane/4
        let expected := directCentered high left right
        expected == directCentered high right left && expected == block.getLsbD lane

def main : IO Unit := do
  unless [0,3,6,11].all (fun width => [0,719,2047].all (checkPiece width)) do
    throw (IO.userError "the compiled ninth-line Life piece disagrees with direct replay")
  IO.println "96 ninth-line Life snapshots agreed with direct replay and nested advance."
  unless [false,true].all checkCentered do
    throw (IO.userError "the oriented block disagrees with direct or reflected replay")
  IO.println "128 oriented lanes agreed with direct and reflected replay."
