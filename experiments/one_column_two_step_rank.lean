import CVLab.OneColumnTwoStepRank

open CVLab.CausalColumnSeam.ExteriorCut.OneColumnTwoStep
open CVLab.CausalColumnSeam.ExteriorCut.OneColumnTwoStep.AffineRank

#guard (List.range 7).map (fun height => (features height).length) == [0,20,36,50,64,78,92]
#guard (features 12).length == 176

private def west : Port 5 := bits (0b011010111 : BitVec 9)

example : (encodeValues west).length = 78 := by decide +kernel

example (high : Bool) (row : Fin 5) (east : Window) :
    decodeRead 5 (encodeValues west) row east = measured high west (eastWitness row east) row := by
  have resolved := decodeRead_exact high west (eastWitness row east) row
  rwa [eastWitness_slice] at resolved

example (high : Bool) (bank : List (CVLab.Observation (Port 1))) :
    Answers high 1 bank → 20 ≤ bank.length :=
  features_lower high 1 bank

example (high : Bool) (height : Nat) (bank : List (CVLab.Observation (Port (height+2)))) :
    Answers high (height+2) bank → 14*(height+2)+8 ≤ bank.length :=
  features_lower high (height+2) bank

#print axioms minimum_features
#print axioms decodeRead_exact

private def checkDecoded (high : Bool) : Bool :=
  (List.finRange 5).all fun row =>
    (List.finRange 32).all fun east =>
      let word : Window := BitVec.ofFin east
      decodeRead 5 (encodeValues west) row word == read high (slice west row) word

#guard checkDecoded false && checkDecoded true
