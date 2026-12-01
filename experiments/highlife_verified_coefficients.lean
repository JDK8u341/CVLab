import CVLab.HighLifeReflectedCoefficients
import CVLab.HighLifeCrossCoefficient
import CVLab.HighLifeEdgeDegree

open CVLab.UniformRows
open CVLab.UniformRows.PackedParity

example : [0,1,2,3,4,5,6].map crossCoreParity = [true,true,true,false,true,false,false] := by
  decide +kernel

#eval ([18,17].map (fun d => reflectedCoefficient 18 [d]), reflectedCoefficient 18 [0,18])
#eval ([23,22].map (fun d => reflectedCoefficient 23 [d]), reflectedCoefficient 23 [0,22])

example : [(0,0),(0,1),(1,1),(1,2),(2,2),(2,3),(3,3)].map
    (fun (cut,rest) => crossBatches cut rest) = [true,true,true,false,true,false,false] := by
  decide +kernel

example : degreeCandidateParity (time := 4) (0 : Fin 9) (7 : Fin 9) (by decide) = true := by
  decide +kernel

#eval crossBatches 7 9
