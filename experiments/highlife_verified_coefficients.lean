import CVLab.HighLifeReflectedCoefficients
import CVLab.HighLifeCrossCoefficient

open CVLab.UniformRows
open CVLab.UniformRows.PackedParity

example : [0,1,2,3,4,5,6].map crossCoreParity = [true,true,true,false,true,false,false] := by
  decide +kernel

#eval ([18,17].map (fun d => reflectedCoefficient 18 [d]), reflectedCoefficient 18 [0,18])
#eval ([23,22].map (fun d => reflectedCoefficient 23 [d]), reflectedCoefficient 23 [0,22])
