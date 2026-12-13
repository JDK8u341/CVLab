import CVLab.FrontSixthMaskProbe

open CVLab CVLab.FrontSixth.History.ActionRank.Horizon.AllAges
open Relative.Many.ExactOne.Chain
open Priority.Code (reprMask save readRoute route)
open Engine (physicalRead)
open Engine.Probe (distinguish? collect fifteen expected identify?)

def main : IO Unit := do
  let codes := List.finRange 94
  let mut sizes := []
  for d in [0,1,2,3] do
    let size := (codes.map (save d)).eraseDups.length
    sizes := sizes ++ [size]
    for i in codes do
      for v in [[],[true],[false],[false,false],[true,false],[false,true],[true,true]] do
        if v.length ≤ d then
          for l in seedOptions do
            for r in seedOptions do
              unless readRoute d (save d i) v l r == route i (Priority.Code.rank v) l r do
                throw (IO.userError "Reduced service broke a cut.")
  unless sizes == [40,72,94,94] do throw (IO.userError "Incorrect number of cut labels.")
  for z in [93,122] do
    for i in codes do
      let xs := collect fifteen z (reprMask i)
      unless xs == expected fifteen i && identify? xs == some i do
        throw (IO.userError "Fixed probes lost the priority code.")
  unless (identify? []).isNone && (identify? (List.replicate 15 (some (8,10)))).isNone do
    throw (IO.userError "Malformed observation transcript accepted.")
  IO.println "15 fixed probes identified all 94 codes at both 93 and 122. Two malformed inputs rejected."
  let mut seen := 0
  let mut both := 0
  for i in codes do
    unless (distinguish? i i).isNone do throw (IO.userError "Self distinction.")
    for j in codes do
      if i.val < j.val then
        let some t := distinguish? i j | throw (IO.userError "Indistinguishable codes.")
        let a := physicalRead 122 (reprMask i) t.suffix t.entrance t.exit
        let b := physicalRead 122 (reprMask j) t.suffix t.entrance t.exit
        unless a != b && t.suffix.length ≤ 2 do throw (IO.userError "Invalid physical probe.")
        seen := seen+1
        if a.isSome && b.isSome then both := both+1
  let left := [false,false,false,true]
  let right := [false,false,true,true]
  let z := (false,false)
  let v := [false,false]
  unless physicalRead 122 left v z z == some (8,9) &&
      physicalRead 122 right v z z == some (9,8) do throw (IO.userError "Two-step separation.")
  IO.println s!"Labels {sizes}. All {seen} pairs physically separated, {both} with two successful solves. 0001 and 0011 gave (8,9) and (9,8) after 00."
