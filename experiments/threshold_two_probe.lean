import CVLab.ThresholdTwoProbe

open CVLab CVLab.ThresholdSeamClosure
open CVLab.ThresholdSeamClosure.EndpointSignatures (supported portName denseRoot denseRoot_closed width)
open CVLab.ThresholdSeamClosure.TwoProbe
open CVLab.IndependentChainConditionalBudget (Port Layout)

private abbrev widths : Fin 2 → Nat := fun _ => 6

private def edges : List (Seam widths) :=
  [⟨0,0,1,2⟩,⟨0,4,1,2⟩,⟨0,4,0,1⟩,⟨1,4,0,0⟩,⟨1,4,0,4⟩,⟨1,5,1,0⟩,⟨0,4,1,2⟩]

private def small : IO Unit := do
  let layout := Layout.build widths
  let ports := List.finRange layout.size
  let mut compared := 0
  let mut intervals := 0
  for mask in [:2^edges.length] do
    let seams := edges.zipIdx.filterMap fun (edge,i) => if mask.testBit i then some edge else none
    let g := Fiber.geometry seams
    let root := denseRoot seams layout
    for lane in List.finRange 2 do
      for entry in (supported seams [] lane).attach do
        let r := entry.val
        if room : r.lo+2 < r.hi then
          let (x,y,b) := bestWithin g lane r entry.property room
          let mut denseBest := layout.size
          let mut picked := false
          for i in ports do
            for j in ports do
              let p := layout.port i
              let q := layout.port j
              if p.1 == lane && q.1 == lane then
                if left : r.lo ≤ p.2.val ∧ p.2.val+1 < r.hi then
                  if right : r.lo ≤ q.2.val ∧ q.2.val+1 < r.hi then
                    if ordered : p.2.val < q.2.val then
                      let dense := (root.widthCertificate (denseRoot_closed seams layout) [i,j]).val.chains.length
                      unless worst g lane entry.property left right ordered == dense do
                        throw (IO.userError s!"pair width differs on seam mask {mask} at {(p.2.val,q.2.val)}")
                      denseBest := min denseBest dense
                      if p.2.val == x ∧ q.2.val == y then picked := dense == b
                      compared := compared+1
          unless picked && denseBest == b do
            throw (IO.userError s!"computed pair failed in interval {repr r} at seam mask {mask}")
          intervals := intervals+1
  IO.println s!"Compared {compared} pair widths and {intervals} interval optima with dense references."

private abbrev big : Nat := 2^128
private abbrev wide : Fin 2 → Nat := fun i => if i.val = 0 then 4*big+1 else 2*big

private def large : IO Unit := do
  let seams : List (Seam wide) := [⟨0,⟨4*big-1,by decide⟩,1,⟨big-1,by decide⟩⟩]
  let g := Fiber.geometry seams
  let mut tested := false
  for entry in (supported seams [] 0).attach do
    let r := entry.val
    if room : r.lo+2 < r.hi then
      if r.lo == 0 && r.hi == 4*big then
        let (x,y,b) := bestWithin g 0 r entry.property room
        let expected := (8*big-1)/3
        unless b == expected && x == 7*big-2*b-2 && y == 6*big-b do
          throw (IO.userError "wide pair disagreed with the three-branch calculation")
        let some p := if hx : x < wide 0 then some (⟨0,⟨x,hx⟩⟩ : Port wide) else none
          | throw (IO.userError "first wide probe is outside its lane")
        let some q := if hy : y < wide 0 then some (⟨0,⟨y,hy⟩⟩ : Port wide) else none
          | throw (IO.userError "second wide probe is outside its lane")
        unless width seams [p,q] == b do
          throw (IO.userError "the other exact width algorithm disagreed on the wide pair")
        tested := true
        IO.println s!"An interval of {4*big-1} markers gave the pair {(x,y)} with exact score {b}."
  unless tested do throw (IO.userError "the expected wide feasible interval was absent")

private abbrev holed : Fin 1 → Nat := fun _ => 11

private def acrossIntervals : IO Unit := do
  let seams : List (Seam holed) := [⟨0,6,0,3⟩]
  let g := Fiber.geometry seams
  let mut localBest := 11
  for entry in (supported seams [] 0).attach do
    if room : entry.val.lo+2 < entry.val.hi then
      let (_,_,b) := bestWithin g 0 entry.val entry.property room
      localBest := min localBest b
  let left : Port holed := ⟨0,2⟩
  let right : Port holed := ⟨0,8⟩
  let separate := width seams [left,right]
  unless localBest == 4 && separate == 2 do
    throw (IO.userError "the cross-interval example did not improve on the local optimum")
  IO.println s!"On the holed lane the best within-interval budget was {localBest}. A pair across the hole used {separate}."

def main : IO Unit := do
  small
  large
  acrossIntervals
