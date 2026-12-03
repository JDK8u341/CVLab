import CVLab.ThresholdSingleProbe

open CVLab CVLab.ThresholdSeamClosure
open CVLab.ThresholdSeamClosure.EndpointSignatures
open CVLab.ThresholdSeamClosure.SingleProbe
open CVLab.IndependentChainConditionalBudget (Layout Port)

private def check {m : Nat} {widths : Fin m → Nat} (seams : List (Seam widths)) : IO Nat := do
  let g := Fiber.geometry seams
  let layout := Layout.build widths
  let root := denseRoot seams layout
  let ports := List.finRange layout.size
  let mut scores : List Nat := []
  for i in ports do
    let score := (root.widthCertificate (denseRoot_closed seams layout) [i]).val.chains.length
    unless worst g (layout.port i) == score do
      throw (IO.userError s!"single-marker width diverged at {layout.name i}")
    scores := score::scores
  let expected := scores.foldl (fun previous n => some (min (previous.getD n) n)) none
  unless (best g).map Prod.snd == expected do
    throw (IO.userError "compressed minimizer disagreed with an exhaustive scan of the dense layout")
  if let some (p,b) := best g then
    unless ports.any (fun i => layout.name i == portName p) && worst g p == b do
      throw (IO.userError "the chosen marker did not attain the returned minimum")
  pure ports.length

private abbrev smallWidths : Fin 2 → Nat := fun _ => 2

private def smallEdges : List (Seam smallWidths) :=
  [⟨0,0,1,0⟩,⟨0,0,1,1⟩,⟨0,1,1,0⟩,⟨0,1,1,1⟩,⟨1,0,0,0⟩,
    ⟨1,0,0,1⟩,⟨1,1,0,0⟩,⟨1,1,0,1⟩,⟨0,1,0,0⟩,⟨1,1,1,0⟩]

private abbrev mixedWidths : Fin 3 → Nat := fun i => if i.val = 0 then 5 else if i.val = 1 then 0 else 4

private def left (p : Fin 5) : Fin (mixedWidths 0) := p
private def right (p : Fin 4) : Fin (mixedWidths 2) := p

private def mixedEdges : List (Seam mixedWidths) :=
  [⟨0,left 0,2,right 0⟩,⟨0,left 3,2,right 1⟩,⟨0,left 4,2,right 3⟩,⟨2,right 2,0,left 0⟩,
    ⟨2,right 3,0,left 4⟩,⟨0,left 4,0,left 1⟩,⟨2,right 2,2,right 0⟩,⟨0,left 3,2,right 1⟩]

private def subsets {m : Nat} {widths : Fin m → Nat} (edges : List (Seam widths)) : IO Nat := do
  let mut count := 0
  for mask in [:2^edges.length] do
    let seams := edges.zipIdx.filterMap fun (edge,i) => if mask.testBit i then some edge else none
    count := count + (← check seams)
  pure count

private abbrev big : Nat := 2^128
private abbrev wideWidths : Fin 2 → Nat := fun i => if i.val = 0 then 4*big+1 else 2*big
private def wideSeams : List (Seam wideWidths) := [⟨0,⟨3*big,by decide⟩,1,⟨big-1,by decide⟩⟩]

private def huge : IO Unit := do
  let g := Fiber.geometry wideSeams
  let some (p,b) := best g | throw (IO.userError "no wide minimizer")
  unless portName p == (0,5*big/2) && b == 7*big/2 && (candidates g).length == 6 &&
      cost g p true == b-1 && cost g p false == b && width wideSeams [p] == b do
    throw (IO.userError "asymmetric wide minimizer, branch costs or candidate count differed")
  IO.println s!"Six candidates cover {6*big+1} markers. The exact minimax score is {b} at {portName p}."

def main : IO Unit := do
  let a ← subsets smallEdges
  let b ← subsets mixedEdges
  let c ← check ([] : List (Seam (fun (_ : Fin 2) => 0)))
  let d ← check ([] : List (Seam (fun (_ : Fin 0) => 0)))
  let e ← check ([] : List (Seam (fun (_ : Fin 1) => 1)))
  IO.println s!"Compared {a+b+c+d+e} single-marker scores and 1283 layout optima with dense references."
  huge
