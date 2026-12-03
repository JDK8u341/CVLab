import CVLab.ThresholdMarkerInterface

open CVLab CVLab.ThresholdSeamClosure
open DelayedBlocks.Dense.Named.LifeHistory.RectangleCover (Glider.marker)

private abbrev widths : Fin 2 → Nat := fun _ => 2

private def edges : List (Seam widths) :=
  [⟨0,0,1,0⟩,⟨0,0,1,1⟩,⟨0,1,1,0⟩,⟨0,1,1,1⟩,
    ⟨1,0,0,0⟩,⟨1,0,0,1⟩,⟨1,1,0,0⟩,⟨1,1,0,1⟩]

private def query (i : Fin 5) : MarkerInterface.Observation widths :=
  match i.val with
  | 0 => ⟨0,0,0⟩
  | 1 => ⟨10^91+3,0,0⟩
  | 2 => ⟨2,1,1⟩
  | 3 => ⟨8,0,1⟩
  | _ => ⟨17,1,0⟩

private def models : List (IndependentGliderQueries.Thresholds widths) :=
  (List.finRange 3).flatMap (fun a => (List.finRange 3).map (fun b i => if i = 0 then a else b))

private def physical (cuts : IndependentGliderQueries.Thresholds widths) (p : MarkerInterface.Observation widths) : Bool :=
  IndependentGliderQueries.read widths cuts p.time (Glider.marker p.time (p.lane.val : Int) (p.slot.val : Int))

private def exhaustive : IO Unit := do
  let mut checks := 0
  for mask in [:256] do
    let seams := edges.zipIdx.filterMap (fun (e,i) => if mask.testBit i then some e else none)
    let pins := if mask.testBit 4 then [(query 4,(mask.testBit 5))] else []
    let accepted := models.filter fun cuts => seams.all (fun edge =>
      !(decide ((cuts edge.src).val ≤ edge.trigger.val)) || decide ((cuts edge.dst).val ≤ edge.target.val)) &&
      pins.all (fun (p,value) => physical cuts p == value)
    let table := MarkerInterface.compilePhysical seams pins query
    for code in [:32] do
      let value : Fin 5 → Bool := fun i => code.testBit i.val
      let reference := accepted.any (fun cuts => (List.finRange 5).all (fun i => physical cuts (query i) == value i))
      unless table.check value == reference do
        throw (IO.userError s!"compiled marker interface mismatch for seams {mask} and values {code}")
      checks := checks+1
  IO.println s!"Checked {checks} joint multi-clock requests against all nine threshold pairs."

private def sparse : IO Unit := do
  let laneCount := 2^128
  let width := 2^130
  let dimensions : Fin laneCount → Nat := fun _ => width
  let left : Fin laneCount := ⟨2^119,by decide⟩
  let right : Fin laneCount := ⟨2^124,by decide⟩
  let slot : Fin width := ⟨2^126,by decide⟩
  let seams : List (Seam dimensions) := [⟨left,slot,right,slot⟩]
  let expose : Fin 3 → MarkerInterface.Observation dimensions := fun i =>
    if i.val = 0 then ⟨0,left,slot⟩ else if i.val = 1 then ⟨10^180+3,left,slot⟩ else ⟨10^200,right,slot⟩
  let table := MarkerInterface.compilePhysical seams [] expose
  let states := (List.range 8).filter (fun code => table.check (fun i => code.testBit i.val))
  unless states == [0,4,7] do
    throw (IO.userError s!"expected three compatible sparse outputs, got {states}")
  let sentinel := MarkerInterface.compile seams [] (fun (_ : Fin 1) => (left,width))
  unless sentinel.check (fun _ => true) && !(sentinel.check (fun _ => false)) do
    throw (IO.userError "an order comparison at the upper sentinel must be true")
  IO.println s!"Compiled two actual marker names in {laneCount} lanes of width {width}; repeated clocks share an identity."

def main : IO Unit := do
  exhaustive
  sparse
