import CVLab.GliderCycleClockBudget

open CVLab CVLab.DelayedBlocks CVLab.DelayedBlocks.Dense CVLab.DelayedBlocks.Dense.Named
open LifeHistory LifeHistory.RectangleCover Glider.SingleClock

private def initial : List Point := [(1,0),(2,1),(0,2),(1,2),(2,2)]
private abbrev Cells := Std.HashSet Point

private def moved (k : Nat) : Cells :=
  Std.HashSet.ofList (initial.map fun (x,y) => (x+(k : Int),y+(k : Int)))

-- Finite whole-plane sparse Life/HighLife iteration from only the five seed
-- cells. This oracle does not read the four-step return law or phase table.
private def step (high : Bool) (cells : Cells) : Cells := Id.run do
  let neighbours : List Point := [(-1,-1),(-1,0),(-1,1),(0,-1),(0,1),(1,-1),(1,0),(1,1)]
  let mut counts : Std.HashMap Point Nat := {}
  for p in cells do
    for q in neighbours do
      let site := add p q
      counts := counts.insert site (counts.getD site 0 + 1)
  let mut result : Cells := {}
  for (site,count) in counts do
    if count == 3 || (count == 2 && cells.contains site) || (high && count == 6 && !cells.contains site) then
      result := result.insert site
  return result

private def around (k : Nat) : List Point :=
  (List.range 7).flatMap fun (i : Nat) => (List.range 7).map fun (j : Nat) =>
    ((k : Int)+(i : Int)-2,(k : Int)+(j : Int)-2)

private def trial (start size k : Nat) (world : Config) : IO Nat := do
  let budget := searchBudget size
  let index := cyclePolicy start size
  let clock := clockPolicy start size
  let plane := planePolicy start size
  let (sites,found) := AdaptiveCellQueries.trace index world index.start budget
  let (clockSites,tick) := AdaptiveCellQueries.trace clock world clock.start budget
  let (planeSites,answer) := AdaptiveCellQueries.trace plane world plane.start budget
  let some restored := answer | throw (IO.userError s!"plane decoder exhausted its {budget} reads")
  unless found == some k && tick == some (4*k) && sites == clockSites && sites == planeSites do
    throw (IO.userError s!"policy disagrees on clock or actual trace at {(start,size,k)}")
  let checks := around k ++ around start ++ around (start+size) ++ [(-1,-1)] ++ sites
  let expected := moved k
  unless checks.all (fun q => restored q == expected.contains q && world q == expected.contains q) do
    throw (IO.userError "recovered plane differs from translated five-cell oracle")
  return sites.length

private def smallRule (high : Bool) : IO Unit := do
  let mut cells := moved 0
  let mut samples := #[cells]
  for t in [1:121] do
    cells := step high cells
    if t%4 == 0 then
      let expected := moved (t/4)
      unless cells.size == expected.size && cells.toList.all expected.contains do
        throw (IO.userError s!"ordinary evolution differs from the full glider support at time {t}")
      samples := samples.push cells
  let mut cases := 0
  let mut maxima := []
  let mut fixedMaxima := []
  for size in [:26] do
    let target := if size ≤ 1 then 0 else (size+1)/2
    unless searchBudget size == target do throw (IO.userError "budget differs from expected bound")
    let mut longest := 0
    for start in [0,5] do
      let fixed := fixedSites start size
      unless fixed.length == (2*(size-1)+2)/3 && fixed.length == fixedClockBudget size do
        throw (IO.userError "wrong fixed schedule length")
      let mut transcripts : Std.HashSet (List Bool) := {}
      for k in [start:start+size] do
        let observed := samples[k]!
        let reads ← trial start size k observed.contains
        let bits := fixed.map observed.contains
        unless readFixed start size bits == k && !transcripts.contains bits do
          throw (IO.userError "fixed schedule has ambiguous transcript or incorrect decoded cycle")
        transcripts := transcripts.insert bits
        longest := max longest reads
        cases := cases+1
      unless transcripts.size == size do throw (IO.userError "missing fixed transcript")
    unless longest == target do throw (IO.userError s!"no witness for the promised worst case at size {size}")
    maxima := longest :: maxima
    fixedMaxima := fixedClockBudget size :: fixedMaxima
  let name := if high then "HighLife" else "Life"
  IO.println s!"{name}: {cases} clock inputs, 120 sparse steps, widths 0..25 worst-case reads {maxima.reverse}"
  IO.println s!"{name}: one distinct fixed transcript per cycle, widths 0..25 fixed reads {fixedMaxima.reverse}"

private def wide : IO Unit := do
  let start := 10^40+7
  let h := 257
  let fixed := fixedSites start h
  unless fixed.length == 171 do throw (IO.userError "unexpected fixed budget at 257 cycles")
  let mut depths := []
  for k in [start,start+h/2,start+h-1] do
    let observed := moved k
    let reads ← trial start h k observed.contains
    unless readFixed start h (fixed.map observed.contains) == k do throw (IO.userError "wrong fixed large-clock decode")
    depths := reads :: depths
  unless depths.reverse == [2,66,128] do throw (IO.userError s!"unexpected wide traces {depths.reverse}")
  IO.println s!"{h} candidate cycles at start {start}, first/middle/last took {depths.reverse} adaptive visits versus {fixed.length} fixed visits; each input oracle stores five coordinates"
  let huge := 10^40+39
  let mut early := []
  for k in [start,start+100,start+300] do
    let reads ← trial start huge k (moved k).contains
    early := reads :: early
  unless early.reverse == [2,52,152] do throw (IO.userError "unexpected early traces over huge horizon")
  IO.println s!"{huge} candidate cycles, offsets 0/100/300 took {early.reverse} visits"

def main : IO Unit := do
  smallRule false
  smallRule true
  wide
