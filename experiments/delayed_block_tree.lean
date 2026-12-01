import CVLab.DelayedBlockTreePrograms

open CVLab CVLab.DelayedBlocks CVLab.DelayedBlocks.Dense CVLab.DelayedBlocks.Dense.Named
open CVLab.DelayedBlocks.Dense.Named.TreeEncoding

private def chain : Nat → Shape
  | 0 => .empty
  | n+1 => .branch (chain n) .empty

private def balanced : Nat → Shape
  | 0 => .empty
  | n+1 => let half := balanced n; .branch half (.branch half .empty)

private def shapes : List Shape :=
  [.empty,.star 4,chain 4,.branch (.star 2) (.star 1),
   .branch (.star 2) (.branch (.star 2) .empty)]

private def showBits (bits : List Bool) : String :=
  String.mk (bits.map fun b => if b then '1' else '0')

private def window (rows : Nat) (high : Bool) : List Point :=
  (List.range (dx high+11)).flatMap fun x : Nat =>
    (List.range (rows*dy high+12)).map fun y : Nat => ((x : Int)-5,(y : Int)-5)

private def withOrbit (rank count : Nat) : Bool :=
  rank == 0 || rank == count/2 || rank+1 == count

def main : IO Unit := do
  let atlasHigh := Atlas.build true
  let atlasLife := Atlas.build false
  for f in shapes do
    let es := f.edges
    let ns := List.finRange (f.size+1)
    let high := f.prepare false
    let life := f.prepare true
    let cardHigh := (f.tree false).card
    let cardLife := (f.tree true).card
    let codeHigh := highCode f high
    let codeLife := lifeCode f life
    let codeCanonical := canonicalCode f high
    let highSites := ns.map fun i => outputSite true (IndependentEncoding.address es.toList i)
    let lifeSites := ns.map fun i => outputSite false (LifeIndependent.address es i)
    let auxSites := (List.finRange es.size).map fun i => ((0,(36*i.val : Nat)+2) : Point)
    let highWindow := window (es.size+f.size+1) true
    let lifeWindow := window (3*(2*es.size+f.size+1)) false
    let parents := es.toList.map fun edge => toString edge.1.val
    IO.println (String.intercalate "," parents)
    IO.println s!"{cardHigh} {cardLife}"
    for key in List.finRange cardHigh do
      let p := codeHigh.unrank key
      let canonical := codeCanonical.unrank key
      unless codeHigh.rank p == key && codeCanonical.rank canonical == key do
        throw (IO.userError "HighLife or canonical Life round trip failed")
      IO.println (showBits (rootBit high key :: p.readWindow atlasHigh 2 highSites))
      IO.println (showBits (canonical.val.readWindow atlasLife 2 lifeSites ++
        canonical.val.readWindow atlasLife 0 auxSites))
      if withOrbit key.val cardHigh then
        for t in [0,2,1000000000000001] do
          IO.println (showBits (p.readWindow atlasHigh t highWindow))
          IO.println (showBits (canonical.val.readWindow atlasLife t lifeWindow))
    for key in List.finRange cardLife do
      let p := codeLife.unrank key
      unless codeLife.rank p == key do
        throw (IO.userError "Life round trip failed")
      IO.println (showBits (rootBit life key :: p.readWindow atlasLife 2 lifeSites ++
        p.readWindow atlasLife 0 auxSites))
      if withOrbit key.val cardLife then
        for t in [0,2,1000000000000001] do
          IO.println (showBits (p.readWindow atlasLife t lifeWindow))

  let n := 4096
  let f := Shape.star n
  for allLife in [false,true] do
    let cache := f.prepare allLife
    let total := (f.tree allLife).card
    let threshold := cache.val.row.get 0
    IO.println s!"{Nat.log2 (total-1)+1} {total-threshold}"
    let testRanks := [0,threshold-1,threshold,total-1]
    let readings ← testRanks.mapM fun k => do
      if bound : k < total then
        pure (rootBit cache ⟨k,bound⟩)
      else
        throw (IO.userError "stress code out of range")
    IO.println (showBits readings)

  -- The last ordinal of a complete binary tree selects the even
  -- levels. Read marks near both ends of the flattened arrays.
  let f := balanced 12
  let high := f.prepare false
  let life := f.prepare true
  let es := f.edges
  let endpoints : List (Fin (f.size+1)) :=
    [0,⟨1,by
      change 1 < (balanced 12).size + 1
      rw [balanced,Shape.size]
      omega⟩,Fin.last f.size]
  let highSites := endpoints.map fun i => outputSite true (IndependentEncoding.address es.toList i)
  let lifeSites := endpoints.map fun i => outputSite false (LifeIndependent.address es i)
  let highRank := (f.tree false).card-1
  let lifeRank := (f.tree true).card-1
  if highOK : highRank < (f.tree false).card then
    let p := (highCode f high).unrank ⟨highRank,highOK⟩
    IO.println s!"{p.values.toArray.size} {showBits (p.readWindow atlasHigh 2 highSites)}"
  else
    throw (IO.userError "stress HighLife code out of range")
  if lifeOK : lifeRank < (f.tree true).card then
    let p := (lifeCode f life).unrank ⟨lifeRank,lifeOK⟩
    IO.println s!"{p.values.toArray.size} {showBits (p.readWindow atlasLife 2 lifeSites)}"
    IO.println (showBits (p.readWindow atlasLife 0 [(0,2),(0,36*(es.size-1)+2)]))
  else
    throw (IO.userError "stress Life code out of range")
