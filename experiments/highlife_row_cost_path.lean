import CVLab.HighLifeRowCostPath
import CVLab.BinaryCutPolarity

open CVLab CVLab.HighLifeRowBlocks.CutGoals
open CVLab.FiniteCapacityFlow.BinaryCut

private def zero : Table := ⟨0,0,0,0⟩

private def dark : Goal := ⟨1,0,false,1⟩
private def darkCost : Table := Path.table [dark]

private def checkPolarity : IO Unit := do
  let even : Table := ⟨0,1,1,0⟩
  let openChain : List (Polarity.Interaction 3) := [⟨0,1,darkCost⟩,⟨1,2,darkCost⟩]
  let cycle := openChain ++ [⟨2,0,darkCost⟩]
  let consistentCycle := openChain ++ [⟨2,0,even⟩]
  let some labels := Polarity.solve consistentCycle | throw (IO.userError "the consistent parity cycle was rejected")
  unless (Polarity.solve cycle).isNone &&
      (Polarity.path [darkCost,even,darkCost] false) == [false,true,true,false] &&
      consistentCycle.all (fun e => decide ((e.cost.recode (labels e.left) (labels e.right)).Submodular)) do
    throw (IO.userError "polarity solving changed a shared name or accepted an odd conflict")
  IO.println "The shared polarity solver accepted the consistent cycle and rejected three forced flips."

private def checkTables : IO Unit := do
  let choices : List Table := [zero,⟨1,0,0,1⟩,⟨3,4,2,9⟩,darkCost]
  let mut checked := 0
  for a in choices do
    for b in choices do
      for c in choices do
        let left := ((CostPath.Program.edge a).join (.edge b)).join (.edge c)
        let right := (CostPath.Program.edge a).join ((CostPath.Program.edge b).join (.edge c))
        for start in [false,true] do
          for finish in [false,true] do
            let brute := [false,true].foldl (fun best x =>
              [false,true].foldl (fun best y => min best (a.eval start x+b.eval x y+c.eval y finish)) best)
              (a.eval start false + b.eval false false + c.eval false finish)
            for program in [left,right] do
              unless program.summary.eval start finish == brute &&
                  CostPath.energy program.flatten (program.letter start finish) == brute &&
                  program.letter start finish 0 == start && program.letter start finish 3 == finish do
                throw (IO.userError "reparenting changed an optimum or lost the shared witness")
            checked := checked+1
  let x := CostPath.Program.edge zero
  let cross := CostPath.Program.edge ⟨1,0,0,1⟩
  unless ((x.join cross).join x).letter false false 1 && !(x.join (cross.join x)).letter false false 1 do
    throw (IO.userError "the tie-breaking regression failed")
  let pattern := x.join cross
  let mixed := pattern.repeatBits [false,true,true]
  let expected := (List.replicate 11 pattern.flatten).flatten.map (fun table =>
    (table.ff,table.ft,table.tf,table.tt))
  unless mixed.width == 22 && mixed.flatten.map (fun table => (table.ff,table.ft,table.tf,table.tt)) == expected do
    throw (IO.userError "binary repetition changed a mixed repeated pattern's order")
  IO.println s!"{checked} endpoint optima matched exhaustive three-factor costs under both associations."

private def checkSmallPhysical : IO Unit := do
  let groups : List (List Goal) := [[],[dark],[dark,⟨2,1,false,3⟩],[⟨1,0,true,2⟩],[]]
  let start : Int := -3
  let bundles := Path.place (start+1) groups
  let some program := Path.prepare groups | throw (IO.userError "a physical path with negative interaction was rejected")
  let physical := fun j => Path.word program start j
  let f := Path.frame program start
  let mut flat := totalLoss bundles (fun _ => false)
  for mask in List.range (2^f.length) do
    let word := fun j => if f.origin ≤ j && j < f.origin+(f.length : Int)
      then mask.testBit (j-f.origin).toNat else false
    flat := min flat (totalLoss bundles word)
  unless flat == Path.minimum program && totalLoss bundles physical == flat &&
      (compile f bundles).isNone && program.width == groups.length do
    throw (IO.userError "the path failed its exact physical optimum comparison")
  for t in List.range 4 do
    let seed := UniformRows.place (HighLifeRowBlocks.row physical)
    for j in List.range 32 do
      let p : Point := (0,(j : Int)-15)
      unless Path.cellAt program start t p == evolve highLife t seed p do
        throw (IO.userError "the path's on-demand witness did not give the correct physical state")
  let lights : List (List Goal) := [[],[⟨1,0,true,4⟩],[⟨3,0,true,3⟩,⟨2,1,false,1⟩],[]]
  let some minPath := Path.prepare lights | throw (IO.userError "a nonempty path was rejected")
  let some cut := compile (Path.frame minPath start) (Path.place (start+1) lights)
    | throw (IO.userError "a submodular comparison was rejected")
  unless Path.minimum minPath == cut.solve.loss do
    throw (IO.userError "the exact cut and path optima differed")
  IO.println s!"The physical path attained loss {flat} over 16 seeds, with 128 direct cell checks and an exact cut comparison."

private def checkShared : IO Unit := do
  let span : Nat := 2^128
  let part := CostPath.Program.edge darkCost
  let unit := part.join part
  let bits := List.replicate 127 false
  let p := unit.repeatBits bits
  let origin : Int := -(span : Int)
  let ordinal := span-5
  let visits := p.letterVisits ordinal
  let site : Point := (0,4*(origin+2))
  unless p.width == span && Path.minimum p == span/2 &&
      visits ≤ 2+2*bits.length && !Path.word p origin origin &&
      Path.word p origin (origin+1) && !Path.word p origin (origin+2) &&
      Path.word p origin (origin+(ordinal : Int)) &&
      !Path.word p origin (origin+(span : Int)) && !Path.cellAt p origin (span+1) site do
    throw (IO.userError "the 2^128-factor shared path changed its optimum, address, or large-time read")
  IO.println s!"Two shared blocks repeated to 2^128 factors. Exact loss was 2^127 and the distant letter visited {visits} nodes."

def main : IO Unit := do
  checkPolarity
  checkTables
  checkSmallPhysical
  checkShared
