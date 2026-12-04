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
            let cost (pair : Bool × Bool) := a.eval start pair.1+b.eval pair.1 pair.2+c.eval pair.2 finish
            let least := [(false,true),(true,false),(true,true)].foldl
              (fun best pair => if cost pair < cost best then pair else best) (false,false)
            let brute := cost least
            for program in [left,right] do
              unless program.summary.eval start finish == brute &&
                  CostPath.energy program.flatten (program.letter start finish) == brute &&
                  program.letter start finish 0 == start && program.letter start finish 3 == finish &&
                  program.canonicalLetter start finish 1 == least.1 &&
                  program.canonicalLetter start finish 2 == least.2 do
                throw (IO.userError "reparenting changed an optimum or lost the shared witness")
            checked := checked+1
  let x := CostPath.Program.edge zero
  let cross := CostPath.Program.edge ⟨1,0,0,1⟩
  unless ((x.join cross).join x).letter false false 1 && !(x.join (cross.join x)).letter false false 1 do
    throw (IO.userError "the tie-breaking regression failed")
  let assocLeft := (x.join cross).join x
  let assocRight := x.join (cross.join x)
  for time in List.range 4 do
    for j in List.range 18 do
      let site : Point := (-1,(j : Int)-7)
      unless Path.canonicalCellAt assocLeft (-1) time site == Path.canonicalCellAt assocRight (-1) time site do
        throw (IO.userError "reassociation changed a canonical physical cell")
  let pattern := x.join cross
  let mixed := pattern.repeatBits [false,true,true]
  let expected := (List.replicate 11 pattern.flatten).flatten.map (fun table =>
    (table.ff,table.ft,table.tf,table.tt))
  unless mixed.width == 22 && mixed.flatten.map (fun table => (table.ff,table.ft,table.tf,table.tt)) == expected do
    throw (IO.userError "binary repetition changed a mixed repeated pattern's order")
  IO.println s!"{checked} endpoint optima and lexicographic minimizers matched exhaustive three-factor references under both associations."

private def checkSmallPhysical : IO Unit := do
  let groups : List (List Goal) := [[],[dark],[dark,⟨2,1,false,3⟩],[⟨1,0,true,2⟩],[]]
  let start : Int := -3
  let bundles := Path.place (start+1) groups
  let some program := Path.prepare groups | throw (IO.userError "a physical path with negative interaction was rejected")
  let physical := Path.canonicalWord program start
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
      unless Path.canonicalCellAt program start t p == evolve highLife t seed p do
        throw (IO.userError "the path's on-demand witness did not give the correct physical state")
  for i in List.range groups.length do
    let some next := Path.replaceGroup program i [] | throw (IO.userError "a valid local replacement was rejected")
    let some rebuilt := Path.prepare (groups.set i []) | throw (IO.userError "rebuilding a changed path failed")
    unless Path.minimum next == Path.minimum rebuilt &&
        (List.range (groups.length+1)).all (fun j =>
          next.canonicalLetter false false j == rebuilt.canonicalLetter false false j) &&
        next.width == program.width && next.height == program.height do
      throw (IO.userError "the local rewrite changed another factor or the canonical solution")
  let lights : List (List Goal) := [[],[⟨1,0,true,4⟩],[⟨3,0,true,3⟩,⟨2,1,false,1⟩],[]]
  let some minPath := Path.prepare lights | throw (IO.userError "a nonempty path was rejected")
  let some cut := compile (Path.frame minPath start) (Path.place (start+1) lights)
    | throw (IO.userError "a submodular comparison was rejected")
  unless Path.minimum minPath == cut.solve.loss do
    throw (IO.userError "the exact cut and path optima differed")
  IO.println s!"The physical path attained loss {flat} over 16 seeds, with 128 direct cell checks, local edits versus rebuilding, and an exact cut comparison."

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
  let changedIdx := span-4
  let some edited := Path.replaceGroup p changedIdx [] | throw (IO.userError "the distant ordinal was rejected")
  let some fork := Path.replaceGroup p 0 [] | throw (IO.userError "the first ordinal was rejected on a fork")
  let some editedTwice := Path.replaceGroup edited 0 [] | throw (IO.userError "the distant edit lost the first ordinal")
  let editVisits := p.replaceVisits changedIdx
  unless editVisits == visits && Path.minimum edited == span/2-1 && Path.minimum fork == span/2-1 &&
      Path.minimum editedTwice == span/2-2 && Path.minimum p == span/2 &&
      p.width == edited.width && (Path.replaceGroup p span []).isNone &&
      Path.canonicalWord edited origin (origin+(ordinal : Int)) &&
      !Path.canonicalCellAt fork origin (span+1) site do
    throw (IO.userError "a local replacement changed another occurrence or materialized the path")
  IO.println s!"On 2^128 shared factors, the distant letter and the factor edit each visited {editVisits} nodes."
  IO.println "Independent edits lowered the exact loss by one per occurrence, preserving the original branch."

private def checkContexts : IO Unit := do
  let choices := [CostPath.Program.edge zero,.edge ⟨0,1,1,0⟩,.edge ⟨3,4,2,9⟩,.edge darkCost]
  let mut checked := 0
  for x in choices do
    for y in choices do
      for z in choices do
        for program in [(x.join y).join z,x.join (y.join z)] do
          for (a,b) in [(false,false),(false,true),(true,false),(true,true)] do
            for (c,d) in [(false,false),(false,true),(true,false),(true,true)] do
              for lo in List.range 5 do
                for hi in List.range 5 do
                  let direct := (List.range 3).find? fun i => lo ≤ i && i < hi &&
                    program.canonicalLetter a b (i+1) != program.canonicalLetter c d (i+1)
                  unless direct == program.contextDifference a b c d lo hi &&
                      program.contextDifferenceVisits a b c d lo hi ≤ program.height do
                    throw (IO.userError "a cached context query failed its reference or height bound")
                  checked := checked+1
  IO.println s!"{checked} conditional windows matched the letter-by-letter reference, with every visit count within the tree height."

private def checkLongContexts : IO Unit := do
  let n : Nat := 2^128
  let bits := List.replicate 128 false
  let independent := (CostPath.Program.edge zero).repeatBits bits
  let coupled := (CostPath.Program.edge (Path.table Path.Propagation.agree)).repeatBits bits
  let unchanged := independent.contextDifference false false true false 0 n
  let unchangedVisits := independent.contextDifferenceVisits false false true false 0 n
  let tail := independent.contextDifference false false false true 0 n
  let tailVisits := independent.contextDifferenceVisits false false false true 0 n
  let lo := n-9
  let remote := coupled.contextDifference false false true true lo (n-2)
  let remoteVisits := coupled.contextDifferenceVisits false false true true lo (n-2)
  let some rev := independent.patch [] | throw (IO.userError "the empty patch was rejected")
  unless unchanged.isNone && unchangedVisits == 1 && tail == some (n-1) && tailVisits == 129 &&
      remote == some lo && remoteVisits == 129 &&
      rev.firstDifference false false true false 0 n == unchanged &&
      rev.differenceVisits false false true false 0 n == unchangedVisits &&
      rev.firstDifference false false false true 0 n == tail &&
      rev.differenceVisits false false false true 0 n == tailVisits &&
      (independent.contextDifference false false false true 0 (n-1)).isNone do
    throw (IO.userError "long conditional windows failed to exploit the cached disagreement index")
  IO.println s!"On 2^128 factors, equal owned letters took {unchangedVisits} visit despite different starts. The final-only and distant-interior differences each took {tailVisits} visits."

private def checkPatches : IO Unit := do
  let groups : List (List Goal) := [[],[dark],[dark,⟨2,1,false,3⟩],[],[dark],[]]
  let light : Goal := ⟨0,1,true,2⟩
  let some base := Path.prepare groups | throw (IO.userError "the patch test path failed to compile")
  let batches : List (List (Nat × List Goal)) :=
    [[],[(0,[dark])],[(5,[light])],[(4,[]),(5,[dark])],[(3,[light]),(1,[]),(3,[dark])],
      [(0,[light]),(5,[dark]),(1,[light]),(5,[]),(2,[]),(0,[])],[(1,[light]),(2,[light]),(1,[])]]
  let mut windows := 0
  for edits in batches do
    let some rev := Path.patchGroups base edits | throw (IO.userError "a valid batch was rejected")
    let materialized := edits.foldl (fun original (i,g) => original.set i g) groups
    let some reference := Path.prepare materialized | throw (IO.userError "the reference batch failed to compile")
    unless Path.minimum rev.next == Path.minimum reference && rev.next.width == base.width &&
        rev.rebuilt ≤ edits.length*base.height do
      throw (IO.userError "a batch changed the path shape or the optimal loss")
    for a in [false,true] do
      for b in [false,true] do
        for c in [false,true] do
          for d in [false,true] do
            for lo in List.range (base.width+2) do
              for hi in List.range (base.width+2) do
                let first := (List.range base.width).find? fun i => lo ≤ i && i < hi &&
                  base.canonicalLetter a b (i+1) != reference.canonicalLetter c d (i+1)
                unless first == rev.firstDifference a b c d lo hi &&
                    rev.differenceVisits a b c d lo hi ≤ base.height do
                  throw (IO.userError s!"the first difference in [{lo}, {hi}) was incorrect")
                windows := windows+1
  unless (Path.patchGroups base [(0,[dark]),(base.width,[]),(1,[light])]).isNone do
    throw (IO.userError "a batch with an out-of-range ordinal succeeded")
  IO.println s!"{windows} patch windows matched the rebuilt reference, including overlapping writes, empty and clipped windows, and all endpoint contexts."

private def checkSharedPatch : IO Unit := do
  let span : Nat := 2^128
  let base := (CostPath.Program.edge zero).repeatBits (List.replicate 128 false)
  let light : Goal := ⟨0,1,true,1⟩
  let ordinal := span-4
  let some rev := Path.patchGroups base [(ordinal,[light]),(ordinal+1,[light])]
    | throw (IO.userError "a shared patch was rejected")
  let hit := Path.firstChangedBlock rev 0 span
  let clipped := Path.firstChangedBlock rev (ordinal+1) span
  let absent := Path.firstChangedBlock rev 0 ordinal
  let visits := rev.differenceVisits false false false false 0 span
  let prefixVisits := rev.differenceVisits false false false false 0 ordinal
  let time := span+2
  let origin : Int := -(span : Int)
  let marker : Point := (0,4*(origin+((ordinal+1 : Nat) : Int))+1)
  unless base.width == span && rev.rebuilt == 130 &&
      hit == some ordinal && clipped == some (ordinal+1) && absent.isNone &&
      visits == 129 && prefixVisits == 129 && Path.minimum rev.next == 0 &&
      Path.canonicalCellAt base origin time marker != Path.canonicalCellAt rev.next origin time marker do
    throw (IO.userError s!"the shared patch produced wrong readouts or visited too many nodes ({visits}, {prefixVisits})")
  IO.println s!"On 2^128 shared factors, two neighboring edits rebuilt {rev.rebuilt} nodes. The first-difference query visited {visits} nodes and the clipped unchanged-prefix query visited {prefixVisits}."

private def checkComposedPatches : IO Unit := do
  let span : Nat := 2^128
  let base := (CostPath.Program.edge zero).repeatBits (List.replicate 128 false)
  let light : Goal := ⟨0,1,true,1⟩
  let distant := span-4
  let some first := Path.patchGroups base [(1,[light]),(distant,[light])]
    | throw (IO.userError "the initial revision failed")
  let some second := Path.patchGroups first.next [(1,[]),(distant+1,[light])]
    | throw (IO.userError "the partial undo failed")
  let some third := Path.patchGroups second.next [(distant,[]),(distant+1,[])]
    | throw (IO.userError "the full undo failed")
  let combined := first.compose second
  let left := combined.compose third
  let right := first.compose (second.compose third)
  unless Path.firstChangedBlock first 0 span == some 1 &&
      Path.firstChangedBlock combined 0 span == some distant &&
      Path.firstChangedBlock combined (distant+1) span == some (distant+1) &&
      Path.firstChangedBlock left 0 span == none && Path.firstChangedBlock right 0 span == none &&
      left.differenceVisits false false false false 0 span == 1 &&
      combined.rebuilt+first.overlappingRebuilt second == first.rebuilt+second.rebuilt &&
      left.rebuilt == combined.rebuilt do
    throw (IO.userError "composing revisions lost a surviving write or retained a canceled witness difference")
  IO.println s!"Composed three revisions over 2^128 factors. A partial undo retained the two distant differences. The full undo had {left.rebuilt} edited occurrences in its trace and no witness difference after one visit."

private def checkSiblingPatches : IO Unit := do
  let groups := [[],[dark],[],[]]
  let light : Goal := ⟨0,1,true,2⟩
  let edits : List (List (Nat × List Goal)) :=
    [[],[(1,[light])],[(1,[])],[(2,[dark]),(1,[light])],[(2,[light]),(2,[dark])]]
  let some base := Path.prepare groups | throw (IO.userError "failed to compile the sibling test base")
  let mut cases := []
  for batch in edits do
    let some fork := Path.patchGroups base batch | throw (IO.userError "failed to make a sibling revision")
    let some reference := Path.prepare (CostPath.replay groups batch)
      | throw (IO.userError "failed to rebuild a sibling reference")
    cases := (fork,reference)::cases
  let mut checked := 0
  for (left,lref) in cases do
    for (right,rref) in cases do
      let (comparison,visits) := left.betweenWithVisits right
      let backward := comparison.reverse
      let swapped := right.between left
      let common := left.siblingOverlap right
      unless visits ≤ 1+2*common && comparison.rebuilt+common == left.rebuilt+right.rebuilt do
        throw (IO.userError "sibling construction did not reuse the disjoint subtraces")
      for (a,b) in [(false,false),(false,true),(true,false),(true,true)] do
        for (c,d) in [(false,false),(false,true),(true,false),(true,true)] do
          for lo in List.range 6 do
            for hi in List.range 6 do
              let direct := (List.range base.width).find? fun i => lo ≤ i && i < hi &&
                lref.canonicalLetter a b (i+1) != rref.canonicalLetter c d (i+1)
              unless comparison.firstDifference a b c d lo hi == direct &&
                  backward.firstDifference c d a b lo hi == direct &&
                  swapped.firstDifference c d a b lo hi == direct &&
                  comparison.differenceVisits a b c d lo hi ≤ base.height do
                throw (IO.userError "sibling or reverse comparison disagreed with the rebuilt reference")
              checked := checked+1
  IO.println s!"{checked} sibling windows matched rebuilt references in both directions across empty, disjoint, and overlapping batches."

private def checkLongSiblingPatches : IO Unit := do
  let span : Nat := 2^128
  let base := (CostPath.Program.edge zero).repeatBits (List.replicate 128 false)
  let light : Goal := ⟨0,1,true,1⟩
  let far := span-4
  let some left := Path.patchGroups base [(10,[light]),(20,[light])]
    | throw (IO.userError "failed to edit the left half")
  let some right := Path.patchGroups base [(far,[light]),(far+1,[light])]
    | throw (IO.userError "failed to edit the right half")
  let some empty := Path.patchGroups base [] | throw (IO.userError "failed to open an empty sibling")
  let (comparison,buildVisits) := left.betweenWithVisits right
  let (reverseOnly,reverseVisits) := left.betweenWithVisits empty
  let leftVisits := comparison.differenceVisits false false false false 0 span
  let rightVisits := comparison.differenceVisits false false false false (span/2) span
  let origin : Int := -(span : Int)
  let marker (i : Nat) : Point := (0,4*(origin+((i+1 : Nat) : Int))+1)
  let markersMatch := ([span,span+1,span+2,span+3] : List Nat).all fun t =>
    Path.canonicalCellAt left.next origin t (marker far) != Path.canonicalCellAt right.next origin t (marker far) &&
    Path.canonicalCellAt left.next origin t (marker (far-1)) == Path.canonicalCellAt right.next origin t (marker (far-1))
  unless buildVisits == 3 && reverseVisits == 1 && leftVisits == 129 && rightVisits == 129 &&
      left.siblingOverlap right == 1 && comparison.rebuilt+1 == left.rebuilt+right.rebuilt &&
      Path.firstChangedBlock comparison 0 span == some 10 &&
      Path.firstChangedBlock comparison (span/2) span == some far &&
      (Path.firstChangedBlock comparison 21 (span/2)).isNone &&
      Path.firstChangedBlock reverseOnly 0 span == some 10 && markersMatch do
    throw (IO.userError "the long sibling comparison failed address, work, or physical marker checks")
  IO.println s!"Across 2^128 factors, traces of {left.rebuilt} and {right.rebuilt} rebuilt nodes needed {buildVisits} construction visits and {rightVisits} query visits. The empty-sibling comparison took {reverseVisits} construction visit."

private def checkPropagatingPatch : IO Unit := do
  let span : Nat := 2^128
  let base := Path.Propagation.chain (List.replicate 128 false)
  let some rev := Path.patchGroups base [(0,Path.Propagation.force true)]
    | throw (IO.userError "the propagating patch was rejected")
  unless Path.minimum base == 0 && Path.minimum rev.next == 0 &&
      ([0,1,span/2,span-1,span] : List Nat).all (fun i =>
        Path.firstChangedBlock rev i (i+1) == some i) &&
      (Path.firstChangedBlock rev (span+1) (span+2)).isNone do
    throw (IO.userError "a first-group edit did not propagate through the equality chain as expected")
  IO.println s!"A first-group HighLife edit rebuilt {rev.rebuilt} nodes and changed sampled markers all the way to ordinal 2^128, with both optimal losses still zero."

def main : IO Unit := do
  checkPolarity
  checkTables
  checkSmallPhysical
  checkShared
  checkContexts
  checkLongContexts
  checkPatches
  checkSharedPatch
  checkComposedPatches
  checkSiblingPatches
  checkLongSiblingPatches
  checkPropagatingPatch
