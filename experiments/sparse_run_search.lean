import CVLab.SparseRunExpressions

open CVLab.SharedProgram
open CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns
open CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns.Inverse
open SparseInterval

namespace SparseRunExperiment

private def east : Mask := ⟨false,true,false,true⟩
private def west : Mask := ⟨false,false,true,true⟩
private def darkOnly : Mask := ⟨true,false,false,false⟩
private def noWest : Mask := ⟨true,true,false,false⟩

private def wide : List Probe :=
  [⟨1000000000001,4000000000000,east⟩,⟨0,0,darkOnly⟩,
   ⟨1,-4000000000000,east⟩,⟨0,-4000000000000,east⟩]

private def replayWide : Bool :=
  match Runs.Expressions.admit wide with
  | none => false
  | some expr =>
    let compiled := expr.bind (Runs.Expressions.samplePair
      ⟨1000000000001,4000000000000,east⟩ ⟨1,-4000000000000,east⟩)
    let output : Observation × Observation := compiled.eval Runs.Expressions.interpret .nil
    (Runs.Expressions.value expr).val.runs.length == 2 &&
      compiled.nodes == 4 && compiled.edges == 4 && output.1.2 && output.2.2

private def indexedWide : Bool :=
  match Runs.Expressions.admit wide with
  | none => false
  | some expr =>
    let first : Probe := ⟨1000000000001,4000000000000,east⟩
    let second : Probe := ⟨1,-4000000000000,east⟩
    let indexed := expr.bind (Runs.Expressions.indexedPair first second)
    let once := expr.bind (Runs.Expressions.indexedTimes first.row [0,1,2,first.time])
    let repeated : List Observation := once.eval Runs.Expressions.interpret .nil
    let fast : Observation × Observation := indexed.eval Runs.Expressions.interpret .nil
    let plain : Observation × Observation :=
      (expr.bind (Runs.Expressions.samplePair first second)).eval Runs.Expressions.interpret .nil
    fast == plain && fast.1.2 && fast.2.2 && repeated.length == 4 &&
      (repeated.getLast?.getD dark).2 &&
      indexed.instructionCost Runs.Expressions.indexBuilds == 1 &&
      indexed.instructionCost Runs.Expressions.rowLookups == 2 &&
      once.instructionCost Runs.Expressions.indexBuilds == 1 &&
      once.instructionCost Runs.Expressions.rowLookups == 1

private def striped (count : Nat) : Runs.LayoutIndex where
  entries := Array.ofFn (fun i : Fin count =>
    let row : Int := 3*((count : Int)-(i.val : Int))
    (row,row))
  descending := by
    intro i j _ _ apart
    simp only [Array.getElem_ofFn,Prod.fst,Prod.snd]
    omega
  live := by
    intro i _
    simp only [Array.getElem_ofFn,Prod.fst,Prod.snd,Int.le_refl]

#guard indexedWide
#guard (striped 0).lookup (-1) == none
#guard ((striped 0).searchRow (-1)).comparisons == 0
#guard ((striped 4096).searchRow 40000).comparisons == 13
#guard (striped 4096).lookup 12288 == some (12288,12288)
#guard (striped 4096).lookup 3 == some (3,3)
#guard (striped 4096).lookup 4 == none
#guard (striped 4096).lookup (-1) == none

#guard replayWide
#guard (Runs.solve []).isSome
#guard !(Runs.solve [⟨0,17,darkOnly⟩,⟨1000000000001,17,east⟩]).isSome
#guard !(Runs.solve [⟨1000000000003,0,east⟩,⟨1000000000004,0,west⟩,⟨1000000000005,0,noWest⟩]).isSome
#guard (Runs.solve [⟨0,-1,east⟩,⟨0,0,darkOnly⟩,⟨0,1,east⟩]).isSome

private def nextWord (word : Nat) : Nat := (1664525*word+1013904223) % 4294967296

private def makeProbe (word : Nat) : Probe :=
  let mask := word/15 % 16
  ⟨word%3,((word/3%5 : Nat) : Int)-2,
    ⟨mask.testBit 0,mask.testBit 1,mask.testBit 2,mask.testBit 3⟩⟩

def test (seed : Nat) : List Probe :=
  let a := nextWord seed
  let b := nextWord a
  let c := nextWord b
  [makeProbe a,makeProbe b,makeProbe c]

def results : List (List Probe × Option (Runs.Expressions.Expr [] .layout)) :=
  (List.range 192).map fun offset =>
    let probes := test (offset+1)
    (probes,Runs.Expressions.admit probes)

end SparseRunExperiment

def main : IO Unit := do
  for (probes,outcome) in SparseRunExperiment.results do
    match outcome with
    | none => IO.println "-"
    | some expr =>
      let layout := Runs.Expressions.value expr
      let fields := layout.val.runs.flatMap fun ends => [toString ends.1,toString ends.2]
      let reads : List Observation :=
        (expr.bind (Runs.Expressions.indexedWindow probes)).eval Runs.Expressions.interpret .nil
      let codes := reads.map fun pair => toString (2*pair.1.toNat+pair.2.toNat)
      IO.println (String.intercalate " " ("+"::fields ++ ["|"] ++ codes))
