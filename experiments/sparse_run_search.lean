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

private def test (seed : Nat) : List Probe :=
  let a := nextWord seed
  let b := nextWord a
  let c := nextWord b
  [makeProbe a,makeProbe b,makeProbe c]

def results : List (Option Runs.Plan) :=
  (List.range 192).map fun offset => Runs.solve (test (offset+1))

end SparseRunExperiment

def main : IO Unit := do
  for outcome in SparseRunExperiment.results do
    match outcome with
    | none => IO.println "-"
    | some plan =>
      let fields := plan.runs.flatMap fun ends => [toString ends.1,toString ends.2]
      IO.println (String.intercalate " " ("+"::fields))
