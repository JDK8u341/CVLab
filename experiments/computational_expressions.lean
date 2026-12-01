import CVLab.ComputationalGliders
import CVLab.ComputationalIntervals

open CVLab
open CVLab.SharedProgram
open CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns.Inverse

namespace Gliders

open ComputationalGliders

private def patch : Tile := ⟨-1,1,-1,1⟩

private def huge : Tile := ⟨-1000000000,1000000000,-1000000000,1000000000⟩

private def future (tile : Tile) (enabled : Bool) (first second : Nat) : Expr [] .state :=
  advance (advance (make tile enabled) first) second

private def farSamples : Expr [] .samples :=
  (future huge true 1000000000000 4).bind
    (samplePair (250000000002,250000000001) (250000000001,250000000001))

private def fusedSamples : Expr [] .samples :=
  (advance (make huge true) 1000000000004).bind
    (samplePair (250000000002,250000000001) (250000000001,250000000001))

#guard (show List Bool from farSamples.eval interpret .nil) == [true,false]
#guard (show List Bool from fusedSamples.eval interpret .nil) == [true,false]
#guard (farSamples.nodes,farSamples.edges) == (8,8)
#guard (fusedSamples.nodes,fusedSamples.edges) == (7,7)

private def window : List Point :=
  (List.range 32).flatMap fun (x : Nat) =>
    (List.range 26).map fun (y : Nat) => ((x : Int)-12,(y : Int)-7)

def rows : List (List Bool) :=
  (List.range 17).map fun time =>
    let expr := future patch true (time/2) (time-time/2)
    (expr.eval interpret .nil).prepare.readWindow window

end Gliders

namespace Intervals

open CausalColumnSeam.ExteriorCut.BlankWestRuns
open SparseInterval

private def east : Mask := ⟨false,true,false,true⟩
private def west : Mask := ⟨false,false,true,true⟩
private def noWest : Mask := ⟨true,true,false,false⟩
private def all : Mask := ⟨true,true,true,true⟩

private def clash (base : Nat) : List Probe :=
  [⟨base+3,0,east⟩,⟨base+4,0,west⟩,⟨base+5,0,noWest⟩]

private def pairwise (a b c : Probe) : Bool :=
  [[a,b],[a,c],[b,c]].all fun probes => (Expressions.admit probes).isSome

#guard !(Expressions.admit (clash 0)).isSome
#guard !(Expressions.admit (clash 1000000000000)).isSome
#guard pairwise ⟨1000000000003,0,east⟩ ⟨1000000000004,0,west⟩ ⟨1000000000005,0,noWest⟩

private def separated : List Probe :=
  [⟨0,-1000000000000,east⟩,⟨1000000000001,0,east⟩,⟨0,1000000000000,east⟩]

#guard (Expressions.admit separated).isSome
#guard (Expressions.admit []).isSome
#guard !(Expressions.admit [⟨0,0,⟨false,false,false,false⟩⟩]).isSome

private def replayPair : Bool :=
  match Expressions.admit separated with
  | none => false
  | some expr =>
    let probes := Expressions.samplePair ⟨0,-1000000000000,all⟩ ⟨1000000000001,0,all⟩
    let compiled := expr.bind probes
    let result := compiled.eval Expressions.interpret .nil
    compiled.nodes == 4 && compiled.edges == 4 && result.1.2 && result.2.2

#guard replayPair

def rows : List (List Bool) :=
  (List.range 10).map fun time =>
    (List.range 25).flatMap fun (idx : Nat) =>
      let row : Int := (idx : Int)-11
      let expr := (Expressions.encode (-6,9)).bind
        (Expressions.samplePair ⟨time,row,all⟩ ⟨time,row,all⟩)
      let observed := (expr.eval Expressions.interpret .nil).1
      [observed.1,observed.2]

private def nextWord (word : Nat) : Nat := (1664525*word+1013904223) % 4294967296

private def makeProbe (word : Nat) : Probe :=
  let mask := word/20 % 16
  ⟨word%4,((word/4%5 : Nat) : Int)-2,
    ⟨mask.testBit 0,mask.testBit 1,mask.testBit 2,mask.testBit 3⟩⟩

def searchResults : List Bool :=
  (List.range 96).map fun seed =>
    let a := nextWord (seed+1)
    let b := nextWord a
    let c := nextWord b
    (Expressions.admit [makeProbe a,makeProbe b,makeProbe c]).isSome

end Intervals

def main : IO Unit := do
  for row in Gliders.rows ++ Intervals.rows ++ [Intervals.searchResults] do
    IO.println (String.mk (row.map (fun bit => if bit then '1' else '0')))
