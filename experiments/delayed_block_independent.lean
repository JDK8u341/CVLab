import CVLab.DelayedBlockIndependentPath
import CVLab.DelayedBlockLifeIndependent

open CVLab CVLab.DelayedBlocks CVLab.DelayedBlocks.Dense
open CVLab.DelayedBlocks.Dense.Named.IndependentEncoding
open CVLab.DelayedBlocks.Dense.Named

private def graphs : List ((n : Nat) × List (Fin n × Fin n)) :=
  [⟨0,[]⟩,⟨4,[]⟩,⟨5,[(0,1),(1,2),(2,0)]⟩,
   ⟨5,[(0,1),(2,0),(0,3),(4,0)]⟩,⟨4,[(1,1),(0,3),(3,0),(0,3)]⟩,
   ⟨5,[(0,1),(1,2),(2,3),(3,4),(4,0)]⟩]

private def showBits (bits : List Bool) : String :=
  String.mk (bits.map fun b => if b then '1' else '0')

private def blockSites (high : Bool) (rows : Nat) : List Point :=
  (List.range (dx high + 11)).flatMap fun x : Nat =>
    (List.range (rows * dy high + 12)).map fun y : Nat => ((x : Int)-5,(y : Int)-5)

private def lifeAuxiliary (i : Fin m) : Point := (0,(3*i.val : Nat)*12 + (2 : Int))

private def lifeGraphs : IO Unit := do
  let atlas := Atlas.build false
  for ⟨n,edges⟩ in graphs do
    let es := edges.toArray
    let reps := (List.finRange n).map fun i => outputSite false (LifeIndependent.address es i)
    let aux := (List.finRange es.size).map lifeAuxiliary
    let sites := blockSites false (3*(2*es.size+n))
    for candidate in List.range (2^n) do
      let bits := fun i : Fin n => candidate.testBit i.val
      match found : LifeIndependent.admit es bits with
      | none => IO.println "none"
      | some canonical =>
        let valid := (LifeIndependent.admit_exists es bits).mp ⟨canonical,found⟩
        IO.println (showBits (canonical.readWindow atlas 2 reps))
        for key in List.range (2^es.size) do
          if (List.finRange es.size).all (fun i => !key.testBit i.val || decide (LifeIndependent.Free es bits i)) then
            let p := LifeIndependent.program es bits (fun i => key.testBit i.val.val) valid
            IO.println (showBits (p.readWindow atlas 0 aux))
            for t in [0,2,25,1000000000000001] do
              IO.println (showBits (p.readWindow atlas t sites))
  let m := 64
  let es : LifeIndependent.Edges (2*m) := Array.ofFn fun j : Fin m =>
    (⟨2*j.val,by have := j.isLt; omega⟩,⟨2*j.val+1,by have := j.isLt; omega⟩)
  let off := fun _ : Fin (2*m) => false
  let valid : Independent es.toList off := fun _ _ => rfl
  let sites := (List.finRange m).map lifeAuxiliary
  let reps := (List.finRange (2*m)).map fun i => outputSite false (LifeIndependent.address es i)
  for side in [false,true] do
    let p := LifeIndependent.program es off (fun _ => side) valid
    IO.println (showBits (p.readWindow atlas 0 sites))
    IO.println (showBits (p.readWindow atlas 2 reps))

def main : IO Unit := do
  let atlas := Atlas.build true
  for ⟨n,edges⟩ in graphs do
    let reps := (List.finRange n).map fun i => outputSite true (address edges i)
    let sites := blockSites true (edges.length+n)
    for candidate in List.range (2^n) do
      match admitSelection edges (fun i => candidate.testBit i.val) with
      | none => IO.println "none"
      | some p =>
        IO.println (showBits (p.readWindow atlas 2 reps))
        for t in [0,2,23,39,1000000000000001] do
          IO.println (showBits (p.readWindow atlas t sites))
  for n in List.range 11 do
    let cache := Path.prepare n
    let reps := (List.finRange n).map fun i => outputSite true (address (Path.edges n) i)
    IO.println (Path.capacity n)
    IO.println (showBits ((Path.maximumProgram n).readWindow atlas 2 reps))
    for key in List.finRange (Path.capacity n) do
      let p := Path.unrank cache key
      IO.println s!"{(Path.rank cache p).val}:{showBits (p.readWindow atlas 2 reps)}"
  let n := 1000
  let cache := Path.prepare n
  let capacity := Path.capacity n
  let indices : List (Fin n) := [0,1,2,3,996,997,998,999]
  IO.println (Nat.log2 (capacity-1)+1)
  for k in [0,capacity-1] do
    if h : k < capacity then
      let p := Path.unrank cache ⟨k,h⟩
      if (Path.rank cache p).val ≠ k then
        throw (IO.userError "large path failed to round trip")
      let reps := indices.map fun i => outputSite true (address (Path.edges n) i)
      IO.println (showBits (p.readWindow atlas 2 reps))
    else
      throw (IO.userError "path has no code")
  lifeGraphs
