import CVLab.DelayedBlockObservationCore
import CVLab.DelayedBlockBookPrograms
import CVLab.DelayedBlockSeparatorObserved

open CVLab CVLab.DelayedBlocks CVLab.DelayedBlocks.Dense CVLab.DelayedBlocks.Dense.Named
open CVLab.DelayedBlocks.Dense.Named.SeparatorEncoding
open CVLab.NamedTreeCounts (Counted)

private def check (problem : Problem n) (atlas : Atlas high) (reads suffix : List Observation)
    (solve : (xs : List Observation) → Counted {p : Program problem high // p.Matches xs}) :
    IO (Nat × Nat) := do
  let core := HistoryCore.compress problem atlas reads
  let short := core ++ suffix
  let long := reads ++ suffix
  unless core.length ≤ 4*n+1 && problem.observationMasks atlas short == problem.observationMasks atlas long do
    throw (IO.userError "history bound or suffix replay failed")
  let lhs := solve short
  let rhs := solve long
  unless lhs.count == rhs.count do throw (IO.userError "history rewrite changed capacity")
  for key in List.range (lhs.count+1) do
    let a := (HistoryCore.lookup lhs key).map (fun p => p.values)
    let b := (HistoryCore.lookup rhs key).map (fun p => p.values)
    unless a == b do throw (IO.userError "history rewrite changed the physical ordinal")
  return (core.length,lhs.count)

private def repeated (x y : Observation) : List Observation :=
  List.replicate 1024 x ++ List.replicate 1024 y ++ List.replicate 2048 x

def main : IO Unit := do
  let e := Book.shape 2 2
  let es := edges e
  let high := Atlas.build true
  let life := Atlas.build false
  let up : Observation := ⟨1000000000000001,(0,36*4+2),true⟩
  let other : Observation := ⟨0,(0,36*(6+5)+10),true⟩
  let own : Observation := ⟨0,(0,36*(6+4)+10),true⟩
  let outside : Observation := ⟨1000000000000001,(-900,-900),true⟩
  let root : Observation := ⟨2,outputSite true (IndependentEncoding.address es.toList 0),true⟩
  let second : Observation := ⟨2,outputSite true (IndependentEncoding.address es.toList 1),false⟩
  let lp := LifeIndependent.embed es
  let hp := IndependentEncoding.embed es.toList
  let separated ← check lp life (repeated up other) [] (lifeObserved e life)
  let shared ← check lp life (repeated up other) [own] (lifeObserved e life)
  let together ← check hp high (repeated root second) [] (highObserved e high)
  let conflict ← check hp high (repeated root second) [{root with value := false}] (highObserved e high)
  let rejected ← check lp life ([outside] ++ repeated up other) [] (lifeObserved e life)
  let empty ← check hp high [] [] (highObserved e high)
  unless separated == (2,25) && shared == (2,0) && together.1 == 2 && together.2 > 0 &&
      conflict == (2,0) && rejected == (1,0) && empty.1 == 0 && empty.2 > 0 do
    throw (IO.userError "expected independent names, a joint conflict and immediate empty-site rejection")
  IO.println s!"4096 reads reduce to two under both rules; Life capacity {separated.2}, HighLife capacity {together.2}"
  IO.println "Both contradictory suffixes preserve the zero count; an impossible first read reduces 4097 reads to one"
