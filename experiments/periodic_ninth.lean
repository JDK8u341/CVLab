import CVLab.PeriodicNinthExpiry
import CVLab.GapRankSelection
import CVLab.PeriodicUniformLayer

open CVLab CVLab.PeriodicColumns

private def checkPiece (high : Bool) (width mask : Nat) : Bool :=
  let clock := ninthCutClock high 8
  let a : Int := -6
  let seed (x : Int) :=
    (x != a-1 && x != a+width) &&
      (x < a || a+width ≤ x || mask.testBit (x-a).toNat)
  let localSeed (x : Int) := (a-clock ≤ x && x < a+width+clock) && seed x
  (compileNinthPiece high (fun _ => true) a width).isNone &&
    match compileNinthPiece high localSeed a width with
    | none => false
    | some cut =>
      (List.range 8).all fun elapsed =>
        let t := clock-1+elapsed
        let expected := runColumnWindow (layerColumnStep high) width t
          (Vector.ofFn fun i => erodedLayers 9 false (rowErode seed (a-t+i.val)))
        let one := cut.advance elapsed
        let two := (cut.advance (elapsed/2)).advance (elapsed-elapsed/2)
        decide (one.columns = expected) && decide (two.columns = expected)

private def centeredSlab : GapLayerSlab := ⟨4,3,3,1,4,by decide⟩

private def directCentered (high : Bool) (a b : Nat) : Bool :=
  let left := (List.range 3).map fun i => (gapLaneWord 3 a).getD (2-i) false
  let right := (List.range 3).map fun i => (gapLaneWord 3 b).getD i false
  let seed := left ++ [false,false,false] ++ right
  let columns := Vector.ofFn (fun i : Fin 9 => erodedLayers 5 false (seed.getD i.val false))
  ((runColumnWindow (layerColumnStep high) 1 4 columns)[0])[4]

private def checkCentered (high : Bool) : Bool :=
  (List.range 2).all fun a =>
    (List.range 2).all fun b =>
      let block := gapSlabOrientedBlock high centeredSlab true 2 2 a b
      (List.range 16).all fun lane =>
        let left := 4*a+lane%4
        let right := 4*b+lane/4
        let expected := directCentered high left right
        expected == directCentered high right left && expected == block.getLsbD lane

private def checkRankMasks (memory : GapMemory) (width : Nat) : Bool :=
  let words := gapWords memory width
  (List.range (width+1)).all fun i =>
    let mask := gapRankMask memory width i
    (List.range (words.length+1)).all fun j =>
      mask.getLsbD j == (words.getD j []).getD i false

private def checkRanks (memory : GapMemory) (width : Nat) : Bool :=
  let words := gapWords memory width
  (List.range (words.length+2)).all fun rank =>
    let decoded := gapUnrank memory width rank
    decide (decoded = words[rank]?) &&
      (decoded.all fun word => decide (gapRank memory word = some rank))

private def checkLargeRank : Bool :=
  match gapUnrank .clear 4096 (2^2048) with
  | none => false
  | some word =>
    word.length == 4096 && gapWordCheck .clear word &&
      decide (gapRank .clear word = some (2^2048)) && (gapRank .clear [true,false,true]).isNone

private def checkExpiry (high : Bool) (width : Nat) : Bool :=
  let a : Int := -31
  let seed (x : Int) := x != a-1 && x != a+width
  let x := a+(width/2 : Nat)
  [135,10^100].all (fun age => !readNinthRun high seed width age x) &&
    [1,2,6,10,14,22].all (fun steps =>
      let direct := runColumnCone (layerColumnStep high) steps
        (Vector.ofFn fun i => erodedLayers 9 false (rowErode seed (x-steps+i.val)))
      readNinthRun high seed width (steps+1) x == direct[8])

private def checkUniform (high : Bool) : Bool :=
  let code := if high then 54 else 22
  let direct (t : Nat) :=
    iterate (fun (col : Vector Bool 11) => Vector.ofFn fun i =>
      let below := col[i.val-2]?.getD false && decide (2 ≤ i.val)
      let center := col[i.val-1]?.getD false && decide (1 ≤ i.val)
      elementaryLocal code below center col[i.val]) t (Vector.ofFn fun i => i.val == 0)
  let big := 10^100
  (List.range 42).all (fun t => (List.finRange 11).all fun d =>
      readUniformMoving high d.val t == (direct t)[d.val]) &&
    (List.finRange 11).all (fun d =>
      let period := 2^d.val
      let small := if d.val = 0 then 10 else 2*period
      readUniformMoving high d.val (big+small) == (direct (small+(big%period)))[d.val])

def main : IO Unit := do
  unless [false,true].all (fun high => [0,3,6,11].all (fun width => [0,719,2047].all (checkPiece high width))) do
    throw (IO.userError "the compiled ninth-line piece disagrees with direct replay")
  IO.println "192 ninth-line snapshots agreed with direct replay and nested advance across Life and HighLife."
  unless [false,true].all checkCentered do
    throw (IO.userError "the oriented block disagrees with direct or reflected replay")
  IO.println "128 oriented lanes agreed with direct and reflected replay."
  unless [.clear,.live,.oneDead,.twoDead].all (fun m => (List.range 10).all (checkRankMasks m)) do
    throw (IO.userError "the recursive rank masks disagreed with the reference word list")
  IO.println "Rank masks matched all four grammar states at widths zero through nine."
  unless [.clear,.live,.oneDead,.twoDead].all (fun m => (List.range 10).all (checkRanks m)) &&
      checkLargeRank do
    throw (IO.userError "the rank decoder disagreed with the grammar")
  IO.println "Rank encoding and decoding matched the reference at widths zero through nine and round-tripped rank 2^2048 at width 4096."
  unless [false,true].all (fun high => [1,2,5,11,20,29].all (checkExpiry high)) do
    throw (IO.userError "the ninth-line run reader disagreed with direct replay or the expiry bound")
  IO.println "Small-run ninth-line reads exercised bounded replay and bypassed replay at time 10^100."
  unless [false,true].all checkUniform do
    throw (IO.userError "the periodic uniform reader disagreed with direct elementary-rule replay")
  IO.println "Uniform moving reads through depth ten matched elementary rules 22 and 54 at small and large ages."
