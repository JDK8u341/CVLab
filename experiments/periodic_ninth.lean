import CVLab.PeriodicNinthIndexed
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

private def checkIsolated (high : Bool) (width : Nat) : Bool :=
  let a : Int := -17
  let b := a+(width : Int)-1
  let last := 4*((width-19)/8)+1
  [0,1,5,9,13,17,21,(last-1),last,last+1,last+4,last+11].all fun t =>
    [a-1,a,a+3,a+(width/2 : Nat),b-3,b,b+1].all fun x =>
      readNinthIsolated high a b t x == readNinthLocal high (liveInterval a b) t x

private def checkHugeIsolated : Bool :=
  let t := 10^100+1
  let left : Int := -7
  let right : Int := (4*t : Nat)
  let x : Int := (2*t : Nat)
  (!readNinthIsolated false left right t x) &&
    readNinthIsolated false left right (t+4) x &&
    readNinthIsolated true left right t x &&
    readNinthIsolated true left right (t+4) x &&
    [false,true].all fun high =>
      let age := 2^180+6
      let b : Int := (2*2^180+18 : Nat)
      let skip := ninthTerminalSkip 0 b
      let point : Int := (2^180+8 : Nat)
      readNinthIsolated high 0 b age point ==
        readNinthLocal high (liveInterval skip (b-skip)) (age-skip) point &&
        !readNinthIsolated high 0 b (10^100) point

private def checkIndexed (width : Nat) : Bool :=
  let p := width+17
  let a : Int := 7-(p+1 : Nat)
  let row := SparseRow.ofZeros p [⟨6,by omega⟩,⟨width+7,by omega⟩,⟨width+13,by omega⟩]
  let seed (x : Int) := row.alive (residue p x)
  [false,true].all fun high =>
    [0,1,6,12,14,16,17,20,27,41].all fun t =>
      let program : FrontProgram p := ⟨row,13,t⟩
      let reference : Vector (Vector Bool 9) (width+2) :=
        match t with
        | 0 => Vector.replicate _ (Vector.replicate _ false)
        | n+1 => runColumnWindow (layerColumnStep high) (width+2) n
            (Vector.ofFn fun i => erodedLayers 9 false (rowErode seed (a-1-n+i.val)))
      (List.finRange (width+2)).all fun j =>
        let x := a-1+j.val
        program.ninth high x == reference[j.val][8]

private def checkHugeIndex : Bool :=
  let period : Nat := 2^200
  let full := SparseRow.full (period-1)
  let row := full.set ⟨0,by decide⟩ false
  let a : Int := -(period : Int)+1
  let b : Int := -1
  let x := (a+b)/2
  let t := 4*10^22+1
  let terminal := ninthTerminalSkip a b+27
  let uniform : FrontProgram (period-1) := ⟨full,-17,10^100⟩
  let both (high : Bool) (age : Nat) (site : Int) :=
    let program : FrontProgram (period-1) := ⟨row,-17,age⟩
    program.ninth high site
  (!both false t x) && both false (t+4) x && both true t x &&
    !uniform.ninth false x && uniform.ninth true x &&
    [false,true].all fun high =>
      both high terminal x == readNinthIsolated high a b terminal x &&
      !both high (10^100) x && !both high (10^100) 0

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
  unless [false,true].all (fun high => [1,18,19,45,61,72,94].all (checkIsolated high)) && checkHugeIsolated do
    throw (IO.userError "the ninth-line isolated reader disagreed with direct phase or terminal replay")
  IO.println "The isolated ninth-line reader matched direct replay and exercised parity and collision at large clocks."
  unless [1,17,33,34,52,65].all checkIndexed && checkHugeIndex do
    throw (IO.userError "the indexed ninth-line reader disagreed with the periodic seed")
  IO.println "The indexed reader matched 4,280 direct reads and exercised a period of 2^200."
