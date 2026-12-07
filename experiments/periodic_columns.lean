import CVLab.PeriodicEighthPiece
import CVLab.PeriodicTrailProgram
import CVLab.PeriodicFifthFacts
import CVLab.PeriodicFifthIndexed
import CVLab.PeriodicSixthPiece
import CVLab.PeriodicSeventhPiece

open CVLab CVLab.PeriodicColumns

def seed {p : Nat} (y : Int) (x : Fin (p+1)) : Bool :=
  (-8 ≤ y && y ≤ 8) && ((7*y+5*(x.val : Int)+y*y+1) % 11 < 5)

def checkBand (high : Bool) (p : Nat) (base : Int) (height time : Nat) : Bool :=
  let initial := crop (base-(time : Int)) (expandedHeight height time) (seed (p := p))
  let result := runBand (encoding high) height time initial
  let replayed := evolve (planarRule high) time (place (seed (p := p)))
  (List.finRange height).all fun j => (List.finRange (p+1)).all fun i =>
    result[j][i] == replayed (i.val,base+(j.val : Int))

def checks : List Bool :=
  [false,true].map fun high => [0,1,2,4,7].all fun p =>
    checkBand high p (-3) 6 3 && checkBand high p 1 3 2

#guard checks == [true,true]
#eval checks

private def checkFront (p mask : Nat) : Bool :=
  let bits (i : Fin (p+1)) := mask.testBit i.val
  let row := SparseRow.encode p bits
  let holes := (List.finRange (p+1)).filter fun i => !bits i
  let base : FrontProgram p := ⟨row,-2,0⟩
  (List.range 4).all fun t => [false,true].all fun high =>
    let program := (base.advance (t/2)).advance (t-t/2)
    let reference := evolve (planarRule high) t (rowSeed (-2) (fun x => bits (residue p x)))
    (List.range 8).all fun x =>
      let col : Int := (x : Int)-4
      trailingRow bits (fun _ => false) t col == reference (col,-1-(t : Int)) &&
        readPeriodicTrail holes t col == reference (col,-1-(t : Int)) &&
        readPeriodicTrail holes t col == reference (col,-3+(t : Int)) &&
        row.inner t col == reference (col,-(t : Int)) &&
        row.inner t col == reference (col,-4+(t : Int)) &&
        row.fourth t col == reference (col,1-(t : Int)) &&
        row.fourth t col == reference (col,-5+(t : Int)) &&
        (List.range (2*t+3)).all fun y =>
          let site : Point := (col,(y : Int)-3-t)
          program.read high site == reference site

private def checkTrailing : Bool :=
  (List.range 4).all fun p => (List.range (2^(p+1)-1)).all fun mask =>
    let bits (i : Fin (p+1)) := mask.testBit i.val
    let first := (p+1)/2
    let seed (x : Int) := bits (residue p (x+1))
    let saved (i : Fin (p+1)) := trailingRow bits seed first i.val
    (List.range 4).all fun delta => (List.finRange (p+1)).all fun i =>
      trailingRow bits seed (first+delta) i.val == leadingRow saved delta i.val

private def checkCyclic : Bool :=
  (List.range 5).all fun p => (List.range (2^(p+1))).all fun mask =>
    let bits (i : Fin (p+1)) := mask.testBit i.val
    let row := SparseRow.encode p bits
    (List.finRange (p+1)).all fun start => (List.range (3*(p+1)+1)).all fun w =>
      row.clearCyclic start w == (List.range w).all fun j => bits (translate p start j)

private def checkLargeFront : Bool :=
  let period := 2^80
  let alive := SparseRow.full (period-1)
  let last : Fin (period-1+1) := ⟨period-1,by decide⟩
  let dead := alive.set last false
  let restored := dead.set last true
  let x : Int := -(10^110 : Nat)
  let t : Nat := 10^100
  let old : FrontProgram (period-1) := ⟨alive,14,0⟩
  let edited : FrontProgram (period-1) := ⟨dead,14,0⟩
  (old.advance t).read false (x,14-(t : Int)) &&
    (old.advance t).read true (x,14+(t : Int)) &&
    !(edited.advance t).read true (x,14-(t : Int)) &&
    !(edited.advance t).read false (x,14+(t : Int)) &&
    !(edited.advance t).read true (x,13-(t : Int)) &&
    !(edited.advance t).read false (x,15+(t : Int)) &&
    !(dead.front 1 0) && dead.front 1 3 && restored.front t x && !(dead.front t x) &&
    ((edited.advance t).leadingWindow x 4).toList == [false,false,false,false]

private def checkLargeTrail : Bool :=
  let period := 2^80
  let holes : List (Fin (period-1+1)) := [⟨0,by decide⟩]
  let cycles := 10^22
  let time := 1+4*cycles
  let middle : Int := -((3*period : Nat) : Int)+((period/2 : Nat) : Int)
  let endpoint : Int := 2+(4*cycles : Nat)
  (trailingWindow holes time middle 3).toList == [true,true,true] &&
    (trailingWindow holes (time+1) middle 3).toList == [false,false,false] &&
    (trailingWindow holes (time+2) middle 3).toList == [true,true,true] &&
    (trailingWindow holes (time+3) middle 3).toList == [false,false,false] &&
    (trailingWindow holes (time+1) (endpoint-1) 3).toList == [false,true,false] &&
    !(readPeriodicTrail holes time (-(period : Int))) &&
    !(readPeriodicTrail holes (10^100) middle) &&
    readPeriodicTrail ([] : List (Fin (period-1+1))) (10^100+1) middle &&
    !(readPeriodicTrail ([] : List (Fin (period-1+1))) (10^100) middle)

private def checkTrailIndex (p mask : Nat) : Bool :=
  let holes := (List.finRange (p+1)).filter fun i => !mask.testBit i.val
  let indexed := SparseRow.ofZeros p holes
  (List.range 13).all fun t => (List.range (2*(p+1)+1)).all fun x =>
    let col : Int := (x : Int)-(p+1 : Nat)
    indexed.trail t col == readPeriodicTrail holes t col

private def checkLargeTrailIndex : Bool :=
  let period := 2^80
  let hole : Fin (period-1+1) := ⟨0,by decide⟩
  let middleHole : Fin (period-1+1) := ⟨period/2,by decide⟩
  let middle : Int := -(period : Int)+middleHole.val
  let full : FrontProgram (period-1) := ⟨SparseRow.full _,14,0⟩
  let left := { full with row := full.row.set hole false }
  let both := { left with row := left.row.set middleHole false }
  let restored := { both with row := both.row.set middleHole true }
  let age : Nat := 1+4*10^22
  let old := (left.advance (age/2)).advance (age-age/2)
  let newer := both.advance age
  let fixed := restored.advance age
  let lower : Point := (middle,15-(age : Int))
  let upper : Point := (middle,13+(age : Int))
  let late : Nat := 10^100+1
  let far : Point := (middle,15-(late : Int))
  old.read false lower && old.read true upper &&
    !(newer.read false lower) && !(newer.read true upper) &&
    fixed.read false lower && fixed.read true upper &&
    (old.trailingWindow (middle-1) 3).toList == [true,true,true] &&
    (newer.trailingWindow (middle-1) 3).toList == [false,false,false] &&
    (fixed.trailingWindow (middle-1) 3).toList == [true,true,true] &&
    (full.advance late).read true far && !((left.advance late).read true far)

private def checkLargeInner : Bool :=
  let period : Nat := 2^80
  let full : FrontProgram (period-1) := ⟨SparseRow.full _,14,0⟩
  let edited := { full with row := full.row.set ⟨0,by decide⟩ false }
  let cycles : Nat := 10^22
  let age := 1+4*cycles
  let middle : Int := -(period : Int)+((period/2 : Nat) : Int)
  let endpoint : Int := 2+(4*cycles : Nat)
  let phase (t : Nat) (x : Int) (expected : Bool) :=
    (edited.advance t).read false (x,16-(t : Int)) == expected &&
    (edited.advance t).read true (x,12+(t : Int)) == expected
  phase age middle true &&
    phase (age+1) middle false && phase (age+1) (endpoint-1) true &&
    phase (age+2) middle true && phase (age+2) (endpoint-1) false &&
    phase (age+3) middle false && phase (age+3) endpoint true &&
    phase (10^100+1) middle false && (full.advance (10^100+1)).read true (middle,16-(10^100+1))

private def checkLargeFourth : Bool :=
  let period : Nat := 2^80
  let full : FrontProgram (period-1) := ⟨SparseRow.full _,14,0⟩
  let edited := { full with row := full.row.set ⟨0,by decide⟩ false }
  let cycles : Nat := 10^22
  let age := 1+4*cycles
  let endpoint : Int := -(period : Int)+2+(4*cycles : Nat)
  let phase (t : Nat) (x : Int) (expected : Bool) :=
    (edited.advance t).read false (x,17-(t : Int)) == expected &&
    (edited.advance t).read true (x,11+(t : Int)) == expected
  phase age (endpoint-4) true && phase age endpoint false &&
    phase (age+1) endpoint true && phase (age+1) (endpoint-1) false &&
    phase (age+2) endpoint true && phase (age+2) (endpoint-1) true &&
    phase (age+3) endpoint false && phase (age+3) (endpoint-1) true &&
    phase (10^100+1) endpoint false &&
    !((full.advance (10^100+1)).read true (endpoint,17-(10^100+1)))

private def checkFifthPiece (width mask : Nat) : Bool :=
  let base : Int := -7
  let cells : Vector Bool width := Vector.ofFn fun i => mask.testBit i.val
  let row (x : Int) := if base ≤ x && x < base+width then mask.testBit (x-base).toNat
    else x ≤ base-3 || base+width+2 ≤ x
  [false,true].all fun high =>
    let rule := planarRule high
    (List.range 13).all fun t =>
      let read := runFifthPiece rule cells t
      (List.finRange width).all fun i =>
        decide (read[i.val] = fifthCone rule row t (base+i.val)) &&
          (readFifthPiece rule cells t i == read[i.val].fifth)

private def checkFifthExpiry : Bool :=
  let cells : Vector Bool 9 := Vector.ofFn fun i => i.val ≠ 3
  [false,true].all fun high =>
    let rule := planarRule high
    let atBound := runFifthPiece rule cells 25
    (List.finRange 9).all fun i =>
      !atBound[i.val].fifth && !readFifthPiece rule cells (10^100) i

private def checkFifthIndex (p mask : Nat) : Bool :=
  let bits (i : Fin (p+1)) := mask.testBit i.val
  let row := SparseRow.encode p bits
  let seed (x : Int) := bits (residue p x)
  [false,true].all fun high =>
    (List.range 12).all fun t =>
      (List.range (2*(p+1)+1)).all fun k =>
        let col : Int := (k : Int)-(p+1 : Nat)
        row.fifth high t col == (fifthCone (planarRule high) seed t col).fifth

private def checkHugeFifthIndex : Bool :=
  let period : Nat := 2^80
  let full := SparseRow.full (period-1)
  let single := full.set ⟨0,by decide⟩ false
  let split := single.set ⟨4,by decide⟩ false
  let zero : Int := -(period : Int)
  let far : Nat := 10^100
  [false,true].all (fun high =>
    split.fifth high 5 zero && !(single.fifth high 5 zero) &&
      !(split.fifth high 6 zero) &&
      !(split.fifth high 6 (zero-1)) && single.fifth high 6 (zero-1) &&
      !(split.fifth high far (zero-1))) &&
    !(full.fifth false far zero) && full.fifth false (far+2) zero && full.fifth true far zero

private def checkFifthMemory : Bool :=
  (List.range 41).all fun width => [false,true].all fun high =>
    let tail := fifthPortsSettled width-6
    let quiet : FifthRunProgram := ⟨-17,width,false,false⟩
    let reference := (quiet.afterExchange high tail).toArray
    [false,true].all fun l => [false,true].all fun r =>
      let candidate : FifthRunProgram := ⟨24,width,l,r⟩
      decide ((candidate.afterExchange high tail).toArray = reference)

private def checkWideFifth (width : Nat) : Bool :=
  let p := width+12
  let bits (i : Fin (p+1)) :=
    i.val < 3 || (4 ≤ i.val && i.val < 4+width) || (5+width ≤ i.val && i.val < 8+width)
  let row := SparseRow.encode p bits
  let seed (x : Int) := bits (residue p x)
  let start : Int := 4-(p+1 : Nat)
  [false,true].all fun high => (List.range 15).all fun t => (List.range width).all fun j =>
    let program : FrontProgram p := ⟨row,-11,t⟩
    let x := start+j
    let expected := (fifthCone (planarRule high) seed t x).fifth
    program.read high (x,program.origin-t+4) == expected &&
      program.read high (x,program.origin+t-4) == expected

private def checkHugeWideFifth : Bool :=
  let period : Nat := 2^200
  let row := (SparseRow.full (period-1)).set ⟨0,by decide⟩ false
  let cycles : Nat := 10^22
  let start : Int := -(period : Int)+2+4*(cycles : Int)
  let age := 1+4*cycles
  let left := start-5
  let middle := start+5
  let both (high : Bool) (t : Nat) (x : Int) (expected : Bool) :=
    let program : FrontProgram (period-1) := ⟨row,17,t⟩
    program.read high (x,17-(t : Int)+4) == expected &&
      program.read high (x,17+(t : Int)-4) == expected
  both false age left true && both true age left false &&
    both false age middle false && both true age middle true &&
    both false (age+1) left true && both true (age+1) (start-1) true &&
    both false (age+2) (start-1) false && both true (age+2) (start-1) true &&
    both false (age+3) (start-1) true && both true (age+3) (start+2) true

private def checkHugeFifthTerminal : Bool :=
  let period : Nat := 2^200
  let row := (SparseRow.full (period-1)).set ⟨0,by decide⟩ false
  let cycles := (period-20)/8
  let skipped := 4*(cycles-2)
  let start := -(period : Int)+1+(skipped : Int)
  let small := liveInterval start (start+38)
  [false,true].all fun high =>
    let late : FrontProgram (period-1) := ⟨row,23,10^100⟩
    !(late.read high (start,23-(10^100 : Int)+4)) &&
    !(late.read high (start,23+(10^100 : Int)-4)) &&
    (List.range 20).all fun k =>
      let localClock := k+9
      let program : FrontProgram (period-1) := ⟨row,23,skipped+localClock⟩
      (List.range 45).all fun j =>
        let x := start+(j : Int)-3
        let expected := (fifthCone (planarRule high) small localClock x).fifth
        program.read high (x,program.origin-program.time+4) == expected &&
          program.read high (x,program.origin+program.time-4) == expected

private def checkSixthPiece (width mask : Nat) : Bool :=
  let a : Int := -8
  let seed (x : Int) := (x ≠ a-1 && x ≠ a+width) &&
    (x < a || a+width ≤ x || mask.testBit (x-a).toNat)
  let trim (x : Int) := (a-10 ≤ x && x < a+width+10) && seed x
  [false,true].all fun high =>
    (List.range 9).all fun elapsed =>
      let cut := replaySixthPiece high trim a width elapsed
      (List.finRange width).all fun i =>
        decide (cut[i.val] = sixthCone (planarRule high) seed (10+elapsed) (a+i.val))

private def checkSeventhPiece (width mask : Nat) : Bool :=
  let a : Int := -8
  let seed (x : Int) := (x ≠ a-1 && x ≠ a+width) &&
    (x < a || a+width ≤ x || mask.testBit (x-a).toNat)
  [false,true].all fun high =>
    let clock := seventhHoleSettled high
    let trim (x : Int) := (a-clock ≤ x && x < a+width+clock) && seed x
    (compileSeventhPiece high (fun _ => true) a width).isNone &&
      match compileSeventhPiece high trim a width with
      | none => false
      | some piece =>
        (List.range 8).all fun elapsed =>
          let t := clock+elapsed
          let reference := runColumnWindow (SeventhColumn.next (planarRule high)) width t
            (Vector.ofFn fun i => ⟨⟨FifthColumn.seed (seed (a-t+i.val)),false⟩,false⟩)
          let direct := (piece.advance elapsed).columns
          let nested := ((piece.advance (elapsed/2)).advance (elapsed-elapsed/2)).columns
          decide (direct = reference) && decide (nested = reference)

private def checkSixthIndex (width : Nat) : Bool :=
  let p := width+17
  let a : Int := 7-(p+1 : Nat)
  let row := SparseRow.ofZeros p [⟨6,by omega⟩,⟨width+7,by omega⟩,⟨width+13,by omega⟩]
  let seed (x : Int) := row.alive (residue p x)
  [false,true].all fun high =>
    [5,8,9,10,11,12,13,18,24,32].all fun t =>
      let program : FrontProgram p := ⟨row,13,t⟩
      let reference := runColumnWindow (SixthColumn.next (planarRule high)) (width+2) t
        (Vector.ofFn fun i => ⟨FifthColumn.seed (seed (a-1-t+i.val)),false⟩)
      (List.finRange (width+2)).all fun j =>
        let x := a-1+j.val
        let expected := (reference.get j).sixth
        program.read high (x,13-(t : Int)+5) == expected &&
        program.read high (x,13+(t : Int)-5) == expected

private def checkHugeSixthIndex : Bool :=
  let period : Nat := 2^200
  let full := SparseRow.full (period-1)
  let row := full.set ⟨0,by decide⟩ false
  let initial : Int := -(period : Int)+1
  let n : Nat := 10^22
  let a := initial+1+4*(n : Int)
  let age := 4*n+1
  let both (row : SparseRow (period-1)) (high : Bool) (t : Nat) (x : Int) (expected : Bool) :=
    let p : FrontProgram (period-1) := ⟨row,-17,t⟩
    p.read high (x,p.origin-(t : Int)+5) == expected &&
      p.read high (x,p.origin+(t : Int)-5) == expected
  let trim := 4*((period-20)/8-2)
  let short := liveInterval (initial+trim) (initial+trim+38)
  let x := initial+(period : Int)/2
  let far : Nat := 10^100
  both row false age (a-6) true && both row true age a true &&
  both row false (age+1) (a-3) true && both row true (age+1) a false &&
  both row false (age+2) a false && both row true (age+2) (a-1) true &&
  both row false (age+3) (a-1) true && both row true (age+3) (a-2) true &&
  both full false (far+3) x true && both full true (far+2) x false &&
  [false,true].all fun high =>
    both row high far x false &&
    [9,12,16,21,29].all fun t => [-3,0,3].all fun (d : Int) =>
      both row high (trim+t) (x+d) ((sixthCone (planarRule high) short t (x+d)).sixth)

private def checkSeventhIndex (width : Nat) : Bool :=
  let p := width+17
  let a : Int := 7-(p+1 : Nat)
  let row := SparseRow.ofZeros p [⟨6,by omega⟩,⟨width+7,by omega⟩,⟨width+13,by omega⟩]
  let seed (x : Int) := row.alive (residue p x)
  [false,true].all fun high =>
    [6,9,10,11,12,13,14,15,16,22,31].all fun t =>
      let program : FrontProgram p := ⟨row,13,t⟩
      let reference := runColumnWindow (SeventhColumn.next (planarRule high)) (width+2) t
        (Vector.ofFn fun i => ⟨⟨FifthColumn.seed (seed (a-1-t+i.val)),false⟩,false⟩)
      (List.finRange (width+2)).all fun j =>
        let x := a-1+j.val
        let expected := (reference.get j).seventh
        program.read high (x,13-(t : Int)+6) == expected &&
        program.read high (x,13+(t : Int)-6) == expected

private def checkHugeSeventhIndex : Bool :=
  let period : Nat := 2^200
  let full := SparseRow.full (period-1)
  let row := full.set ⟨0,by decide⟩ false
  let initial : Int := -(period : Int)+1
  let n : Nat := 10^22
  let a := initial+1+4*(n : Int)
  let age := 4*n+1
  let both (row : SparseRow (period-1)) (high : Bool) (t : Nat) (x : Int) (expected : Bool) :=
    let p : FrontProgram (period-1) := ⟨row,-17,t⟩
    p.read high (x,p.origin-(t : Int)+6) == expected &&
      p.read high (x,p.origin+(t : Int)-6) == expected
  let trim := 4*((period-20)/8-3)
  let short := liveInterval (initial+trim) (initial+trim+46)
  let x := initial+(period : Int)/2
  let far : Nat := 10^100
  both row false age (a-5) true && both row true age a true &&
  both row false (age+1) (a-6) true && both row true (age+1) (a-2) true &&
  both row false (age+2) (a+2) true && both row true (age+2) (a+1) false &&
  both row false (age+3) a true && both row true (age+3) a false &&
  both full false (far+3) x true && both full true (far+2) x false &&
  [false,true].all fun high =>
    both row high far x false &&
    [13,15,17,20,25,34].all fun t => [-3,0,3].all fun (d : Int) =>
      both row high (trim+t) (x+d) ((seventhCone (planarRule high) short t (x+d)).seventh)

private def checkEighthPiece (width mask : Nat) : Bool :=
  let a : Int := -8
  let seed (x : Int) := (x ≠ a-1 && x ≠ a+width) &&
    (x < a || a+width ≤ x || mask.testBit (x-a).toNat)
  [false,true].all fun high =>
    let clock := eighthHoleSettled high
    let trim (x : Int) := (a-clock ≤ x && x < a+width+clock) && seed x
    (compileEighthPiece high (fun _ => true) a width).isNone &&
      match compileEighthPiece high trim a width with
      | none => false
      | some piece =>
        (List.range 8).all fun elapsed =>
          let t := clock+elapsed
          let reference := runColumnWindow (EighthColumn.next (planarRule high)) width t
            (Vector.ofFn fun i => ⟨⟨⟨FifthColumn.seed (seed (a-t+i.val)),false⟩,false⟩,false⟩)
          let direct := (piece.advance elapsed).columns
          let nested := ((piece.advance (elapsed/2)).advance (elapsed-elapsed/2)).columns
          decide (direct = reference) && decide (nested = reference)

private def checkEighthIndex (width : Nat) : Bool :=
  let p := width+17
  let a : Int := 7-(p+1 : Nat)
  let row := SparseRow.ofZeros p [⟨6,by omega⟩,⟨width+7,by omega⟩,⟨width+13,by omega⟩]
  let seed (x : Int) := row.alive (residue p x)
  [false,true].all fun high =>
    [7,10,11,12,14,15,16,17,22,31].all fun t =>
      let program : FrontProgram p := ⟨row,13,t⟩
      let reference := runColumnWindow (EighthColumn.next (planarRule high)) (width+2) t
        (Vector.ofFn fun i => ⟨⟨⟨FifthColumn.seed (seed (a-1-t+i.val)),false⟩,false⟩,false⟩)
      (List.finRange (width+2)).all fun j =>
        let x := a-1+j.val
        let expected := (reference.get j).eighth
        program.read high (x,13-(t : Int)+7) == expected &&
        program.read high (x,13+(t : Int)-7) == expected

private def checkHugeEighthIndex : Bool :=
  let period : Nat := 2^200
  let full := SparseRow.full (period-1)
  let row := full.set ⟨0,by decide⟩ false
  let initial : Int := -(period : Int)+1
  let n : Nat := 10^22
  let a := initial+1+4*(n : Int)
  let age := 4*n+1
  let both (row : SparseRow (period-1)) (high : Bool) (t : Nat) (x : Int) (expected : Bool) :=
    let p : FrontProgram (period-1) := ⟨row,-17,t⟩
    p.read high (x,p.origin-(t : Int)+7) == expected &&
      p.read high (x,p.origin+(t : Int)-7) == expected
  let trim := 4*((period-20)/8-3)
  let short := liveInterval (initial+trim) (initial+trim+46)
  let x := initial+(period : Int)/2
  let far : Nat := 10^100
  both row false age (a-5) true && both row true age a false &&
  both row false (age+1) (a-3) true && both row true (age+1) (a-1) true &&
  both row false (age+2) (a-3) true && both row true (age+2) (a-2) true &&
  both row false (age+3) (a+1) true && both row true (age+3) a false &&
  [false,true].all fun high =>
    both full high (far+3) x false && both row high far x false &&
    [13,15,17,20,25,34].all fun t => [-3,0,3].all fun (d : Int) =>
      both row high (trim+t) (x+d) ((eighthCone (planarRule high) short t (x+d)).eighth)

def main : IO Unit := do
  unless checkCyclic do
    throw (IO.userError "the sparse cyclic reads disagree with explicit scanning")
  unless (List.range 4).all (fun p => (List.range (2^(p+1))).all (checkFront p)) do
    throw (IO.userError "the accelerated front program disagrees with independent plane evolution")
  unless checkLargeFront do
    throw (IO.userError "large time, negative coordinate, or a persistent edit decoded incorrectly")
  unless checkTrailing do
    throw (IO.userError "the trailing-row snapshot disagrees with the two-row recurrence")
  unless checkLargeTrail do
    throw (IO.userError "sparse trail phases or their terminal states decoded incorrectly")
  unless (List.range 7).all (fun p => (List.range (2^(p+1))).all (checkTrailIndex p)) do
    throw (IO.userError "indexed and scanned nearest-hole reads disagree")
  unless checkLargeTrailIndex do
    throw (IO.userError "the indexed trail did not preserve a persistent edit or late query")
  unless checkLargeInner do
    throw (IO.userError "a third-line phase or read of a late indexed state was incorrect")
  unless checkLargeFourth do
    throw (IO.userError "a fourth-line phase or read of a late indexed state was incorrect")
  unless [1,2,4,9,11].all (fun width => [0,341,507,2047].all (checkFifthPiece width)) do
    throw (IO.userError "the fenced piece disagrees with the full fifth-line light cone")
  unless checkFifthExpiry do
    throw (IO.userError "the certified expiry disagrees with replay or the late-time query")
  unless (List.range 6).all (fun p => (List.range (2^(p+1))).all (checkFifthIndex p)) do
    throw (IO.userError "indexed fifth line disagrees with the uncropped light cone")
  unless checkHugeFifthIndex do
    throw (IO.userError "huge fifth-line indexed or uniform seed query disagrees")
  unless checkFifthMemory do
    throw (IO.userError "a fifth-line port still affected the synchronized vector")
  unless [19,20,26,27,35,51,64].all checkWideFifth do
    throw (IO.userError "wide-run phases disagree with the fifth-line light cone")
  unless checkHugeWideFifth do
    throw (IO.userError "the fifth-line wide-run reader missed a long-time phase")
  unless checkHugeFifthTerminal do
    throw (IO.userError "the fifth-line terminal reader disagrees with a direct short-run replay")
  unless [3,6,11].all (fun width => [0,719,2047].all (checkSixthPiece width)) do
    throw (IO.userError "the six-row piece disagrees with the original unbounded seed")
  unless [4,7,19,20,21,35,62].all checkSixthIndex do
    throw (IO.userError "the sixth-row indexed reader disagrees with its cone")
  unless checkHugeSixthIndex do
    throw (IO.userError "a huge-period sixth-row phase, collision, or uniform read disagrees")
  unless [0,3,6,11].all (fun width => [0,719,2047].all (checkSeventhPiece width)) do
    throw (IO.userError "the compiled seventh-row cut disagrees with direct window replay")
  unless [4,8,20,21,22,23,35,62].all checkSeventhIndex do
    throw (IO.userError "the seventh-row indexed reader disagrees with its cone")
  unless checkHugeSeventhIndex do
    throw (IO.userError "a huge-period seventh-row phase, collision, or uniform read disagrees")
  unless [0,3,6,11].all (fun width => [0,719,2047].all (checkEighthPiece width)) do
    throw (IO.userError "the compiled eighth-row cut disagrees with direct window replay")
  unless [4,11,28,29,30,31,44,62].all checkEighthIndex do
    throw (IO.userError "the eighth-row indexed reader disagrees with its cone")
  unless checkHugeEighthIndex do
    throw (IO.userError "a huge-period eighth-row phase, collision, or uniform read disagrees")
  IO.println "3696 cyclic interval reads agreed with direct scanning."
  IO.println "11520 plane cells matched, including the two leading rows, strict interiors, and exterior blanks in both rules."
  IO.println "1920 trailing-row reads matched full plane evolution. A further 352 reads matched erosion of a saved cyclic row after the leading row became dark."
  IO.println "3840 sparse trail reads matched both sides of the seed in Life and HighLife."
  IO.println "A 2^80 period and time 10^100 used the sparse front reader. A persistent single-cell edit changed both leading rows while the original snapshot and the restored row still read live."
  IO.println "The sparse trail reader decoded windows in all four phases of one run after 4*10^22 ticks, and its terminal state at time 10^100."
  IO.println "43290 indexed trail reads agreed with the sparse scan. At a 2^80 period, the same index served both sides of an edited, restored, and original snapshot."
  IO.println "3840 third-line reads matched full plane evolution. The same decoder answered both sides at all four phases after 4*10^22 ticks and at time 10^100+1."
  IO.println "3840 fourth-line reads matched full plane evolution. Both sides also matched the predicted endpoint phases after 4*10^22 ticks and the empty line at time 10^100+1."
  IO.println "2808 fenced-piece columns matched the five-row light cone, with both rules and infinite live seed segments beyond the two-hole guards."
  IO.println "A nine-cell piece was empty at the certified bound and decoded directly at time 10^100."
  IO.println "33840 indexed fifth-line queries matched the direct light cone. The same code decoded a fifth-generation pulse and a long-run expiry with period 2^80."
  IO.println "328 synchronization checks matched shifted runs for all four pulse assignments, two rules, and widths zero through forty."
  IO.println "14520 planar fifth-line reads matched clipped cones with external pulses. The main decoder read both sides in four phases after 4*10^22 ticks at period 2^200."
  IO.println "3600 planar reads around the terminal collision at period 2^200 matched direct clipped cones. Both rules returned empty on both sides at age 10^100."
  IO.println "1080 six-row piece columns matched the direct cone with the original exterior intact."
  IO.println "7280 sixth-row plane reads matched direct window replay. Period 2^200 exercised phases, terminal reduction, and expiry."
  IO.println "192 seventh-row snapshots matched direct replay for both single and nested advances. Invalid guards were rejected."
  IO.println "9284 seventh-row plane reads matched direct window replay. Period 2^200 exercised all four phases, terminal reduction, and expiry."
  IO.println "192 eighth-row snapshots matched single and nested advances. 10200 plane reads matched direct replay, with large-clock queries at period 2^200."
