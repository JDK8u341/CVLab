import CVLab.PeriodicLifeBandSharedResidues

open CVLab CVLab.PeriodicColumns

private def seeds : List LifeBandSeed :=
  let repeated := (List.range 257).map fun i => ((29*i)%53 : Nat)-(31 : Int)
  [⟨true,[]⟩,⟨false,[-8,-8,12,0,-2,-17,12]⟩,⟨true,repeated.reverse⟩]

private def checkRanges (seed : LifeBandSeed) : Bool :=
  let index := LifeSharedResidueIndex.prepare 6 seed.edges
  index.residues.rankBlocks ≤ (6*seed.edges.length)/32+index.residues.splitCount &&
    (List.finRange 7).all fun bits =>
      let scale : LifeResidueScale 6 := .atBits bits.val (by omega)
      (List.range 11).all fun rCode =>
        let r := (rCode : Int)-5
        (List.range 9).all fun start =>
          let lo := (start : Int)-4
          (List.range 6).all fun width =>
            let hi := lo+width
            let result := index.readRange scale r lo hi
            let expected := seed.edges.countP (fun e =>
              decide (e%scale.modulus = r%scale.modulus ∧ lo ≤ e/scale.modulus ∧ e/scale.modulus ≤ hi))
            result.1 == (expected%2 == 1) && result.2 ≤ 2*(seed.edges.length.log2+1)+2*bits.val

private def checkPlane (seed : LifeBandSeed) : Bool :=
  let initial := SharedResidueLifeBandProgram.prepare 6 ⟨seed,0⟩
  let first : Int := -29
  let width := 80
  (List.range 24).all fun age =>
    let reference := runColumnWindow (uniformLocal false) width age
      (Vector.ofFn fun i => uniformBlockBand false (seed.read 0) (first-age+i.val))
    let program := initial.advance age
    let limit := if age/2 = 0 then seed.edges.length.log2+1 else seed.edges.length
    (List.finRange width).all fun i =>
      let y := first+i.val
      program.decode (-3,y) == reference[i.val] && (program.readBlock ((y+age)/4)).2 ≤ limit

private def selected : SharedResidueClock depth q → Option (Nat × Nat)
  | .ordinary _ => none
  | .strided _ scale _ plan _ => some (scale.bits,plan.rangeCalls)

set_option exponentiation.threshold 1024 in
private def checkHuge : Bool × Nat × List Nat :=
  let near := (List.range 32768).reverse.map fun (i : Nat) => (i : Int)-16384
  let far : Nat := 2^180
  let seed : LifeBandSeed := ⟨true,[0,-1,0]++near++near.map (·-(far : Int))⟩
  let initial := SharedResidueLifeBandProgram.prepare 9 ⟨seed,0⟩
  let sample : List Int := [-(far : Int)-16385,-(far : Int),-16384,-2,-1,0,1,17,16383,16384]
  let tests := [1,2,4,7,9].map fun bits =>
    let q := 2^bits*(2^256-1)+1
    let program := (initial.advance 7).advance (2*q-6)
    let peak := sample.foldl (fun known j => max known (program.readBlock j).2) 0
    let agrees := sample.all fun j => program.decode (7,4*j-program.age) == seed.read q j
    (selected program.clock == some (bits,1) && agrees && peak ≤ 34+2*bits,peak)
  let ordinary := initial.advance (2*(2^120))
  let two := initial.advance (2*(16*(2^120+3)+1))
  let stillCorrect := sample.all fun j =>
    (initial.readBlock j).1 == seed.read 0 j &&
      (ordinary.readBlock j).1 == seed.read (ordinary.age/2) j &&
      (two.readBlock j).1 == seed.read (two.age/2) j
  let blocks := initial.index.residues.rankBlocks
  let oldSlots := 9*seed.edges.length+initial.index.residues.splitCount
  (initial.index.regular.entries.size == 65539 && oldSlots == 590362 &&
    blocks ≤ (9*65539)/32+initial.index.residues.splitCount && 2*blocks < oldSlots/10 &&
    selected ordinary.clock == none && selected two.clock == some (4,2) &&
    tests.all Prod.fst && stillCorrect,blocks,tests.map Prod.snd)

private def testMark (n i : Nat) : Bool := i < n && ((73*i+i/7)%41 < 18 || i%32 == 31)

private def checkPacked (n : Nat) : Bool :=
  let mark := testMark n
  let table := PackedPrefixRanks.build mark n
  table.val.size == n/32+1 &&
    (List.range (n+1)).all fun i =>
      let expected := IntervalMarkCounts.count mark 0 i
      PackedPrefixRanks.rank table.val i == expected && PackedPrefixRanks.rankNibble table.val i == expected

private def checkWords : Bool :=
  let samples : List UInt32 := [0,1,0xffffffff,0x80000000,0x55555555,0xaaaaaaaa] ++
    ((List.range 128).map fun i => UInt32.ofNat ((i+1)*0x9e3779b1))
  samples.all fun word =>
    ParallelWordCount.popcount32 word == IntervalMarkCounts.count word.toNat.testBit 0 32 &&
      (List.finRange 32).all fun width =>
        ParallelWordCount.countLow word width == IntervalMarkCounts.count word.toNat.testBit 0 width.val

private def timeRanks (read : Nat → Nat) (n samples : Nat) : IO (Nat × Nat) := do
  let start ← IO.monoNanosNow
  let mut sum := 0
  for i in [0:samples] do
    sum := sum + read ((17+31249*i)%(n+1))
  return ((← IO.monoNanosNow)-start,sum)

private def compareRankTiming : IO Unit := do
  let n := 65539
  let samples := 200000
  let packed := (PackedPrefixRanks.build (testMark n) n).val
  let dense := (IntervalMarkCounts.build (testMark n) n).entries.toArray
  let (denseTime,denseSum) ← timeRanks (fun i => dense.getD i 0) n samples
  let (nibbleTime,nibbleSum) ← timeRanks (PackedPrefixRanks.rankNibble packed) n samples
  let (parallelTime,parallelSum) ← timeRanks (PackedPrefixRanks.rank packed) n samples
  unless denseSum == nibbleSum && denseSum == parallelSum do
    throw (IO.userError "rank timing checksums differed")
  IO.println s!"{samples} prefix lookups in this run: dense {denseTime/1000000} ms, packed lookup {nibbleTime/1000000} ms, packed parallel {parallelTime/1000000} ms."

def main (args : List String) : IO Unit := do
  unless checkWords do
    throw (IO.userError "a full or masked word count disagreed with direct bit counts")
  unless [0,1,31,32,33,63,64,65,97,1025].all checkPacked do
    throw (IO.userError "packed ranks disagreed at a word or endpoint boundary")
  unless seeds.all checkRanges do
    throw (IO.userError "a shared residue range disagreed with the direct count or exceeded its work bound")
  unless seeds.all checkPlane do
    throw (IO.userError "a shared residue snapshot disagreed with scalar replay")
  let (passed,blocks,work) := checkHuge
  unless passed do
    throw (IO.userError "large shared residue snapshots or prefix storage did not match their specifications")
  IO.println "12,474 range queries and 5,760 plane reads matched direct references."
  IO.println s!"One 65,539-endpoint ordering and {blocks} packed blocks replaced 590,362 dense prefix slots."
  IO.println s!"Peak coordinate comparisons plus packed rank lookups at the five large clocks: {work}."
  if args.contains "timing" then compareRankTiming
