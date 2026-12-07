import CVLab.PeriodicLifeBandResidue

open CVLab CVLab.PeriodicColumns

private def testSeeds : List LifeBandSeed :=
  let exactMany := (List.range 193).map fun i => ((173*i)%97 : Nat) - (49 : Int)
  [⟨false,[]⟩,⟨true,[]⟩,⟨true,[0,-5,19,-5,7,-10,19]⟩,
    ⟨false,exactMany⟩,⟨true,exactMany.reverse⟩]

private def checkClocks (seed : LifeBandSeed) : Bool :=
  let initial := IndexedLifeBandProgram.prepare ⟨seed,0⟩
  (List.range 128).all fun age =>
    let program := initial.advance age
    let blockTime := age/2
    let expected := if blockTime = 0 then seed.edges.length.log2+1 else seed.edges.length
    (List.range 81).all fun i =>
      let j := (i : Int)-40
      let probe := program.clock.query program.seed program.endpoints j
      probe.1 == seed.read blockTime j && probe.2 ≤ expected &&
        program.decode (-18,4*j-age) == probe.1 && !program.decode (21,4*j-age+3)

private def checkScalar (seed : LifeBandSeed) : Bool :=
  let initial := IndexedLifeBandProgram.prepare ⟨seed,0⟩
  let parity := ResidueLifeBandProgram.prepare 1 ⟨seed,0⟩
  let first : Int := -22
  let width := 74
  (List.range 18).all fun age =>
    let input : Vector Bool (width+2*age) :=
      Vector.ofFn fun i => uniformBlockBand false (seed.read 0) (first-age+i.val)
    let reference := runColumnWindow (uniformLocal false) width age input
    let program := initial.advance age
    let strided := parity.advance age
    (List.finRange width).all fun i =>
      let y := first+i.val
      program.decode (0,y) == reference[i.val] && strided.decode (-1,y) == reference[i.val]

private def checkResidueClocks (seed : LifeBandSeed) (bits : Nat) : Bool :=
  let initial := ResidueLifeBandProgram.prepare bits ⟨seed,0⟩
  initial.residues.keys.entries.size == seed.edges.length &&
    (List.range 56).all fun q =>
      let program := initial.advance (2*q+1)
      let limit := if q = 0 then seed.edges.length.log2+1 else seed.edges.length
      (List.range 57).all fun i =>
        let j := (i : Int)-28
        let read := program.readBlock j
        read.1 == seed.read q j && read.2 ≤ limit

private def rangesUsed : LifeBandClock q → Option Nat
  | .initial | .scan _ => none
  | .indexed _ plan _ => some plan.rangeCalls

private def stridedRanges : LifeResidueClock modulus q → Option Nat
  | .ordinary _ => none
  | .strided _ _ plan _ => some plan.rangeCalls

private def maximumWork (program : IndexedLifeBandProgram) (rows : List Int) : Nat :=
  rows.foldl (fun peak j => max peak (program.clock.query program.seed program.endpoints j).2) 0

set_option exponentiation.threshold 1024 in
private def checkHuge : Bool × (Nat × Nat × Nat) :=
  let low := (List.range 32768).reverse.map fun (i : Nat) => (i : Int)-16384
  let far : Nat := 2^300
  let short : Nat := 2^128
  let seed : LifeBandSeed := ⟨true,[0,-1,0]++low++(low.map (·-(far : Int)))⟩
  let initial := IndexedLifeBandProgram.prepare ⟨seed,0⟩
  let one := initial.advance (2*(2^340))
  let two := (initial.advance (2*far)).advance (2*short+1)
  let fallback := initial.advance (2*(2^256-1))
  let rows : List Int := [-(far : Int)-16385,-(far : Int),-16384,-1,0,1,17,16383,16384]
  let agrees (program : IndexedLifeBandProgram) := rows.all fun j =>
    program.decode (3,4*j-program.age) == seed.read (program.age/2) j
  let workOne := maximumWork one rows
  let workTwo := maximumWork two rows
  let workFallback := maximumWork fallback rows
  (rangesUsed one.clock == some 1 && rangesUsed two.clock == some 2 &&
    rangesUsed fallback.clock == none && workOne ≤ 34 && workTwo ≤ 68 && workFallback == 65539 &&
    [initial,one,two,fallback].all agrees,
    (workOne,workTwo,workFallback))

set_option exponentiation.threshold 1024 in
private def checkHugeResidue : Bool × Nat × Nat :=
  let near := (List.range 32768).reverse.map fun (i : Nat) => (i : Int)-16384
  let far : Nat := 2^300
  let seed : LifeBandSeed := ⟨true,[0,-1,0]++near++near.map (·-(far : Int))⟩
  let initial := ResidueLifeBandProgram.prepare 1 ⟨seed,0⟩
  let wide := ResidueLifeBandProgram.prepare 300 ⟨seed,0⟩
  let twoClasses := (initial.advance 9).advance (2*(2^256-1)-8)
  let withHoles := initial.advance (2*(2*(2^128+7)+1)+1)
  let manyPossible := wide.advance (2*(far*(2^90-1)+1))
  let ordinary := initial.advance (2*(2^128))
  let rows : List Int := [-(far : Int)-16385,-(far : Int),-16384,-1,0,1,17,16383,16384]
  let check {bits : Nat} (program : ResidueLifeBandProgram bits) := rows.all fun j =>
    (program.readBlock j).1 == seed.read (program.age/2) j &&
      program.decode (4,4*j-program.age) == seed.read (program.age/2) j
  let peak {bits : Nat} (program : ResidueLifeBandProgram bits) :=
    rows.foldl (fun work j => max work (program.readBlock j).2) 0
  let twoWork := peak twoClasses
  let wideWork := peak manyPossible
  (stridedRanges twoClasses.clock == some 1 && stridedRanges withHoles.clock == some 2 &&
    stridedRanges manyPossible.clock == some 1 && stridedRanges ordinary.clock == none &&
    manyPossible.residues.keys.entries.size == 65539 && twoWork ≤ 34 && wideWork ≤ 34 &&
    [initial,twoClasses,withHoles,ordinary].all check && check manyPossible,twoWork,wideWork)

def main : IO Unit := do
  unless testSeeds.all checkClocks do
    throw (IO.userError "indexed block clocks disagreed with the endpoint formula or planned work")
  unless testSeeds.all checkScalar do
    throw (IO.userError "indexed endpoint queries disagreed with direct scalar Life replay")
  unless [0,1,2,5].all (fun bits => testSeeds.all (checkResidueClocks · bits)) do
    throw (IO.userError "a residue index disagreed with the endpoint formula or exceeded its work budget")
  let (passed,workOne,workTwo,workFallback) := checkHuge
  unless passed do
    throw (IO.userError "the large-index comparison, fallback, or nested-clock regression failed")
  let (residuePassed,workParity,workWide) := checkHugeResidue
  unless residuePassed do
    throw (IO.userError "the large residue index or its ordinary branch failed")
  IO.println "51,840 ordinary and 63,840 residue block queries matched the endpoint formula."
  IO.println "Both readers matched 6,660 plane queries against direct scalar replay."
  IO.println s!"Across 65,539 endpoints, the one-range and two-range clocks took at most {workOne} and {workTwo} comparisons."
  IO.println s!"Clock 2^256-1 used {workFallback} endpoint predicates in the ordinary reader and at most {workParity} key comparisons with parity indexing."
  IO.println s!"The 2^300-residue index stored 65,539 keys and took at most {workWide} key comparisons at its strided clock."
