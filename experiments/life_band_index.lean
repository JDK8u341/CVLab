import CVLab.PeriodicLifeBandIndex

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
  let first : Int := -22
  let width := 74
  (List.range 18).all fun age =>
    let input : Vector Bool (width+2*age) :=
      Vector.ofFn fun i => uniformBlockBand false (seed.read 0) (first-age+i.val)
    let reference := runColumnWindow (uniformLocal false) width age input
    let program := initial.advance age
    (List.finRange width).all fun i => program.decode (0,first+i.val) == reference[i.val]

private def rangesUsed : LifeBandClock q → Option Nat
  | .initial | .scan _ => none
  | .indexed _ plan _ => some plan.rangeCalls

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

def main : IO Unit := do
  unless testSeeds.all checkClocks do
    throw (IO.userError "indexed block clocks disagreed with the endpoint formula or planned work")
  unless testSeeds.all checkScalar do
    throw (IO.userError "indexed endpoint queries disagreed with direct scalar Life replay")
  let (passed,workOne,workTwo,workFallback) := checkHuge
  unless passed do
    throw (IO.userError "the large-index comparison, fallback, or nested-clock regression failed")
  IO.println "51,840 indexed block queries matched the endpoint formula, and 6,660 plane queries matched direct scalar replay."
  IO.println s!"Across 65,539 endpoints, the one-range and two-range clocks took at most {workOne} and {workTwo} comparisons."
  IO.println s!"A dense 256-bit mask used the {workFallback}-endpoint fallback."
