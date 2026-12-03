import CVLab.HickersonPeriodicGrammar
import CVLab.HickersonOrbitIdentity
import CVLab.TravelingReturnQueries

open CVLab CVLab.Hickerson CVLab.Hickerson.OpenGrammar
open CVLab.TravelingFrameAlgebra (Frame)

private def front : Path 0 30 := ⟨[24,30],by simp only [adjacent]; decide,by decide⟩
private def rear : Path 36 11 := ⟨[11],by simp only [adjacent]; decide,by decide⟩
private def leftLoop : Path 21 30 := ⟨[51,32,38,30],by simp only [adjacent]; decide,by decide⟩
private def rightLoop : Path 21 30 := ⟨[51,44,46,30],by simp only [adjacent]; decide,by decide⟩

private def sealed (origin : Point) (middle : Tape 21 30) : Placement :=
  ⟨0,11,origin,.join (.join (.block front) middle (by decide)) (.block rear) (by decide)⟩

private def repeats (block : Path 21 30) (extra : Nat) : Tape 21 30 :=
  .repeated block (by decide) extra

private def loopLeftRight : Path 21 30 := leftLoop.join rightLoop (by decide)
private def loopRightLeft : Path 21 30 := rightLoop.join leftLoop (by decide)
private def leftTwice : Path 21 30 := leftLoop.join leftLoop (by decide)
private def leftThrice : Path 21 30 := leftLoop.join leftTwice (by decide)

private def wordTests : IO Unit := do
  let small := ([#[],#[false],#[true],#[false,true],#[true,true,false]] : List (Array Bool)).flatMap
    fun w => (List.range 3).map fun count => (⟨w,count⟩ : PeriodicWordCompare.Run Bool)
  let all := [] :: small.map (fun a => [a]) ++ small.flatMap (fun a => small.map fun b => [a,b])
  let mut equalities := 0
  for xs in all do
    let left := PeriodicWordCompare.unfoldRuns xs
    for ys in all do
      let same := left == PeriodicWordCompare.unfoldRuns ys
      unless PeriodicWordCompare.same xs ys == same do
        throw (IO.userError "period-overlap comparison disagreed with expanded Boolean word")
      if same then equalities := equalities+1
  IO.println s!"{all.length^2} bounded Boolean-word comparisons, {equalities} equalities."

private def types : List (Placement × List Label) :=
  let o : Point := (-14,23)
  [(sealed o (repeats leftLoop 2),front.word ++ leftLoop.word ++ leftLoop.word ++ leftLoop.word ++ rear.word),
   (sealed o (.block leftThrice),front.word ++ leftThrice.word ++ rear.word),
   (sealed o (repeats loopLeftRight 1),front.word ++ loopLeftRight.word ++ loopLeftRight.word ++ rear.word),
   (sealed o (repeats loopRightLeft 1),front.word ++ loopRightLeft.word ++ loopRightLeft.word ++ rear.word),
   (sealed (add o (3,-1)) (repeats leftLoop 2),front.word ++ leftLoop.word ++ leftLoop.word ++ leftLoop.word ++ rear.word)]

private def frames : List Frame := [⟨(0,0),0⟩,⟨(0,0),1⟩,⟨(0,0),2⟩,
  ⟨(3,0),9⟩,⟨(-3,1),-10⟩,⟨(3,-1),-1⟩,⟨(0,0),10^40+1⟩,⟨(0,0),-10^40-1⟩]

private def checkFrames : IO Unit := do
  let histories := types.flatMap (fun (place,word) => frames.map fun frame => (place,word,frame))
  let mut equalities := 0
  for (a,wa,s) in histories do
    for (b,wb,t) in histories do
      let some ah := wa.head? | throw (IO.userError "empty explicit reference")
      let some bh := wb.head? | throw (IO.userError "empty explicit reference")
      let expected := OrbitIdentity.sameOrbit a.origin b.origin ah bh wa.tail wb.tail s t
      unless a.sameFrame b s t == expected do
        throw (IO.userError "signed compressed equality disagreed with the expanded reference")
      if expected then equalities := equalities+1
  IO.println s!"{histories.length^2} signed compressed-orbit comparisons, {equalities} equalities."

private def windowChecks (n : Nat) : IO Unit := do
  let origin : Point := (-10^90,10^90)
  let flat := sealed origin (repeats leftLoop (6*n-1))
  let pairs := sealed origin (repeats leftTwice (3*n-1))
  let triples := sealed origin (repeats leftThrice (2*n-1))
  let split := sealed origin (.join (repeats leftLoop (3*n-1)) (repeats leftLoop (3*n-1)) (by decide))
  let tailChanged := sealed origin (.join (repeats leftLoop (6*n-3)) (.block loopRightLeft) (by decide))
  let tailOriginal := sealed origin (.join (repeats leftLoop (6*n-3)) (.block loopLeftRight) (by decide))
  let sameHeight := tailChanged.tape.view.extent == tailOriginal.tape.view.extent
  let profile (a b : Placement) :=
    PeriodicWordCompare.sweepWork (PeriodicWordCompare.layout 0 a.tape.runs)
      (PeriodicWordCompare.layout 0 b.tape.runs)
  let work := [profile flat pairs,profile flat triples,profile flat split]
  unless work == [(5,20),(5,25),(6,25)] do
    throw (IO.userError s!"unexpected periodic comparison work {work}")
  IO.println s!"Run-overlap visits and scheduled probes (pairs, triples, split): {work}."
  unless flat.same pairs && flat.same triples && flat.same split && sameHeight &&
      !tailChanged.same tailOriginal do
    throw (IO.userError "enormous regrouping or equal-extent counterexample failed")

  let headBits := finitePattern (wordCells (0,0) front.word)
  let loopBits := finitePattern (wordCells (0,0) leftLoop.word)
  let rearBits := finitePattern (wordCells (0,0) rear.word)
  let total := (6*n : Nat)
  let reference : Config := fun p =>
    if p.2 < 17 then headBits p
    else
      let k := (p.2-17)/35
      if k < (total : Int) then shift (-1-k,17+35*k) loopBits p
      else shift (-1-(total : Int),17+35*(total : Int)) rearBits p
  let indices := ([0,1,3*n-1,3*n,6*n-2,6*n-1,6*n] : List Nat)
  let offsets : List Point := [(-2,-1),(-1,0),(1,0),(0,14),(1,17),(1,34),(0,35)]
  let points := indices.flatMap fun (i : Nat) => offsets.map (add (-1-(i : Int),17+35*(i : Int)))
  let static := points.map (add origin)
  let depth := 128
  let old := (View.ofPath leftLoop).doublePower (by decide) depth
  let direct := (View.ofPath leftLoop).repeatBlocks (by decide) (2^depth-1)
  let lastLoop := (2^depth-1 : Nat)
  let boundary := add origin (-(lastLoop : Int),35*(lastLoop : Int))
  let bridgeSites := offsets.map (add boundary)
  unless old.extent == direct.extent && old.window origin bridgeSites == direct.window origin bridgeSites do
    throw (IO.userError "direct repetition changed the former shared doubling view")
  IO.println "One repetition node and 128 doubling nodes agree at the final copy."
  unless flat.sample static == points.map reference && triples.sample static == points.map reference do
    throw (IO.userError "direct quotient view disagreed at a distant repeat boundary")

  let time : Int := 10^110+9
  for z in [-time-2,-time-1,-time,time,time+1,time+2] do
    let cycle := z/3
    let d : Point := (-cycle,0)
    let sourceFrame : Frame := ⟨(0,0),z⟩
    let equivalent : Frame := ⟨(10^80,0),z+3*10^80⟩
    let queries := points.map (add (add origin d))
    let expected := queries.map (shift (add origin d) (evolve life (z%3).toNat reference))
    unless flat.sameFrame triples sourceFrame equivalent && (flat.atFrame sourceFrame).sample queries == expected &&
        (triples.atFrame equivalent).sample queries == expected do
      throw (IO.userError "large signed-frame equivalence or quotient read failed")
  IO.println s!"{total} repetitions in four equivalent descriptions; equal-extent tail swap distinguished."
  IO.println s!"{points.length} static probes and {6*points.length} signed probes per representation at |time|≈10^110."

def main : IO Unit := do
  wordTests
  checkFrames
  windowChecks (10^80+39)
