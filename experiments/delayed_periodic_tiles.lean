import CVLab.DelayedPeriodicPlacement

open CVLab CVLab.DelayedBlocks
open CVLab.DelayedBlocks.LatePeriodic (Period)
open CVLab.DelayedBlocks.PeriodicTiles (width prepare compile Placed)

private def blank : Glyph := ⟨false,false⟩
private def lower : Glyph := ⟨true,false⟩
private def upper : Glyph := ⟨false,true⟩
private def joint : Glyph := ⟨true,true⟩

private def emptyWord : Period := ⟨#[blank],by decide⟩
private def pairedWord : Period := ⟨#[joint,blank,joint,blank,blank],by decide⟩

private def periods : List Period :=
  [emptyWord,⟨#[lower],by decide⟩,⟨#[upper],by decide⟩,⟨#[joint],by decide⟩,
    ⟨#[lower,upper],by decide⟩,⟨#[lower,upper,lower,upper],by decide⟩,
    ⟨#[blank,joint,upper],by decide⟩,⟨#[blank,blank,upper],by decide⟩,pairedWord]

private abbrev Cells := Std.HashSet Point

private def glyphAt (p : Period) (i : Int) : Glyph :=
  p.word[(i%(p.word.size : Int)).toNat]?.getD blank

private def refFrames (high : Bool) (time : Nat) : IO (Array Cells) := do
  #[blank,lower,upper,joint].mapM fun glyph => do
    let cells := sparsePlaneRun (rule high) glyph.cells time
    unless cells.all (fun p => -(width high : Int) ≤ p.1 && p.1 < (width high : Int)) do
      throw (IO.userError "the reference would need more neighboring source copies")
    pure (Std.HashSet.ofList cells)

/-- Use actual sparse evolution and absolute translations, with no atlas or moving cut. -/
private def refRead (high : Bool) (frames : Array Cells) (period : Period) (p : Point) : Bool :=
  let d : Int := width high
  let tile := p.1/d
  [tile-1,tile,tile+1].any fun i =>
    let glyph := glyphAt period i
    frames[glyph.below.toNat+2*glyph.above.toNat]!.contains (p.1-d*i,p.2)

/-- Expand one common interval of live cells from translated sparse orbits. -/
private def clip (high : Bool) (common : Nat) (frames : Array Cells) (period : Period)
    (origin : Point := (0,0)) : List Point := Id.run do
  let d : Int := width high
  let edge : Int := -(common : Int)
  let first := (edge-origin.1)/d-1
  let last := -origin.1/d+1
  let mut live := ∅
  for n in List.range (last-first+1).toNat do
    let slot := first+(n : Int)
    let g := glyphAt period slot
    for p in frames[g.below.toNat+2*g.above.toNat]! do
      let x := origin.1+d*slot+p.1
      if edge ≤ x && x < 0 then
        live := (live : Cells).insert (x,p.2+origin.2)
  return (live : Cells).toList.mergeSort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2))

private def checkReads (high : Bool) (atlas : Atlas high) (times : Array (Array Cells)) : IO Nat := do
  let mut checks := 0
  let d := width high
  for t in [:times.size] do
    let palette := compile high atlas t
    for program in periods do
      let view := palette.attach program
      let span := d*(program.word.size+2)
      for a in [:span] do
        for b in [:20] do
          let p : Point := ((a : Int)-(span : Int)+d,(b : Int)-8)
          unless view.read p == refRead high times[t]! program p do
            throw (IO.userError s!"sparse read disagreement for HighLife={high}, time {t}, point {p}")
          checks := checks+1
  return checks

private def checkPairs (high : Bool) (atlas : Atlas high) (times : Array (Array Cells)) : IO Unit := do
  let last := settles high
  let ages := [0,1,2,9,17,last-1,last,last+1]
  let programs := ages.flatMap fun t =>
    let palette := compile high atlas t
    periods.map fun p => (p,t,palette.attach p)
  let mut checks := 0
  let mut equal := 0
  for (p,s,a) in programs do
    for (q,t,b) in programs do
      let common := width high*p.word.size*q.word.size
      let expected := clip high common times[s]! p == clip high common times[t]! q
      unless a.compare b == expected do
        throw (IO.userError s!"sparse plane disagreement for HighLife={high}, times {s}, {t}")
      match a.difference b with
      | none =>
        unless expected do throw (IO.userError "missing a physical mismatch witness")
        equal := equal+1
      | some point =>
        if expected || refRead high times[s]! p point == refRead high times[t]! q point then
          throw (IO.userError s!"invalid physical mismatch witness at {point}")
      checks := checks+1
  IO.println s!"HighLife={high}: {checks} whole-plane comparisons and witness checks, {equal} equal."

private def checkHuge (high : Bool) (atlas : Atlas high) (times : Array (Array Cells)) : IO Unit := do
  let t : Nat := 10^100+17
  let canonical := settles high+(t-settles high)%2
  let late := prepare high atlas t pairedWord
  let early := prepare high atlas 0 pairedWord
  let empty := prepare high atlas 0 emptyWord
  unless late.compare empty == !high && early.compare empty == false do
    throw (IO.userError "expected Life-only erasure of joint glyphs")
  let moving := ⟨#[lower,blank,upper],by decide⟩
  let far := prepare high atlas t moving
  for i in [:width high*5] do
    for j in [:20] do
      let point : Point := (-(10^95)+(i : Int),(j : Int)-8)
      unless far.read point == refRead high times[canonical]! moving point do
        throw (IO.userError "huge clock and negative coordinate disagree with the sparse phase")

private def pulse (slots : Nat) : Period :=
  ⟨#[lower] ++ Array.replicate slots blank,by simp; omega⟩

private def placedCases (high : Bool) : List (Period × Nat × Point) :=
  let periodic := pulse (if high then 5 else 6)
  [(emptyWord,0,(0,0)),(emptyWord,2,(3,10^50)),(periodic,0,(-4,2)),
    (periodic,2,(84*10^80-4,2)),(periodic,1,(-4,2)),(periodic,2,(0,2)),
    (periodic,2,(-4,10^50)),(periodic,2,(-4,0)),(pairedWord,settles high,(-15,-3))]

private def checkPlacement (h k : Bool) : IO Unit := do
  let a := Atlas.build h
  let b := Atlas.build k
  let left ← (placedCases h).mapM fun (p,t,d) =>
    return (p, (⟨prepare h a t p,d⟩ : Placed h), ← refFrames h t)
  let right ← (placedCases k).mapM fun (p,t,d) =>
    return (p, (⟨prepare k b t p,d⟩ : Placed k), ← refFrames k t)
  let mut equal := 0
  for (p,u,frames) in left do
    for (q,v,other) in right do
      let common := Nat.lcm (width h*p.word.size) (width k*q.word.size)
      let expected := clip h common frames p u.origin == clip k common other q v.origin
      unless u.compare v == expected do
        throw (IO.userError s!"translated plane disagreement for rules {h}, {k}")
      match u.difference v with
      | none =>
        unless expected do throw (IO.userError "missing translated mismatch witness")
        equal := equal+1
      | some point =>
        if expected || refRead h frames p (sub point u.origin) == refRead k other q (sub point v.origin) then
          throw (IO.userError "invalid translated mismatch witness")
  let u : Placed h := ⟨prepare h a 0 (pulse (if h then 5 else 6)),(-4,2)⟩
  let v : Placed k := ⟨prepare k b 2 (pulse (if k then 5 else 6)),(84*10^80-4,2)⟩
  unless u.compare v && u.read (-4,0) do
    throw (IO.userError "the nonempty lower pulses should coincide on the physical 84-column period")
  IO.println s!"Translated HighLife={h}/{k}: {left.length*right.length} comparisons, {equal} equal."

def main : IO Unit := do
  for high in [false,true] do
    let atlas := Atlas.build high
    let times ← (List.range (settles high+2)).toArray.mapM (refFrames high)
    let count ← checkReads high atlas times
    IO.println s!"HighLife={high}: {count} signed point reads through the transient."
    checkPairs high atlas times
    checkHuge high atlas times
  IO.println "Verified mixed early/late comparisons and phase reads at times above 10^100."
  checkPlacement false false
  checkPlacement false true
  checkPlacement true true
