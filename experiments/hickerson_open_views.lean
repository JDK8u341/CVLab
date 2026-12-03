import CVLab.HickersonOpenView
import CVLab.TravelingReturnQueries

open CVLab CVLab.Hickerson CVLab.Hickerson.OpenGrammar

private def prefixPath : Path 0 30 :=
  ⟨[24,30],by simp only [adjacent]; decide,by decide⟩

private def finishPath : Path 36 11 :=
  ⟨[11],by simp only [adjacent]; decide,by decide⟩

private def branch (right : Bool) : Path 51 30 :=
  if right then ⟨[44,46,30],by simp only [adjacent]; decide,by decide⟩ else ⟨[32,38,30],by simp only [adjacent]; decide,by decide⟩

inductive Name : Endpoints → Type where
  | left : Name (21,30)
  | right : Name (21,30)

inductive Inner : Endpoints → Type where
  | left : Inner (51,30)
  | right : Inner (51,30)

private def replacement : ∀ {a b}, Name (a,b) → Form Inner a b
  | _,_,.left => .join (.single 21) (.slot .left) (by decide)
  | _,_,.right => .join (.single 21) (.slot .right) (by decide)

private def form : Form Name 21 30 :=
  .join (.slot .left) (.join (.slot .right) (.slot .left) (by decide)) (by decide)

private def bind (x y : Bool) : ∀ {a b}, Inner (a,b) → Path a b
  | _,_,.left => branch x
  | _,_,.right => branch y

private def cached (left right : View 51 30) : ∀ {a b}, Inner (a,b) → View a b
  | _,_,.left => left
  | _,_,.right => right

private def prepared (x y : Bool) :=
  @cached (View.ofPath (branch x)) (View.ofPath (branch y))

private def loopPath : Path 21 30 := (Path.single 21).join (branch false) (by decide)

private def closure (repeatView : View 21 30) : View 0 11 :=
  ((View.ofPath prefixPath).join repeatView (by decide)).join (View.ofPath finishPath) (by decide)

private def gridSites (origin : Point) (width height : Nat) : List Point :=
  (List.range height).flatMap fun (j : Nat) =>
    (List.range width).map fun (i : Nat) => add origin (i,j)

private def testForms : IO Unit := do
  let origin : Point := (-31,47)
  let sites := gridSites (add origin (-26,-3)) 52 170
  let compiled := form.substitute replacement
  for left in [false,true] do
    for right in [false,true] do
      let first : List Label := if left then [21,51,44,46,30] else [21,51,32,38,30]
      let middle : List Label := if right then [21,51,44,46,30] else [21,51,32,38,30]
      let source := prefixPath.word ++ first ++ middle ++ first ++ finishPath.word
      let direct := Std.HashSet.ofList (wordCells origin source)
      let view := closure (compiled.compile (prepared left right))
      unless compiled.emit (bind left right) [] == first ++ middle ++ first &&
          view.window origin sites == sites.map direct.contains do
        throw (IO.userError "compiled substitution differed from the independently named slot choices")
  IO.println s!"Two distinct slots, three references, four binding assignments and {4*sites.length} cell comparisons."

private def testContext : IO Unit := do
  let origin : Point := (-100,32)
  let neighbors := (([30] ++ loopPath.word) ++ [36,11] : List Label)
  let enclosing := sub origin (alphabet.stride 30)
  let sites := gridSites (add origin (-8,0)) 17 35
  let physical := finitePattern (wordCells enclosing neighbors)
  let localSource := OpenDynamics.surrounded origin (some 30) (some 36) 21 loopPath.tail
  let expected := (View.ofPath loopPath.phase).window (add origin (anchorShift 21)) sites
  unless sites.map (step life physical) == expected && sites.map (step life localSource) == expected do
    throw (IO.userError "contextual phase failed while both sides were supplied")
  let site : Point := (-1,5)
  unless step life (alphabet.render (0,0) [0]) site !=
      step life (OpenDynamics.surrounded (0,0) none (some 24) 0 []) site do
    throw (IO.userError "open-boundary counterexample disappeared")
  IO.println s!"Verified {sites.length} contextual updates and the isolated A0 counterexample."

private def reference (copies : Nat) : Config :=
  let front := finitePattern (wordCells (0,0) prefixPath.word)
  let loop := finitePattern (wordCells (0,0) loopPath.word)
  let rear := finitePattern (wordCells (0,0) finishPath.word)
  fun point =>
    let index := (point.2-17)/35
    if point.2 < 17 then front point
    else if index < (copies : Int) then shift (-1-index,17+35*index) loop point
    else shift (-1-(copies : Int),17+35*(copies : Int)) rear point

private def huge (depth : Nat) : IO Unit := do
  let copies : Nat := 2^depth
  let loopView := (View.ofPath loopPath).doublePower (by decide) depth
  let view := closure loopView
  let indices := [0,1,2,copies/2,copies-2,copies-1,copies,copies+1]
  let localProbes : List Point := [(-3,-1),(-1,0),(0,0),(1,1),(2,3),(-1,16),(0,34),(0,35)]
  let points := indices.flatMap fun (i : Nat) =>
    localProbes.map (add (-1-(i : Int),17+35*(i : Int)))
  unless loopView.extent == (-(copies : Int),35*(copies : Int)) &&
      view.extent == (-(copies : Int),26+35*(copies : Int)) &&
      view.window (0,0) points == points.map (reference copies) do
    throw (IO.userError "shared view disagrees with quotient/remainder coordinate reference")
  let origin : Point := (-10^40,10^40)
  let base := shift origin view.read
  let referenceBase := shift origin (reference copies)
  let travel := (10^75 : Int)
  for time in [-travel-2,-travel-1,-travel,travel,travel+1,travel+2] do
    let drift : Point := (-(time/3),0)
    let probes := points.map (fun p => add (add origin drift) p)
    let residual := (time%3).toNat
    let expected := probes.map (shift drift (evolve life residual referenceBase))
    unless TravelingReturnClock.readWindow life 3 (-1,0) time base probes == expected do
      throw (IO.userError "signed long-time read failed over shared parse")
  IO.println s!"{depth} doubling nodes describe {5*copies+5} panels. Verified {points.length} initial reads and {6*points.length} signed long-time reads without expanding the word."

def main : IO Unit := do
  testForms
  testContext
  huge 128
