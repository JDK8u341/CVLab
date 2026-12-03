import CVLab.HickersonWordReader
import CVLab.HickersonSignedWordReader
import CVLab.HickersonMarkedReader
import CVLab.HickersonRectangularCapacity
import CVLab.HickersonOpenReader

open CVLab CVLab.Hickerson

private abbrev Cells := Std.HashSet Point

-- Decode the archived table directly: bit zero is column -4, otherRows are
-- consecutive rows, and the panel exit code stores horizontal carry plus two.
private def physical (origin : Point) (word : List Label) : Cells := Id.run do
  let mut x := origin.1
  let mut y := origin.2
  let mut cells : Cells := {}
  for label in word do
    let data := (component label).panel
    for row in data.firstRow :: data.otherRows do
      for i in [:row.log2+1] do
        if row.testBit i then cells := cells.insert (x+(i : Int)-4,y)
      y := y+1
    x := x+(data.exitCode.val : Int)-2
  return cells

-- A bounded test oracle following only real outgoing edges. It is not a
-- strategy for reading any of the words from its physical configuration.
private def completed : Nat → Label → List (List Label)
  | 0,_ => []
  | fuel+1,label =>
    let c := component label
    if c.finish then [[label]] else
      c.followers.flatMap fun next => (completed fuel next).map (label :: ·)

private def shortWords : List (List Label) := ((List.finRange 63).filter (fun i => (component i).start)).flatMap (completed 7)

-- Establish the marker from the entire finite support before running the
-- information-limited reader. Its position is supplied to the reader.
private def checkMarker (origin : Point) (word : List Label) (cells : Cells) : IO Unit := do
  let sorted := cells.toList.mergeSort fun a b => a.2 < b.2 || (a.2 == b.2 && a.1 ≤ b.1)
  let some marker := sorted.head? | throw (IO.userError "legal word has no first live cell")
  let some head := word.head? | throw (IO.userError "expected a nonempty legal word")
  let offset : Point := if head == 14 then (-1,1) else if head == 4 || head == 10 then (2,0) else (1,0)
  let bits := (cells.contains (marker.1-2,marker.2+1),cells.contains (marker.1-1,marker.2+1))
  let expected := if head == 14 then (false,false) else if head == 4 || head == 10 then (true,true) else (false,true)
  let probes := [(marker.1-2,marker.2+1),(marker.1-1,marker.2+1)]
  let inferred := MarkedReader.identifyOffset marker cells.contains
  unless sub marker origin == offset && bits == expected && MarkedReader.offsetSites marker == probes &&
      inferred.map (sub marker) == some origin do
    throw (IO.userError s!"independently located first cell or two-probe anchor mismatch at {origin}, head {head}")
  let sites := MarkedReader.sites marker origin word
  let observed := Std.HashSet.ofList sites
  unless sites.length == 10*word.length+3 &&
      MarkedReader.read marker word.length cells.contains == some (origin,word) &&
      MarkedReader.read marker word.length (fun p => observed.contains p && cells.contains p) == some (origin,word) &&
      (MarkedReader.read marker (word.length-1) cells.contains).isNone do
    throw (IO.userError s!"marked reader, budget, or transcript replay at {origin}, word {word}")

private def checkWord (origin : Point) (word : List Label) (cells : Cells) : IO Unit := do
  let n := word.length
  let world := cells.contains
  let trace := WordReader.sites origin word
  let render := Hickerson.alphabet.render origin word
  unless trace.length == 10*n+1 && trace.all (fun p => world p == render p) do
    throw (IO.userError s!"incorrect sample list for {word} at {origin}")
  let observed := Std.HashSet.ofList trace
  unless WordReader.read origin n (fun p => observed.contains p && world p) == some word do
    throw (IO.userError "retaining only the reported oracle sites changed the recovered word")
  for limit in [n,n+1,n+9] do
    unless WordReader.read origin limit world == some word do
      throw (IO.userError s!"reader did not recover {word} at {origin} with fuel {limit}")
  for limit in [:n] do
    unless (WordReader.read origin limit world).isNone do
      throw (IO.userError s!"reader finished early on {word} at {origin} with fuel {limit}")

private def firstFive (origin : Point) (cells : Cells) :=
  Std.HashSet.ofList (cells.toList.filter fun p => origin.2 ≤ p.2 && p.2 < origin.2+5)

private def exceptionalPair (origin : Point) (words : List (List Label)) : IO Nat := do
  let aWords := words.filter fun w => w.head? == some 4
  let bWords := words.filter fun w => w.head? == some 10
  let p := add origin (-1,5)
  let some a := aWords.head? | throw (IO.userError "missing A2 example")
  let prefixCells := firstFive origin (physical origin a)
  for (words,on_) in [(aWords,false),(bWords,true)] do
    unless !words.isEmpty do throw (IO.userError "missing exceptional start")
    for w in words do
      let cells := physical origin w
      let head := firstFive origin cells
      unless head.size == prefixCells.size && head.toList.all prefixCells.contains && cells.contains p == on_ do
        throw (IO.userError s!"A2/B2 common five rows or distinguishing cell wrong for {w} at {origin}")
  return aWords.length+bWords.length

-- Sparse B3/S23 from the archived panels gives the physically observed
-- residual phase without calling render, act or the inverse query oracle.
private def lifeStep (seed : Cells) : Cells := Id.run do
  let mut counts : Std.HashMap Point Nat := {}
  for p in seed do
    for d in ([(-1,-1),(-1,0),(-1,1),(0,-1),(0,1),(1,-1),(1,0),(1,1)] : List Point) do
      let q := add p d
      counts := counts.insert q (counts.getD q 0+1)
  let mut cells : Cells := {}
  for (p,around) in counts do
    if around == 3 || (around == 2 && seed.contains p) then cells := cells.insert p
  return cells

private def archivalFrames (word : List Label) (origin : Point) : IO Nat := do
  let seed := physical origin word
  let one := lifeStep seed
  let phases := #[seed,one,lifeStep one]
  let huge : Int := 10^40
  let mut count := 0
  for cycles in ([-huge,-1,0,1,huge] : List Int) do
    for residue in [:3] do
      let offset := (3*cycles+4,-cycles-3)
      let frame : TravelingFrameAlgebra.Frame := ⟨offset,3*cycles+(residue : Int)⟩
      let moved := (offset.1-cycles,offset.2)
      let cloud := Std.HashSet.ofList (phases[residue]!.toList.map (fun p => add p moved))
      unless SignedWordReader.readAt origin frame word.length cloud.contains == some word &&
          (SignedWordReader.readAt origin frame (word.length-1) cloud.contains).isNone do
        throw (IO.userError s!"signed recovery or fuel boundary for {word}, frame {(frame.offset,frame.clock)}")
      count := count+1
  let witness := add origin (0,-1)
  let perturbed := seed.insert witness
  unless !seed.contains witness && perturbed.size == seed.size+1 &&
      !(WordReader.sites origin word).contains witness &&
      WordReader.read origin word.length perturbed.contains == some word do
    throw (IO.userError "extra live cell above the word unexpectedly changed its readout")
  return count

private def longWord : IO Unit := do
  let word := familyWord 128
  let origin : Point := (-10^18,10^18)
  let cells := physical origin word
  checkMarker origin word cells
  let marker := add origin (1,0)
  let sites := MarkedReader.sites marker origin word
  unless word.length == 773 && sites.length == 7733 do throw (IO.userError "unexpected long-word dimensions")
  IO.println s!"familyWord 128: recovered {word.length} labels from {cells.size} stored live coordinates; {sites.length} scheduled point reads ({(Std.HashSet.ofList sites).size} distinct sites)."

private def checkPrior (origin : Point) (word : List Label) (cells : Cells) : IO Unit := do
  let materialized := wordCells origin word
  let unique := Std.HashSet.ofList materialized
  unless materialized.length == cells.size && unique.size == cells.size &&
      cells.toList.all unique.contains do
    throw (IO.userError "panel support enumeration differs from the independent table reader")
  let corner := sub origin (5,3)
  unless MarkerSearch.readIn corner 9 7 word.length cells.contains == some (origin,word) &&
      MarkerSearch.readIn origin 1 1 word.length cells.contains == some (origin,word) &&
      (MarkerSearch.readIn corner 9 7 (word.length-1) cells.contains).isNone do
    throw (IO.userError s!"rectangular prior or fuel failed for {word} at {origin}")

private def horizontal : IO Unit := do
  let word : List Label := [0,24,7]
  let big : Int := 10^40
  let mut tested := 0
  for base in ([(0,0),(-20,-10),(-big,big)] : List Point) do
    for n in [:25] do
      let expected := if n ≤ 1 then 0 else if n == 2 then 1 else (n+4)/3
      let ordered := CellQueryPlan.policy (HorizontalSearch.search base 0 n)
      let spaced := CellQueryPlan.policy (HorizontalSearch.spacedPlan base n)
      let mut orderedWorst := 0
      let mut spacedWorst := 0
      for i in [:n] do
        let here := physical (add base (i,0)) word
        let far := physical (add base (5*i,0)) word
        let gap := (base.1+5*(i : Int)+1,base.2)
        let one := AdaptiveCellQueries.trace ordered here.contains ordered.start expected
        let five := AdaptiveCellQueries.trace spaced far.contains spaced.start (n-1)
        unless one.2 == some i && five.2 == some (some gap) do
          throw (IO.userError s!"misidentified one of {n} anchors, index {i}")
        orderedWorst := max orderedWorst one.1.length
        spacedWorst := max spacedWorst five.1.length
        tested := tested+1
      unless orderedWorst == expected && spacedWorst == n-1 do
        throw (IO.userError s!"incorrect worst-case query count for {n} anchors")
  let huge : Nat := 10^40+17
  let base : Point := (-big,big)
  let ordered := CellQueryPlan.policy (HorizontalSearch.search base 0 huge)
  let spaced := CellQueryPlan.policy (HorizontalSearch.spacedPlan base huge)
  let input := physical (add base (0,0)) word
  let one := AdaptiveCellQueries.trace ordered input.contains ordered.start ((huge+4)/3)
  let five := AdaptiveCellQueries.trace spaced input.contains spaced.start (huge-1)
  unless one.1.length == 2 && one.2 == some 0 && five.1.length == 1 &&
      five.2 == some (some (add base (1,0))) do
    throw (IO.userError "early trace of enormous prior changed")
  unless MarkerSearch.readIn base huge huge word.length input.contains == some (base,word) do
    throw (IO.userError "early cell search failed on huge two-dimensional prior")
  IO.println s!"{tested} small inputs per horizontal spacing, exact worst cases on intervals up to 24."
  IO.println s!"At {huge} anchors queried {one.1.length} adjacent / {five.1.length} spaced sites on the first input."
  IO.println "Early rectangular recovery succeeded with both dimensions greater than 10^40."

private def checkOpen (origin : Point) (head : Label) (tail : List Label) : IO Unit := do
  let word := head::tail
  let cells := physical origin word
  let first := (cells.toList.mergeSort fun a b => a.2 < b.2 || (a.2 == b.2 && a.1 ≤ b.1)).head?
  let some marker := first | throw (IO.userError "missing first cell of open fragment")
  let probes := OpenReader.sites marker origin head tail
  let sampled := Std.HashSet.ofList probes
  let enough := word.length
  unless probes.length == 17+11*enough &&
      OpenReader.read marker enough cells.contains == some (origin,word) &&
      OpenReader.read marker enough (fun p => sampled.contains p && cells.contains p) == some (origin,word) &&
      (OpenReader.read marker (enough-1) cells.contains).isNone do
    throw (IO.userError s!"open reader failed at {origin}, word {word}")

private def openExperiments : IO Unit := do
  let mut words := (List.finRange 63).map fun a => (a,[])
  let mut total := 0
  let mut counts := []
  for _ in [:7] do
    counts := words.length :: counts
    for (head,tail) in words do
      checkOpen (-17,36) head tail
      total := total+1
    words := words.flatMap fun (head,tail) =>
      (followers (tail.getLastD head)).map fun next => (head,tail ++ [next])
  unless counts.reverse == [63,132,246,474,897,1692,3201] && total == 6705 do
    throw (IO.userError "unexpected open language cardinalities")
  for (head,tail) in ([(4,[]),(10,[]),(10,[29]),(14,[55]),(51,[44,46,30])] : List (Label × List Label)) do
    checkOpen (-10^50,10^50) head tail
  IO.println s!"{total} open words recovered across all seven lengths, with exact fuel, insufficient fuel and masked replay; 5 additional enormous anchors."

def main : IO Unit := do
  let words := shortWords
  unless words.length == 207 && words.eraseDups.length == 207 do throw (IO.userError "short legal language count")
  let huge : Int := 10^35
  let origins : List Point := [(0,0),(-17,-9),(31,-47),(-huge,huge)]
  let mut frames := 0
  for (w,size) in [(([0,24,7] : List Label),25),([12,54,13],88)] do
    unless words.contains w do throw (IO.userError "missing archival word")
    for origin in origins do
      let cells := physical origin w
      unless cells.size == size do throw (IO.userError "archival word has wrong population")
      checkWord origin w cells
    frames := frames+(← archivalFrames w (-17,-9))
  let mut exceptional := 0
  for origin in origins do
    exceptional := exceptional+(← exceptionalPair origin words)
    for w in words do
      let cells := physical origin w
      checkWord origin w cells
      checkMarker origin w cells
      checkPrior origin w cells
  let counts := (List.range 8).map fun k => (words.filter fun (w : List Label) => w.length == k).length
  IO.println s!"{words.length} legal words, counts by exact length 0..7 are {counts}"
  IO.println s!"All decoded at {origins.length} known anchors with exact and extra fuel; every shorter budget exhausted. Replay succeeded using only the reported 10n+1 sites."
  IO.println s!"Original 25- and 88-cell ships recovered; {exceptional} translated A2/B2 words agree on the complete first five rows and split at local (-1,5)."
  IO.println s!"{frames} signed archival frames decoded at all residues. Adding one unseen live cell above each source changed its whole plane and preserved its word readout."
  IO.println s!"All {words.length*origins.length} independent first-live-cell markers gave the correct two-probe anchor and word; replay used only the reported 10n+3 sites."
  longWord
  IO.println "828 placements matched independent panel supports and rectangular-prior recovery, including singleton origin priors."
  horizontal
  openExperiments
