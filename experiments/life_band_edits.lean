import CVLab.PeriodicLifeBandEdits

open CVLab CVLab.PeriodicColumns
open CVLab.PersistentEndpointParity.Compressed (Index)

private def applyEdits (program : EditedLifeBandProgram depth width) (edits : List Int) :
    Option (EditedLifeBandProgram depth width) :=
  edits.foldlM (fun current e => do
    let (next,work) ← current.tryToggle e
    if work == (depth+1)*(width+2) then some next else none) program

private def source (program : EditedLifeBandProgram depth width) (edits : List Int) : LifeBandSeed :=
  program.base.seed.merge ⟨false,edits⟩

private def checkBranch (program : EditedLifeBandProgram 5 10) (known : LifeBandSeed) : Bool :=
  (List.range 64).all fun age =>
    let view := (program.advance (age/2)).advance (age-age/2)
    let direct : LifeBandProgram := ⟨known,age⟩
    (List.range 79).all fun i =>
      let y := (i : Int)-40
      view.decode (-7,y) == direct.decode (13,y)

private def checkReplay (program : EditedLifeBandProgram 5 10) (known : LifeBandSeed) : Bool :=
  let width := 75
  let first : Int := -32
  (List.range 18).all fun age =>
    let input : Vector Bool (width+2*age) :=
      Vector.ofFn fun i => uniformBlockBand false (known.read 0) (first-age+i.val)
    let reference := runColumnWindow (uniformLocal false) width age input
    let view := program.advance age
    (List.finRange width).all fun i => view.decode (4,first+i.val) == reference[i.val]

private def checkSmall : Option Bool := do
  let keys := ((List.range 257).map fun i => ((29*i)%53 : Nat)-(31 : Int)).reverse
  let initial := EditedLifeBandProgram.prepare 5 10 ⟨⟨true,2048::keys⟩,0⟩
  let common := [-1024,-2,0,14,14,1023]
  let left := [-9,0,3,6]
  let right := [1,1,3,-10]
  let trunk ← applyEdits initial common
  let a ← applyEdits trunk left
  let b ← applyEdits trunk right
  let undone ← applyEdits a left.reverse
  return ((initial.tryToggle (-1025)).isNone && (initial.tryToggle 1024).isNone &&
    [(initial,[]),(trunk,common),(a,common++left),(b,common++right),(undone,common)].all
      (fun (snapshot,edits) => checkBranch snapshot (source initial edits)) &&
    checkReplay a (source initial (common++left)) && checkReplay b (source initial (common++right)))

private def mode : SharedResidueClock depth q → Nat
  | .ordinary .initial => 0
  | .ordinary (.scan _) => 1
  | .ordinary (.indexed _ _ _) => 2
  | .strided _ scale _ _ _ => 3+scale.bits

set_option exponentiation.threshold 1024 in
private def checkHuge : Option Bool := do
  let near := (List.range 32768).reverse.map fun (i : Nat) => (i : Int)-16384
  let far : Int := (2^180 : Nat)
  let width := 190
  let limit : Int := (2^width : Nat)
  let initial := EditedLifeBandProgram.prepare 9 width ⟨⟨true,[0,-1,0]++near++near.map (·-far)⟩,0⟩
  let common := [-limit,-far-17,0,99,limit-1]
  let left := [0,-1,99]
  let right := [-far,-far,16384,limit-1]
  let trunk ← applyEdits initial common
  let a ← applyEdits trunk left
  let b ← applyEdits trunk right
  let clocks := [(0,0),(2^260,2),(2^256-1,4),(2^9*(2^300-1)+1,12),(2^148-2,1)]
  let points := [-limit,-far-17,-far,-1,0,1,16384,limit-1]
  let branches := [(initial,[]),(trunk,common),(a,common++left),(b,common++right)]
  return ((initial.tryToggle limit).isNone && a.base.index.regular.entries.size == 65539 &&
    branches.all (fun (program,edits) => clocks.all fun (q,system) =>
      let view := program.advance (2*q+1)
      let direct := source initial edits
      mode view.base.clock == system && points.all fun j =>
        view.decode (-4,4*j-view.base.age+2) == direct.read q j))

private def checkCompressed : Bool :=
  let edits := [0,64,32,40,17,0,3,64,4,32,40,257,260,256,255,257,3,4,17,255,256,260]
  let cuts := List.range 270
  let states := edits.foldl (fun (snapshot,history,okay) i =>
    let (next,work) := snapshot.toggle i
    let history := i::history
    let leaves := cuts.countP (fun key => history.count key % 2 == 1)
    let reads := cuts.all fun stop =>
      let (value,charge) := next.beforeWithWork stop
      let expected := history.countP (fun key => decide (key < stop)) % 2 == 1
      value == expected && decide (charge ≤ next.height)
    (next,history,okay && reads && leaves == next.leafCount &&
      next.nodeCount == 2*leaves-1 && decide (work ≤ max 1 snapshot.height)))
    (Index.empty,[],true)
  states.2.2 && states.1.nodeCount == 0

set_option exponentiation.threshold 1024 in
private def checkElastic : Bool × List Nat :=
  let near := (List.range 32768).reverse.map fun (i : Nat) => (i : Int)-16384
  let far : Int := (2^180 : Nat)
  let extreme : Int := (2^400 : Nat)
  let seed : LifeBandSeed := ⟨true,[0,-1,0]++near++near.map (·-far)⟩
  let initial := ElasticLifeBandProgram.prepare 9 ⟨seed,0⟩
  let (trunk,firstWork) := initial.toggle 0
  let (negative,negativeWork) := trunk.toggle (-extreme)
  let (positive,positiveWork) := trunk.toggle (extreme+1)
  let (negativeNear,separateSignWork) := negative.toggle 0
  let (positiveNear,separateResidueWork) := positive.toggle 0
  let (undone,undoWork) := negative.toggle (-extreme)
  let work := [firstWork,negativeWork,positiveWork,separateSignWork,separateResidueWork,undoWork]
  let clocks := [(0,0),(2^260,2),(2^256-1,4),(2^9*(2^300-1)+1,12),(2^148-2,1)]
  let points : List Int := [-extreme-1,-extreme,-extreme+1,-1,0,1,extreme+1,extreme+2]
  let branches := [(initial,[]),(trunk,[0]),(negative,[0,-extreme]),(positive,[0,extreme+1]),
    (negativeNear,[-extreme]),(positiveNear,[extreme+1]),(undone,[0])]
  let same := clocks.all fun (q,system) =>
    let views := branches.map fun (program,edits) => (program.advance (2*q+1),edits)
    points.all fun j =>
      let base := seed.read q j
      views.all fun (program,edits) =>
        let residual := (LifeBandSeed.mk false edits).read q j
        mode program.base.clock == system && program.decode (-4,4*j-program.base.age+2) == Bool.xor base residual
  let widths := negative.delta.current.positive.width == 0 && negative.delta.current.negative.width == 400 &&
    positive.delta.current.positive.width == 401 && (positive.delta.locate 1 0).positive.width == 0 &&
    (positive.delta.locate 1 1).positive.width == 400
  let farTree := positive.delta.current.positive
  let reclaimed := positiveNear.delta.current.positive
  let compact := farTree.tree.nodeCount == 3 && farTree.beforeWithWork 1 == (true,2) &&
    reclaimed.tree.nodeCount == 1 && reclaimed.beforeWithWork 1 == (false,1) &&
    undone.delta.current.negative.tree.nodeCount == 0
  (same && widths && compact && work == [20,20,20,20,21,20],work)

def main : IO Unit := do
  unless checkSmall.getD false do
    throw (IO.userError "signed limits, branching, cancellation or direct replay disagreed")
  unless checkHuge.getD false do
    throw (IO.userError "large-clock reads, shared base or edit-work bound disagreed")
  unless checkCompressed do
    throw (IO.userError "compressed prefixes, active leaves, or work counts disagreed")
  let (elastic,work) := checkElastic
  unless elastic do
    throw (IO.userError s!"elastic growth, locality, or independent branches disagreed with the reference: {work}")
  IO.println "25,280 branched plane reads matched rebuilt seeds, and 2,700 matched direct scalar evolution."
  IO.println "Four snapshots of 65,539 base endpoints matched 160 large-clock reads across all reader modes."
  IO.println "Every accepted depth-9 edit at coordinate width 190 visited 1,920 coordinate and residue nodes."
  IO.println "5,940 compressed prefix reads matched endpoint-history parity, including deletion to an empty root."
  IO.println "Seven elastic versions matched 280 reads with signed endpoints beyond 400 binary digits."
  IO.println s!"Elastic work for the near edit, far negative and positive forks, near edits on those forks, and a far undo: {work}."
