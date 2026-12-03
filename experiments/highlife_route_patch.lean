import CVLab.HighLifeRoutePatch

open CVLab CVLab.HighLifeRowBlocks CVLab.HighLifeRowBlocks.Clause

private def leaf (body : List (Clause (Fin 3))) : NamedNetwork 3 3 := .leaf body id
private def carrier : Prepared (leaf [.arrow 1 2]) := Prepared.build _
private def before : Prepared (leaf [.arrow 0 1]) := Prepared.build _
private def reversed : Prepared (leaf [.arrow 1 0]) := Prepared.build _
private def cleared : Prepared (leaf []) := Prepared.build _

private def box (hide : Bool) : Assembly 3 3 3 :=
  ⟨3, id, id, fun i => if hide && i.val == 0 then 1 else i, []⟩

private def route (depth distance : Nat) : List (RouteFrame 3 3) :=
  (List.range depth).map fun i =>
    let a := box (depth-1-i == distance)
    if i%2 == 0 then .left a carrier else .right a carrier

private def compare (frames : List (RouteFrame 3 3)) (saved : IndexedRoute 3 3) {program : NamedNetwork 3 3}
    (leaf : Prepared program) (expected : Nat) (cuts : List Nat) : IO (IndexedRoute 3 3 × Nat) := do
  let update := saved.replace leaf.view.summary leaf.summary_closed
  unless update.closures == expected && update.joins <= expected-1+2*saved.height && (expected != 0 || update.joins == 0) do
    throw (IO.userError s!"expected {expected} local closures, measured {update.closures} and {update.joins} index joins")
  let cache := update.cache
  let whole := RouteFrame.path frames |>.apply leaf
  let mut checked := 0
  for cut in cuts do
    if h : cut ≤ cache.length then
      if prior : cut ≤ saved.length then
        let front := RouteFrame.path (frames.take cut)
        let part := RouteFrame.path (frames.drop cut) |>.apply leaf
        for mask in [:8] do
          let input : Fin 3 → Bool := fun i => mask.testBit i.val
          let legal := cache.root.check input
          unless legal == whole.view.summary.check input do
            throw (IO.userError s!"cached and fresh root admission differ at mask {mask}")
          let incoming := cache.readCut cut h input
          if cut <= saved.length-update.closures then
            unless incoming == saved.readCut cut prior input do
              throw (IO.userError s!"an earlier cached read changed at cut {cut}")
          if legal then
            for address in ([.bag 0,.bag 1,.leaf 0,.leaf 1,.left (.leaf 1),.right (.leaf 2)] : List (Address 3)) do
              unless part.view.query incoming.get address == whole.view.query input (front.address address) do
                throw (IO.userError s!"cached witness differs from a fresh compilation at cut {cut}, mask {mask}")
              checked := checked+1
      else throw (IO.userError "replacement changed the route length")
    else throw (IO.userError "invalid cut in the experiment")
  pure (cache, checked)

private def repeated : IO Unit := do
  let depth := 131
  let mut checked := 0
  for stop in [0,1,7,63,129,130,131] do
    let frames := route depth stop
    let cuts := List.range (depth+1)
    let expected := min (stop+1) depth
    let original := IndexedRoute.prepare frames before.view.summary before.summary_closed
    let (first, a) ← compare frames original cleared expected cuts
    let (second, b) ← compare frames first reversed expected cuts
    let (third, c) ← compare frames second before expected cuts
    let (_, d) ← compare frames third before 0 cuts
    let (_, e) ← compare frames original before 0 cuts
    checked := checked+a+b+c+d+e
  IO.println s!"Checked {checked} named witness reads after 35 persistent edits at all 132 cuts, including retained snapshots."

private def deep : IO Unit := do
  let depth := 4093
  let frames := route depth 0
  let cache := IndexedRoute.prepare frames before.view.summary before.summary_closed
  let delta := cache.replace reversed.view.summary reversed.summary_closed
  unless delta.closures == 1 && delta.joins == 12 && delta.cache.capacity == 4096 do
    throw (IO.userError "one changed factor should rebuild one path in the padded index")
  let (summary, factors) := frames.reverse.foldl (fun state frame =>
    let ready := frame.prepare state.1
    (ready.1, ready.2 :: state.2)) (reversed.view.summary, [])
  let mut checks := 0
  for cut in [0,1,1023,2047,4091,4092,4093] do
    if h : cut ≤ delta.cache.length then
      for mask in [:8] do
        let input : Fin 3 → Bool := fun i => mask.testBit i.val
        let legal := delta.cache.root.check input
        unless legal == summary.check input do throw (IO.userError "deep root admission disagrees")
        if legal then
          let serial := WitnessTransfer.replay input (factors.take cut)
          let indexed := delta.cache.readCut cut h input
          unless indexed == Vector.ofFn serial do throw (IO.userError s!"wrong deep transfer at cut {cut}")
          if cut == depth && input 1 then
            unless reversed.view.query indexed.get (.leaf 0) == some true do
              throw (IO.userError "the updated inner witness should force bit zero")
          checks := checks+1
    else throw (IO.userError "invalid deep cut")
  IO.println s!"At depth {depth}, one closure and {delta.joins} index joins suffice for one edit; checked {checks} entries against a fresh serial fold."

private def hiddenView : Fin 1 → Fin 2 := fun _ => 0
private def oldHidden : Prepared (.leaf (reserve [0,1] [.arrow 0 1]) hiddenView) := Prepared.build _
private def newHidden : Prepared (.leaf (reserve [0,1] []) hiddenView) := Prepared.build _

private def hidden : IO Unit := do
  let depth := 509
  let a : Assembly 1 1 1 := ⟨1, id, id, id, []⟩
  let frames : List (RouteFrame 2 1) := (List.range depth).map fun i =>
    if i%2 == 0 then .left a newHidden else .right a newHidden
  let cache := IndexedRoute.prepare frames oldHidden.view.summary oldHidden.summary_closed
  let patched := cache.replace newHidden.view.summary newHidden.summary_closed
  unless patched.closures == 0 && patched.joins == 0 do
    throw (IO.userError "an equivalent leaf boundary must require zero bag and index joins")
  let v := fun _ : Fin 1 => true
  if atLeaf : depth ≤ cache.length then
    have atEditedLeaf : depth ≤ patched.cache.length := by
      simpa only [patched, IndexedRoute.replace_length] using atLeaf
    let oldInput := cache.readCut depth atLeaf v
    let newInput := patched.cache.readCut depth atEditedLeaf v
    unless oldInput == newInput && oldHidden.view.query oldInput.get (.leaf 1) == some true &&
        newHidden.view.query newInput.get (.leaf 1) == some false do
      throw (IO.userError "a hidden edit must be visible through the reused index")
  else throw (IO.userError "the prepared route is too short")
  IO.println s!"An edit changed an internal bit at depth {depth} with zero bag closures and zero index joins."

private def lockedArrow : Summary 3 := (Prepared.build (leaf [.pin 0 false, .arrow 0 1])).view.summary
private def lockedAlone : Summary 3 := (Prepared.build (leaf [.pin 0 false])).view.summary
private def loneOne : Fin 3 → Bool := fun i => i == 0
private def plain : RouteFrame 3 3 := .left (box false) carrier

-- This concrete example certifies the need for admissibility in semantic cache reuse.
private theorem illegalInputDiffers : lockedArrow.equivalent lockedAlone = true ∧
    (plain.prepare lockedArrow).1.check loneOne = false ∧
    (plain.prepare lockedArrow).2.run loneOne 1 = true ∧
    (plain.prepare lockedAlone).2.run loneOne 1 = false := by decide

def main : IO Unit := do
  repeated
  deep
  hidden
