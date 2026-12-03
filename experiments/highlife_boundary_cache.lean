import CVLab.HighLifeWitnessTransfer

open CVLab CVLab.HighLifeRowBlocks CVLab.HighLifeRowBlocks.Clause

private def leaf (body : List (Clause (Fin 3))) : NamedNetwork 3 3 := .leaf body id

private def stable : Prepared (leaf [.arrow 1 2]) := Prepared.build _
private def old : Prepared (leaf [.arrow 0 1]) := Prepared.build _
private def changed : Prepared (leaf [.arrow 1 0]) := Prepared.build _
private def neutral : Prepared (leaf []) := Prepared.build _

private def base (hide : Bool) : Assembly 3 3 3 :=
  ⟨3,id,id,fun i => if hide && i.val == 0 then 1 else i,[]⟩

private def path : Nat → Nat → WitnessPath 3 3 3
  | 0, _ => .here
  | height+1, hideAt => .right (base (height == hideAt)) stable (path height hideAt)

private def compare (whereAt : WitnessPath 3 3 3) (cache : BoundaryCache 3 3)
    {program : NamedNetwork 3 3} (ready : Prepared program) (expected : Nat) : IO (BoundaryCache 3 3) := do
  let (updated,joins) := cache.replace ready.view.summary ready.summary_closed
  unless joins == expected do
    throw (IO.userError s!"expected {expected} joins but executed {joins}")
  let full := (whereAt.apply ready).view.summary
  for bits in [:8] do
    let request : Fin 3 → Bool := fun i => bits.testBit i.val
    unless updated.root.check request == full.check request do
      throw (IO.userError "cached update and the full witness view accept different boundaries")
  pure updated

private def casesByDepth : IO Unit := do
  let height := 128
  for stop in [0,1,2,17,63,127,128] do
    let whereAt := path height stop
    let cache := whereAt.summaryPath.prepare old.view.summary old.summary_closed
    let first ← compare whereAt cache neutral (min (stop+1) height)
    let second ← compare whereAt first changed (min (stop+1) height)
    let _ ← compare whereAt second old (min (stop+1) height)
    let _ ← compare whereAt first neutral 0
    let _ ← compare whereAt cache old 0
  IO.println "At seven cut depths on a 128-frame path, checked 35 edits, repeated edits and retained snapshots."

private def witness : IO Unit := do
  let leftOld := (Prepared.build (.leaf (reserve [0,1] [.arrow 0 1]) (fun (_ : Fin 1) => (0 : Fin 2)))).view
  let leftNew := (Prepared.build (.leaf (reserve [0,1] []) (fun (_ : Fin 1) => (0 : Fin 2)))).view
  let right := (Prepared.build (.leaf ([.arrow 0 1] : List (Clause (Fin 2))) (fun (_ : Fin 1) => 0))).view
  let bag : Assembly 1 1 1 := ⟨1,fun _ => 0,fun _ => 0,fun _ => 0,[]⟩
  let before := WitnessView.join bag leftOld right
  let after := WitnessView.join bag leftNew right
  unless leftOld.summary.equivalent leftNew.summary do throw (IO.userError "the visible interfaces should agree")
  for bit in [false,true] do
    let v : Fin 1 → Bool := fun _ => bit
    let reused := WitnessView.reuseLeft bag before leftNew v
    unless before.query v (.bag 0) == after.query v (.bag 0) &&
        before.query v (.right (.leaf 1)) == after.query v (.right (.leaf 1)) &&
        before.query v (.left (.leaf 1)) == some bit && after.query v (.left (.leaf 1)) == some false &&
        ([.bag 0,.bag 1,.leaf 1,.left (.leaf 1),.right (.leaf 1)] : List (Address 2)).all
          (fun p => reused p == after.query v p) do
      throw (IO.userError "edited and unchanged routes did not behave as certified")
  IO.println "Preserved parent and sibling witness reads while an internal bit in the edited child changed."

private def hiddenNames : List (Fin 2) := [0,1]
private def visible : Fin 1 → Fin 2 := fun _ => 0

private def transferPath : Nat → WitnessPath 2 1 1
  | 0 => .here
  | depth+1 =>
    let a : Assembly 1 1 1 := ⟨1,fun _ => 0,fun _ => 0,fun _ => 0,[]⟩
    let sibling := Prepared.build (.leaf ([] : List (Clause (Fin 2))) visible)
    if depth % 2 == 0 then .left a (transferPath depth) sibling else .right a sibling (transferPath depth)

private def fused : IO Unit := do
  let height := 256
  let before := Prepared.build (.leaf (reserve hiddenNames [.arrow 0 1]) visible)
  let after := Prepared.build (.leaf (reserve hiddenNames []) visible)
  let route := transferPath height
  let fused := route.prepareRoute before.view.summary
  let full := route.apply after
  unless before.view.summary.equivalent after.view.summary do
    throw (IO.userError "the example should have an equivalent hole boundary")
  let mut count := 0
  for bit in [false,true] do
    let requested : Fin 1 → Bool := fun _ => bit
    let direct := fused.query after.view requested
    for index in [:128] do
      let tail : Address 2 := .leaf ⟨index%2,Nat.mod_lt _ (by decide)⟩
      unless direct tail == full.view.query requested (route.address tail) do
        throw (IO.userError "the fused transfer failed to deliver the edited least witness")
      count := count+1
    unless fused.query before.view requested (.leaf 1) == some bit && direct (.leaf 1) == some false do
      throw (IO.userError "reusing the transfer should still read the edited hidden value")
  IO.println s!"Compared {count} reads through {height} mixed left/right ancestors with one prepared transfer."

private def reuseAtCut : IO Unit := do
  let inner := path 1 0
  let outer := path 128 128
  let combined := WitnessPath.compose inner outer
  let cache := combined.summaryPath.prepare old.view.summary old.summary_closed
  let (updated,joins) := cache.replace changed.view.summary changed.summary_closed
  let before := inner.apply old
  let after := inner.apply changed
  let transfer := outer.prepareRoute before.view.summary
  let full := combined.apply changed
  unless joins == 1 && !old.view.summary.equivalent changed.view.summary &&
      before.view.summary.equivalent after.view.summary do
    throw (IO.userError "expected stability only after the first ancestor")
  let mut checks := 0
  for bits in [:8] do
    let v : Fin 3 → Bool := fun i => bits.testBit i.val
    if updated.root.check v then
      let target := inner.address (.leaf 0)
      let expected := full.view.query v (combined.address (.leaf 0))
      unless transfer.query after.view v target == expected do
        throw (IO.userError "the outer transfer did not survive a change below the cut")
      if v 1 then
        unless expected == some true && transfer.query before.view v target == some false do
          throw (IO.userError "the inner witness did not really change")
      checks := checks+1
  unless checks == 3 do throw (IO.userError "incorrect number of legal boundaries at the cut")
  IO.println s!"Checked {checks} legal boundaries after one join; reused the outer transfer across 128 more frames."

def main : IO Unit := do
  casesByDepth
  witness
  fused
  reuseAtCut
