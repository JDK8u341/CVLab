import CVLab.HighLifeIndexedWitnessRoute
import CVLab.HighLifeTransferRange

open CVLab CVLab.HighLifeRowBlocks CVLab.HighLifeRowBlocks.Clause

private def width (i : Nat) : Nat := 1+i%3

private def factors (j : Nat) : WitnessTransfer (width j) (width (j+1)) :=
  ⟨Vector.ofFn fun x => j % 31 == 0 && x.val == 0,
   Vector.ofFn fun x => Vector.ofFn fun y => (x.val+1) % width j == y.val⟩

private def replacement (j : Nat) : WitnessTransfer (width j) (width (j+1)) :=
  ⟨Vector.replicate _ false,Vector.ofFn fun _ => Vector.replicate _ false⟩

private def scans (edge : (j : Nat) → WitnessTransfer (width j) (width (j+1))) (input : Fin (width 0) → Bool) :
    (cut : Nat) → Vector Bool (width cut)
  | 0 => Vector.ofFn input
  | j+1 =>
    let prior := scans edge input j
    Vector.ofFn ((edge j).run prior.get)

private def varied : IO Unit := do
  let levels := 8
  let packed := TransferIndex.build factors 0 levels
  let tree := packed.2
  let pivot := 113
  let (patched,cost) := tree.replace pivot (replacement pivot)
  unless cost == levels do throw (IO.userError "the update must rebuild one join on every level")
  let edit := fun j => if same : pivot = j then same ▸ replacement pivot else factors j
  let input : Fin (width 0) → Bool := fun _ => true
  let mut changed := 0
  let mut maxFactors := 0
  for cut in (List.range (packed.1+1)) do
    if h : cut ≤ packed.1 then
      let (old,applied) := tree.readCutCounted cut (Nat.zero_le _) h input
      let new := patched.readCut cut (Nat.zero_le _) h input
      let (product,count) := tree.toCut cut (Nat.zero_le _) h
      unless old == scans factors input cut && new == scans edit input cut && old == Vector.ofFn (product.run input) do
        throw (IO.userError s!"wrong transfer to typed cut {cut}")
      unless count <= levels+1 && applied == count do throw (IO.userError "incorrect factor count for a prefix")
      maxFactors := max maxFactors count
      if old != new then changed := changed+1
  unless changed > 0 do throw (IO.userError "the edit did not change any query in the example")
  IO.println s!"Compared {packed.1+1} variable-width cuts with serial replay before and after {cost} index joins; at most {maxFactors} cached factors used."

private def ranges : IO Unit := do
  let depth := 8
  let packed := TransferIndex.build factors 0 depth
  let tree := packed.2
  let input : Fin (width 0) → Bool := fun _ => true
  let mut checks := 0
  for (lo,hi) in ([(0,0),(100,100),(40,123),(128,256),(255,290),(300,301),(31,8),(0,256),(113,114)] : List (Nat × Nat)) do
    let (patched,joins) := tree.replaceRange lo hi replacement
    let edited := fun j => if lo ≤ j ∧ j < hi then replacement j else factors j
    let touched := min hi packed.1-lo
    unless joins ≤ touched-1+2*depth && (touched != 0 || joins == 0) do
      throw (IO.userError s!"wrong range-update cost on [{lo},{hi})")
    if lo == 40 && hi == 123 then
      unless joins < 100 do throw (IO.userError "contiguous editing should share rebuilt joins")
      IO.println s!"Editing {touched} adjacent factors rebuilt {joins} joins in one pass."
    for cut in (List.range (packed.1+1)) do
      if h : cut ≤ packed.1 then
        let old := tree.readCut cut (Nat.zero_le _) h input
        let changed := patched.readCut cut (Nat.zero_le _) h input
        unless old == scans factors input cut && changed == scans edited input cut do
          throw (IO.userError s!"range edit [{lo},{hi}) differs at cut {cut}")
        checks := checks+1
  IO.println s!"Checked {checks} cuts after contiguous edits, including empty and out-of-range edits."

private def visible : Fin 3 → Fin 3 := id
private def box : Assembly 3 3 3 := ⟨3,id,id,fun i => ⟨(i.val+1)%3,Nat.mod_lt _ (by decide)⟩,[]⟩
private def carrier : NamedNetwork 3 3 := .leaf [.arrow 0 1] visible
private def stay : Prepared carrier := Prepared.build carrier
private def seed : Prepared (.leaf (reserve ([0,1,2] : List (Fin 3)) [.arrow 2 0]) visible) := Prepared.build _

private def actual : IO Unit := do
  let frames : List (RouteFrame 3 3) := (List.range 253).map fun i =>
    if i%2 == 0 then .left box stay else .right box stay
  let top := RouteFrame.path frames |>.apply seed
  let (summary,pack) := RouteFrame.index frames seed.view.summary
  let mut tested := 0
  for cut in [0,1,3,7,31,64,95,127,128,191,252,253] do
    if h : cut ≤ pack.1 then
      let left := RouteFrame.path (frames.take cut)
      let right := RouteFrame.path (frames.drop cut) |>.apply seed
      for mask in [:8] do
        let values : Fin 3 → Bool := fun i => mask.testBit i.val
        unless summary.check values == top.view.summary.check values do throw (IO.userError "indexed boundary differs")
        let incoming := pack.2.readCut cut (Nat.zero_le _) h values
        for addr in ([.bag 0,.bag 2,.leaf 0,.leaf 1] : List (Address 3)) do
          unless right.view.query incoming.get addr == top.view.query values (left.address addr) do
            throw (IO.userError s!"indexed witness disagrees through cut {cut}")
          tested := tested+1
  IO.println s!"Checked {tested} reads at 12 actual cuts through 253 named left/right witness frames."

def main : IO Unit := do
  varied
  ranges
  actual
