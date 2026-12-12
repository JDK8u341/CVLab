import CVLab.FrontSixthAgeSupplement
import CVLab.FrontBoundaryRecover

open CVLab CVLab.FrontSixth.History CVLab.FrontSixth.History.ActionRank
open CVLab.FrontSixth.History.ActionRank.AgeTransfer.Universal
open CVLab.FrontFifth.History (phaseOf advancePast canonical)

/-- Use every (elapsed, suffix) pair, mixing the bits before the last
    dead cell and varying the initial live length across both horizons. -/
private def shortWords (u : Nat) : List Input :=
  let leads := #v[0,6,7,97,98,119,120,u,2*u-23,2*u-22,2*u-1,2*u]
  CVLab.FrontFifth.History.ShortTail.profiles.zipIdx.map fun (shape,i) =>
    let lead := leads[i%12]'(Nat.mod_lt _ (by decide))
    let gap := shape.1.val-shape.2.val
    let extra := if i%2 == 0 then gap-1 else 0
    [⟨true,lead⟩,⟨false,1⟩,⟨true,extra⟩,⟨false,gap-extra⟩,⟨true,shape.2.val⟩]

private def examples (u : Nat) : List Input :=
  shortWords u ++ [[],[⟨false,0⟩,⟨true,0⟩],[⟨true,19⟩,⟨false,0⟩,⟨true,101⟩],
   [⟨true,2*u-1⟩],[⟨true,2*u⟩],[⟨true,2*u+1⟩],
   [⟨false,1⟩,⟨true,6⟩,⟨false,1⟩],
   [⟨true,9⟩,⟨false,2⟩,⟨true,2⟩,⟨false,3⟩,⟨true,4⟩],
   [⟨false,8⟩,⟨true,2*u-5⟩,⟨false,5⟩],
   [⟨false,u⟩,⟨true,2⟩,⟨false,0⟩,⟨true,4⟩]] ++
    [7,119,120,121,2*u-1,2*u,2*u+1].map
      (fun n => [⟨false,3⟩,⟨true,5⟩,⟨false,0⟩,⟨true,n-5⟩])

private def pairs (u : Nat) : List (Input × Input) :=
  [([⟨true,119⟩],[⟨false,0⟩,⟨true,2⟩]),
   ([⟨true,6⟩,⟨false,1⟩],[⟨true,3⟩,⟨false,1⟩,⟨true,2⟩]),
   ([⟨true,u⟩,⟨false,1⟩,⟨true,6⟩],[⟨false,1⟩,⟨true,3⟩]),
   ([⟨false,3⟩,⟨true,120⟩],[⟨true,2*u-121⟩])]

private def check {p : BlockProgram oldRule 60} {q : BlockProgram high u} {late : 60 ≤ u}
    (before : Directory p (by decide)) (after : Directory q late) : IO Unit := do
  let words := examples u
  let codes : List (CompactCode high u) :=
    [.inl ⟨0,by omega⟩, .inl ⟨u-7,by omega⟩, .inl ⟨2*u-7,by omega⟩,
      q.catalog.compress (.inr ⟨0,none⟩)]
  for (word,k) in words.zipIdx do
    let old := before.encode word
    let tag := store 60 q late word
    if k < 28 && tag.val != k+1 then
      throw (IO.userError s!"Incorrect tag {tag.val} for short profile {k}.")
    let rank := recover before after old (FrontStream.span word) tag
    unless rank.val == (after.encode word).val do
      throw (IO.userError s!"HighLife {high}, age {u}, failed transfer for word {k}, tag {tag.val}.")
    let key := after.get rank
    for code in codes do
      unless key.run code == q.advance late code word do
        throw (IO.userError s!"Block reference failed for word {k} at age {u}.")
  let fragments := pairs u
  let mut reads := 0
  for (a,b) in fragments do
    let word := a++b
    let old := before.compose (before.encode a) (before.encode b)
    let tag := store 60 q late word
    let rank := recover before after old (FrontStream.span a+FrontStream.span b) tag
    let joined := after.compose (after.encode a) (after.encode b)
    unless rank.val == joined.val && rank.val == (after.encode word).val do
      throw (IO.userError s!"Concatenation failed at age {u}.")
    if u < 200 then
      let past := canonical (u-5)
      let future := fun z : Int => z % 17 != 3
      let row := FrontPair.join (advancePast past word) future
      for offset in ([0,7] : List Nat) do
        let cone := PeriodicColumns.sixthCone (PeriodicColumns.planarRule high) row u ((offset : Int)-u)
        unless after.decode rank past future offset == (FrontFifth.readColumn cone.outer,cone.sixth) do
          throw (IO.userError s!"Recovered rank disagreed with the physical cone at age {u}, offset {offset}.")
        reads := reads+1
  -- Three equal-width words that collapse at age 60 must acquire distinct tags.
  let width := 2*u+9
  let mut tags := []
  let mut ranks := []
  let common := before.encode [⟨true,120⟩]
  for n in [120,121,2*u] do
    let word : Input := [⟨false,width-n⟩,⟨true,n⟩]
    let tag := store 60 q late word
    let rank := recover before after common width tag
    unless (before.encode word).val == common.val && (after.encode word).val == rank.val &&
        !(tags.contains tag.val) && !(ranks.contains rank.val) do
      throw (IO.userError s!"Failed to separate saturated words at age {u}.")
    tags := tag.val :: tags
    ranks := rank.val :: ranks
  let label := if u < 200 then s!"age {u}" else s!"{Nat.log2 u+1}-bit age"
  let source := if oldRule then "HighLife" else "Life"
  let destination := if high then "HighLife" else "Life"
  IO.println s!"{source} at 60 to {destination} at {label}, {words.length} transfers, {words.length*codes.length} block probes, {fragments.length} concatenations, {reads} cone reads and {tags.length} separated suffixes."
  (← IO.getStdout).flush

private def checkRule {p : BlockProgram high 60} {r : BlockProgram other 60}
    (table : BoundaryPhase.Table high 0) (before : Directory p (by decide))
    (cross : Directory r (by decide)) : IO Unit := do
  let huge := 4*10^100+60
  for u in [61,64,123,huge] do
    if late : 60 ≤ u then
      let q := BlockProgram.prepare (t := u) (Compiled.prepare high (phaseOf u))
      let target ← IO.mkRef (if same : phaseOf u = 0 then table.atAge q late same
        else (BoundaryPhase.Table.prepare high (phaseOf u)).atAge q late rfl)
      let after ← target.get
      check before after
      if u == 61 then check cross after

def main (args : List String) : IO Unit := do
  if args.any (fun arg => !["life","highlife"].contains arg) then
    throw (IO.userError "Choose a target rule, life or highlife, or omit arguments for both.")
  let life ← IO.mkRef (BoundaryPhase.Table.prepare false 0)
  let highlife ← IO.mkRef (BoundaryPhase.Table.prepare true 0)
  let p := BlockProgram.prepare (t := 60) (Compiled.prepare false (phaseOf 60))
  let r := BlockProgram.prepare (t := 60) (Compiled.prepare true (phaseOf 60))
  let before ← IO.mkRef ((← life.get).atAge p (by decide) (by decide))
  let cross ← IO.mkRef ((← highlife.get).atAge r (by decide) (by decide))
  if args.isEmpty || args.contains "life" then checkRule (← life.get) (← before.get) (← cross.get)
  if args.isEmpty || args.contains "highlife" then checkRule (← highlife.get) (← cross.get) (← before.get)
