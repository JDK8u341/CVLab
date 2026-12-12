import CVLab.FrontSixthHorizonCodec
import CVLab.FrontBoundaryRecover

open CVLab CVLab.FrontSixth.History CVLab.FrontSixth.History.ActionRank
open CVLab.FrontSixth.History.ActionRank.Horizon
open CVLab.FrontFifth.History (phaseOf advancePast canonical)

/-- Five equal-width inputs that HighLife merges at age 62 and
    separates at 63. Include zero-width blocks at the final cut. -/
private def collision : List Input :=
  [(95,1),(123,2),(124,2),(117,5),(119,5)].map fun (m,g) =>
    [⟨false,144-m-g⟩,⟨true,m⟩,⟨false,g⟩,⟨true,0⟩]

private def examples (u : Nat) : List Input :=
  -- Seven cells from the right lies strictly inside each long live run.
  let limits := [107,108,109,2*u-2,2*u-1,2*u,2*u+1]
  let resets := limits.map fun m =>
    [⟨false,2⟩,⟨true,m⟩,⟨false,1⟩,⟨true,2⟩,⟨false,1⟩,⟨true,1⟩,⟨false,0⟩]
  let ends := [7,123,124,125,2*u-1,2*u,2*u+1].map fun m =>
    [⟨false,3⟩,⟨true,m-5⟩,⟨false,0⟩,⟨true,5⟩]
  collision ++ resets ++ ends ++
   [[],[⟨false,0⟩,⟨true,0⟩],[⟨true,6⟩],[⟨false,1⟩,⟨true,6⟩],
    [⟨true,11⟩,⟨false,3⟩,⟨true,1⟩,⟨false,1⟩,⟨true,2⟩],
    [⟨true,112⟩,⟨false,9⟩,⟨true,4⟩,⟨false,0⟩],
    [⟨true,12⟩,⟨false,u⟩,⟨true,2⟩,⟨false,1⟩,⟨true,3⟩],
    [⟨true,2*u-1⟩,⟨false,1⟩],[⟨true,2*u⟩],[⟨true,2*u+1⟩],
    [⟨false,2⟩,⟨true,2*u-1⟩,⟨false,7⟩]]

/-- Each field is constructed once. Only the test harness keeps the
    original inputs for the independent rank, block and cone checks. -/
private structure Saved (p : BlockProgram true 62) (u : Nat) where
  old : Fin (count p (by decide))
  width : Nat
  tag : Fin (budget 62 u)

private def prepare {p : BlockProgram true 62} (before : Directory p (by decide))
    (u : Nat) (words : List Input) : IO (List (Saved p u)) := do
  let mut saved := []
  let mut tags : List Nat := []
  let common := before.encode (collision.headD [])
  for (word,i) in words.zipIdx do
    let width := FrontStream.span word
    for k in [0,7,width+1] do
      let (l,r) := splitTail k word
      unless FrontStream.span l == width-k && FrontStream.span r == min k width &&
          l.length + r.length ≤ word.length+1 && finalLive (l++r) == finalLive word do
        throw (IO.userError s!"Split failed for word {i}, cut {k}.")
    let old := before.encode word
    let tag := store 62 u word
    let representative := (load before u old width tag).replay width
    unless representative.length ≤ 9 && FrontStream.span representative == width do
      throw (IO.userError s!"Invalid replay size for word {i}.")
    if i+1 == words.length && tag.val+1 != budget 62 u then
      throw (IO.userError "The upper endpoint of the reset range changed.")
    if i < collision.length then
      unless old.val == common.val && width == 144 && !(tags.contains tag.val) do
        throw (IO.userError "The common horizon tag lost a one-step distinction.")
      tags := tag.val :: tags
    saved := (⟨old,width,tag⟩ : Saved p u) :: saved
  IO.println s!"Stored {saved.length} tags once. Alphabet width {Nat.log2 (budget 62 u-1)+1} bits. Checked {3*saved.length} sparse cuts and {tags.length} distinct tags with one old rank."
  return saved.reverse

private def check {p : BlockProgram true 62} {q : BlockProgram high v} {late : 60 ≤ v}
    (before : Directory p (by decide)) (after : Directory q late)
    (u : Nat) (saved : List (Saved p u)) (words : List Input) : IO Unit := do
  unless saved.length == words.length && 62 ≤ v && v ≤ u do
    throw (IO.userError "Invalid test batch.")
  let codes : List (CompactCode high v) :=
    [q.catalog.compress (.inr ⟨0,none⟩), .inl ⟨0,by omega⟩, .inl ⟨2*v-7,by omega⟩]
  let mut seen : List Nat := []
  let mut cones := 0
  for ((item,word),i) in (saved.zip words).zipIdx do
    let rank := recover before after u item.old item.width item.tag
    unless rank.val == (after.encode word).val do
      throw (IO.userError s!"Rank mismatch at age {v}, HighLife {high}, word {i}.")
    if high && v == 63 && i < collision.length then
      if seen.contains rank.val then throw (IO.userError "Missing action at age 63.")
      seen := rank.val :: seen
    let key := after.get rank
    for code in codes do
      unless key.run code == q.advance late code word do
        throw (IO.userError s!"Block mismatch at age {v}, HighLife {high}, word {i}.")
    if v < 100 && (i == 2 || i == 6) then
      let past := canonical (v-5)
      let future := fun z : Int => z%17 != 3
      let row := FrontPair.join (advancePast past word) future
      for offset in ([0,1] : List Nat) do
        let cone := PeriodicColumns.sixthCone (PeriodicColumns.planarRule high) row v ((offset : Int)-v)
        unless after.decode rank past future offset == (FrontFifth.readColumn cone.outer,cone.sixth) do
          throw (IO.userError s!"Cone mismatch at age {v}, word {i}, offset {offset}.")
        cones := cones+1
  let label := if v < 100 then s!"age {v}" else s!"{Nat.log2 v + 1}-bit age"
  let name := if high then "HighLife" else "Life"
  IO.println s!"{name} at {label}, {words.length} transfers, {words.length*codes.length} block probes and {cones} cone checks."
  (← IO.getStdout).flush

private def checkRule {p : BlockProgram true 62} (table : BoundaryPhase.Table high 2)
    (before : Directory p (by decide)) (u : Nat) (saved : List (Saved p u))
    (words : List Input) : IO Unit := do
  let first := BlockProgram.prepare (t := 63) (Compiled.prepare high (phaseOf 63))
  let early ← IO.mkRef ((BoundaryPhase.Table.prepare high 3).atAge first (by decide) (by decide))
  check before (← early.get) u saved words
  for v in [66,u] do
    if late : 60 ≤ v then
      if same : phaseOf v = 2 then
        let q := BlockProgram.prepare (t := v) (Compiled.prepare high (phaseOf v))
        let target ← IO.mkRef (table.atAge q late same)
        check before (← target.get) u saved words
      else throw (IO.userError "Unexpected phase.")
    else throw (IO.userError "Age below 60.")

def main : IO Unit := do
  let u := 4*10^100+62
  let words := examples u
  let p := BlockProgram.prepare (t := 62) (Compiled.prepare true (phaseOf 62))
  let source ← IO.mkRef (BoundaryPhase.Table.prepare true 2)
  let orig ← IO.mkRef ((← source.get).atAge p (by decide) (by decide))
  let before ← orig.get
  let stored ← IO.mkRef (← prepare before u words)
  let saved ← stored.get
  check before before u saved words
  let life ← IO.mkRef (BoundaryPhase.Table.prepare false 2)
  checkRule (← source.get) before u saved words
  checkRule (← life.get) before u saved words
