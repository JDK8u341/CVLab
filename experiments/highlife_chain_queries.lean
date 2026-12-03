import CVLab.ThresholdGliderQueries

open CVLab CVLab.HighLifeRowBlocks CVLab.HighLifeRowBlocks.Clause

private def checkSmall : IO Unit := do
  let clocks : List Int := [-3,-2,-1,0,1,2,3,10^100+2,-(10^100)-1]
  let mut queries := 0
  let mut reads := 0
  let mut models := 0
  for n in [:10] do
    let table := summarizeLocal (Chain.clauses n) id
    for mask in [:(2^n)] do
      let v : Fin n → Bool := fun i => mask.testBit i.val
      let expected := (List.finRange (n+1)).any (fun t => (List.finRange n).all (fun i => v i == Chain.bits t i))
      unless table.check v == expected do
        throw (IO.userError s!"width {n}, input mask {mask} disagrees with threshold models")
      models := models+1
    for t in List.finRange (n+1) do
      for clock in clocks do
        let result := Chain.locateAt n clock (read (Chain.word t) clock)
        unless result.index == t.val && result.comparisons <= Chain.budget n do
          throw (IO.userError s!"incorrect search for width {n}, threshold {t.val}, time {clock}")
        if t.val == 0 then
          unless result.comparisons == Chain.budget n do
            throw (IO.userError s!"all-live width {n} did not attain the budget")
        queries := queries+1
      for phase in [:4] do
        let physical := evolve highLife phase (UniformRows.place (row (Chain.word t)))
        for y in [:(4*n+9)] do
          let p : Point := (-3,(y : Int)-4)
          unless (read (Chain.word t) phase p) == physical p do
            throw (IO.userError "the compact threshold generator disagrees with reference evolution")
          reads := reads+1
  IO.println s!"Checked {models} formula assignments, {queries} adaptive searches and {reads} physical reads."

private def freeze (side : Nat) (config : Config) : Std.HashSet Point := Id.run do
  let mut live : Std.HashSet Point := {}
  for x in [:side] do
    for y in [:side] do
      let p : Point := ((x : Int)-8,(y : Int)-8)
      if config p then live := live.insert p
  return live

private def checkGliders : IO Unit := do
  let mut searches := 0
  let mut reads := 0
  for n in [:5] do
    for t in List.finRange (n+1) do
      let glider : List Point := [(1,0),(2,1),(0,2),(1,2),(2,2)]
      let seed := Std.HashSet.ofList ((List.finRange n).flatMap (fun i =>
        if Chain.bits t i then glider.map (fun p => add (4*(i.val : Int),4*(i.val : Int)) p) else []))
      for rule in [life,highLife] do
        let mut reference := seed
        for time in [:5] do
          let generated := ThresholdGliderQueries.read t time
          let result := ThresholdGliderQueries.locate n time reference.contains
          unless result.index == t.val && result.comparisons <= Chain.budget n do
            throw (IO.userError "adaptive threshold read failed on the reference glider evolution")
          searches := searches+1
          for y in [:(n*4+7)] do
            for shift in [:7] do
              let p : Point := ((y : Int)+shift-4,(y : Int)-2)
              unless reference.contains p == generated p do
                throw (IO.userError "glider threshold generation disagrees with reference evolution")
              reads := reads+1
          -- All seed cells and their first five light cones lie in this square.
          reference := freeze (4*n+21) (step rule reference.contains)
  IO.println s!"Checked {searches} searches on Life and HighLife reference glider evolutions and {reads} direct reads."

private def checkWide : IO Unit := do
  let n := (2^128 : Nat)-1
  let t : Fin (n+1) := ⟨2^119+713,by decide⟩
  let clock : Int := -(10^180)-1
  let result := Chain.locateAt n clock (read (Chain.word t) clock)
  unless result.index == t.val && result.comparisons == 128 do
    throw (IO.userError "a wide adaptive search made the wrong number of reads or recovered the wrong threshold")
  IO.println s!"Recovered threshold {result.index} among {n+1} legal words in {result.comparisons} physical probes."
  let gliderTime := (10^180 : Nat)+3
  let result := ThresholdGliderQueries.locate n gliderTime (ThresholdGliderQueries.read t gliderTime)
  unless result.index == t.val && result.comparisons == 128 do
    throw (IO.userError "a wide adaptive search on the compact glider generator gave an incorrect answer")
  IO.println s!"Recovered the same threshold on a moving glider lane in {result.comparisons} probes."

def main : IO Unit := do
  checkSmall
  checkGliders
  checkWide
