import CVLab.CoupledGliderQueries

open CVLab CVLab.CellQueryPlan CVLab.IndependentGliderQueries

private def widths : Fin 3 → Nat := fun i => #[2,0,5][i.val]

private def seed (cuts : Thresholds widths) : Std.HashSet Point :=
  let tile : List Point := [(1,0),(2,1),(0,2),(1,2),(2,2)]
  Std.HashSet.ofList ((List.finRange 3).flatMap fun i => (List.finRange (widths i)).flatMap fun j =>
    if (cuts i).val ≤ j.val then tile.map (add (7*(i.val : Int)+4*(j.val : Int),4*(j.val : Int))) else [])

private def next (rule : Rule) (live : Std.HashSet Point) : Std.HashSet Point := Id.run do
  let mut candidates := live
  for p in live do
    for d in [(-1,-1),(-1,0),(-1,1),(0,-1),(0,1),(1,-1),(1,0),(1,1)] do
      candidates := candidates.insert (add p d)
  let mut result : Std.HashSet Point := {}
  for p in candidates do
    if step rule live.contains p then result := result.insert p
  return result

private def product : IO Unit := do
  let mut runs := 0
  let mut reads := 0
  let mut worst := 0
  for a in List.finRange 3 do
    for b in List.finRange 6 do
      let cuts : Thresholds widths := fun i =>
        match i with
        | ⟨0,_⟩ => a
        | ⟨1,_⟩ => 0
        | ⟨2,_⟩ => b
      for rule in [life,highLife] do
        let mut cells := seed cuts
        for time in [:5] do
          let decoded := read widths cuts time
          let got := runCounted cells.contains (recover widths time)
          unless (List.finRange 3).all (fun i => got.1 i == (cuts i).val) && got.2 <= 5 do
            throw (IO.userError "independent recovery failed")
          worst := max worst got.2
          runs := runs+1
          for y in [:27] do
            for x in [:39] do
              let point : Point := ((x : Int)-2,(y : Int)-2)
              unless decoded point == cells.contains point do
                throw (IO.userError "multi-lane generator disagrees with explicit evolution")
              reads := reads+1
          cells := next rule cells
  unless worst == 5 do
    throw (IO.userError "the independent product did not attain the additive budget")
  IO.println s!"{runs} recoveries and {reads} physical reads on explicit Life and HighLife evolutions; worst {worst}."

private def coupled : IO Unit := do
  let mut aWorst := 0
  let mut bWorst := 0
  for time in [0,1,2,3,10^180+3] do
    for cuts in Coupled.aligned do
      let (out,reads) := runCounted (Coupled.Pair.read cuts time) (Coupled.recoverAligned time)
      unless out == cuts do throw (IO.userError "the aligned edge decoded the wrong pair")
      aWorst := max aWorst reads
    for cuts in Coupled.offset do
      let (out,reads) := runCounted (Coupled.Pair.read cuts time) (Coupled.recoverPair time)
      unless out == cuts do throw (IO.userError "the offset edge decoded the wrong pair")
      bWorst := max bWorst reads
  unless aWorst == 3 && bWorst == 4 do
    throw (IO.userError "one of the coupled budgets was not attained")
  IO.println s!"At five clocks, the two one-edge promises attained worst costs {aWorst} and {bWorst}."

private def wide : IO Unit := do
  let widths : Fin 3 → Nat := fun i => if i = 1 then 0 else 2^128-1
  let cuts : Thresholds widths := fun i =>
    ⟨if i = 1 then 0 else 2^120+i.val,by
      by_cases middle : i = 1
      · simp [widths,middle]
      · have small := i.isLt
        simp only [middle,if_false,widths]
        omega⟩
  let time := 10^180+3
  let (out,reads) := runCounted (read widths cuts time) (recover widths time)
  unless (List.finRange 3).all (fun i => out i == (cuts i).val) && reads == 256 do
    throw (IO.userError "huge product recovery failed")
  IO.println s!"Recovered two 128-bit thresholds and an empty lane in {reads} actual probes."

def main : IO Unit := do
  product
  coupled
  wide
