import CVLab.FrontSixthAdaptiveSharp
import CVLab.FrontSixthFiniteContexts
import CVLab.FrontSixthAgeGap

open CVLab CVLab.FrontSixth.History.ActionRank.Horizon.AllAges

private def checkSweep (w : Word) (expected : Bool) (times : List Nat) : IO Unit := do
  let result ← IO.mkRef ((Blind.Tree.sweep 135 (by decide)).run w)
  let (yes,path) ← result.get
  unless yes == expected && path == times do
    throw (IO.userError s!"Unexpected path {path}, result {yes}.")
  IO.println s!"Pulse sweep gives {yes} after ages {path}."

private def verifyList (width : Nat) : IO Unit := do
  let xs := Dense.checklist width
  let g := (width-111)/8
  let expected := width+(if width = 0 then 0 else 5)+12*(g+1)
  unless xs.length == expected && xs.all (fun p =>
    60 ≤ p.age && p.age ≤ Dense.horizon width && p.offset < 120) do
    throw (IO.userError "Invalid checklist.")
  IO.println s!"Width {width}, {xs.length} bit tests, {g} disjoint pulse batches, {Obstruction.centers width} required centers."

def main : IO Unit := do
  for width in [0,1,110,111,118,119,127,135,8000] do verifyList width
  let trivial := Blind.Tree.sweep 118 (by decide)
  unless trivial.run (Blind.dead 118 (by decide)) == (true,[]) do
    throw (IO.userError "Expected empty family.")
  checkSweep (Blind.dead 135 (by decide)) true [61,65,69]
  for b in List.finRange 3 do
    checkSweep (Blind.pulse b.val 135 (by omega)) false ([61,65,69].take (b.val+1))
  let a := encode [⟨true,1⟩]
  let b := encode [⟨false,1⟩]
  let result := (Blind.Tree.compareTo a).run b
  unless result == (false,[60]) do throw (IO.userError "First threshold did not distinguish.")
  IO.println "Full-class comparison of two one-cell words stopped at the first query."
