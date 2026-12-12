import CVLab.FrontConstantActions
import CVLab.FrontActionSuffix

open CVLab CVLab.FrontFifth.History

private def checkFive (high : Bool) (t : Nat) (late : 28 ≤ t) : IO Nat := do
  let program ← IO.mkRef (BlockProgram.prepare (Compiled.prepare high (phaseOf t)))
  let ready ← program.get
  let blank := ready.catalog.compress (.inr ⟨0,none⟩)
  let full : CompactCode high t := .inl ⟨2*t-7,by omega⟩
  for name in List.finRange (minimumCount high t) do
    let target := fromNumber high late name
    let input := ready.constantInput target
    for start in [blank,full] do
      unless input.length ≤ 4 && ready.advance late start input == target do
        throw (IO.userError s!"Could not realize five-line constant output {name.val} at age {t}.")
  let mut observed : List Nat := []
  for length in [:2*t] do
    let short := ready.appendBlock late blank true length
    let long := ready.appendBlock late full true length
    if short == long then throw (IO.userError "An unsaturated five-line all-live action was constant")
    observed := (number high late short).val :: observed
  unless observed.eraseDups.length == 2*t do
    throw (IO.userError "Two unsaturated five-line all-live actions acted alike on the blank history")
  return 2*minimumCount high t

private def checkSix (high : Bool) (t : Nat) (late : 60 ≤ t) : IO Nat := do
  let program ← IO.mkRef (FrontSixth.History.BlockProgram.prepare
    (FrontSixth.History.Compiled.prepare high (phaseOf t)))
  let ready ← program.get
  let blank := ready.catalog.compress (.inr ⟨0,none⟩)
  let full : FrontSixth.History.CompactCode high t := .inl ⟨2*t-7,by omega⟩
  for name in List.finRange (FrontSixth.History.minimumCount high t) do
    let target := FrontSixth.History.fromNumber high name
    let input := ready.constantInput target
    for start in [blank,full] do
      unless input.length ≤ 4 && ready.advance late start input == target do
        throw (IO.userError s!"Could not realize six-line constant output {name.val} at age {t}.")
  let mut observed : List Nat := []
  for length in [:2*t] do
    let short := ready.appendBlock late blank true length
    let long := ready.appendBlock late full true length
    if short == long then throw (IO.userError "An unsaturated six-line all-live action was constant")
    observed := (FrontSixth.History.number high short).val :: observed
  unless observed.eraseDups.length == 2*t do
    throw (IO.userError "Two unsaturated six-line all-live actions acted alike on the blank history")
  return 2*FrontSixth.History.minimumCount high t

def main : IO Unit := do
  let mut checked := 0
  for t in [60,61,62,63] do
    if late : 60 ≤ t then
      for high in [false,true] do
        checked := checked+(← checkFive high (t-32) (by omega))
        checked := checked+(← checkSix high t late)
  IO.println s!"Verified {checked} constant action applications over all target history numbers, two rules, two widths and four phases, plus all unsaturated all-live shifts."
