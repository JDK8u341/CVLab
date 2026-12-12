import CVLab.FrontSixthChecked
import CVLab.FrontSixthModularGraph
import CVLab.FrontSixthRelativeMultiplicity
import CVLab.FrontSixthCutoffFormula

open CVLab CVLab.FrontSixth.History CVLab.FrontSixth.History.ActionRank
open CVLab.FrontSixth.History.ActionRank.Horizon.AllAges
open CVLab.SharedProgram
open Relative.Universal

private def literal (bit : Bool) (n : Nat) : Program (ActionProgram.Op false 60) [] .action :=
  .node (.block bit n) .nil (.ret .here)

private def testFields : IO Unit := do
  let mut runs := 0
  let mut outside := 0
  for M in [:20] do
    let k := Side.count M
    have pos : 0 < k := Nat.succ_pos _
    for w in [:M+3] do
      for bit in [false,true] do
        let a : Input := [⟨bit,w⟩]
        let p := Checked.compileNode M a
        let pair := ModularGraph.evaluate k pos (literal bit w)
        unless pair.1 == p.1 && pair.2.val == w%k && Checked.read p == Checked.check M w do
          throw (IO.userError "Incorrect width or overflow.")
        if w ≤ M then
          unless ModularGraph.recover pair == w &&
              lift? pair.1 (ModularGraph.recover pair) == some (Dense.Layout.compile a) do
            throw (IO.userError "Incorrect promised recovery.")
          runs := runs+1
        else
          outside := outside+1
  IO.println s!"{runs} promised widths recovered. Checked field rejected {outside} overflows."
  for M in [7,8,9,15,8000,8704] do
    let k := Side.count M
    IO.println s!"M={M}, promised alphabet {k}, checked alphabet {Side.count (M+1)}."
  let a := Checked.compileNode 15 [⟨false,8⟩]
  let b := Checked.compileNode 15 [⟨false,16⟩]
  unless a.1 == b.1 && 8 % Side.count 15 == 16 % Side.count 15 &&
      Checked.read a == some 8 && Checked.read b == none do
    throw (IO.userError "Expected the promised service to alias 8 and 16.")

private def testProducts : IO Unit := do
  let huge := 4*10^100+62
  let inputs : List Input := [[],[⟨false,1⟩],[⟨true,1⟩],[⟨false,8⟩],
    [⟨true,6⟩,⟨false,1⟩],[⟨false,5⟩,⟨true,121⟩,⟨false,2⟩],[⟨false,huge⟩]]
  for M in [0,7,8,15,128,huge] do
    for a in inputs do
      let p := Checked.compileNode M a
      for b in inputs do
        unless Checked.join p (Checked.compileNode M b) == Checked.compileNode M (a++b) do
          throw (IO.userError "Saturated composition failed.")
      for n in [0,1,2,7,8,huge] do
        let r := Checked.repeatNode p n
        unless r == Checked.pack M (Dense.Layout.power (Dense.Layout.compile a) n) &&
            Checked.read r == Checked.check M (n * FrontStream.span a) do
          throw (IO.userError "Saturated power failed.")
  IO.println "Checked 294 joins and 252 powers, including a 335-bit exponent and empty powers."

private def testCutoff : IO Unit := do
  for k in [0,1,2,3,4,5,8] do
    let z := compile (cutoffWitness k)
    unless powerCutoff z == some k do throw (IO.userError "Missing cutoff.")
  for z in [:160] do
    let k := powerCutoff z
    unless k == cutoffFast z do throw (IO.userError "Closed form disagrees with power probes.")
    let values := (Array.range 11).map (power z)
    for m in [:11] do
      for n in [:11] do
        let answer := match k with
          | none => m == n
          | some v => min m v == min n v
        unless (values[m]! == values[n]!) == answer do throw (IO.userError "Wrong cutoff.")
  for d in [7,8] do
    let input : Input := [⟨true,10^100⟩,⟨false,d⟩]
    let k := if d == 7 then 2 else 1
    unless inputCutoff input == some k && cutoffFast (compile input) == some k do
      throw (IO.userError "Large leading run changed the cutoff.")
  IO.println "All seven finite cutoffs and 19360 power comparisons passed."

private def testGraphs : IO Unit := do
  let z := compile [⟨false,8⟩]
  let u := minimalLayout z
  let some x := Relative.Multiplicity.solve? (Relative.Multiplicity.independent false 60)
      (.cons u .nil) z 17 | throw (IO.userError "Independent slots rejected.")
  unless distance x == 9 && distance u == 8 &&
      (Relative.Multiplicity.solve? (ActionProgram.double false 60 1) .nil z 17).isNone do
    throw (IO.userError "Shared input identity lost.")
  for e in [0,1,4,128,334] do
    let scale := 2^e
    let g := ActionProgram.double (Γ := []) false 60 e
    let plan := Relative.Multiplicity.plan g .nil
    let some w := plan.solve? z (10*scale) | throw (IO.userError "Stride failed.")
    unless plan.constant == 0 && plan.uses == scale && distance w == 10 &&
        (e == 0 || (plan.solve? z (10*scale+1)).isNone) do
      throw (IO.userError "Stride or placement mismatch.")
    let M := 10*scale
    let code := ModularGraph.evaluate (Side.count M) (Nat.succ_pos _) ((literal false 10).bind g)
    unless code.1 == z && code.2.val == M % (Side.count M) && ModularGraph.recover code == M do
      throw (IO.userError "Modular graph failed.")
  IO.println "Independent 9+8 accepted, shared 17 rejected. Five strides through 2^334 verified."

def main : IO Unit := do
  testFields
  testProducts
  testCutoff
  testGraphs
