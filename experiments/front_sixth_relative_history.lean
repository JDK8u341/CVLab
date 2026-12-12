import CVLab.FrontSixthRelativeFlash
import CVLab.FrontSixthRelativeHistoryLower

open CVLab CVLab.FrontSixth.History
open CVLab.FrontSixth.History.ActionRank CVLab.FrontSixth.History.ActionRank.Horizon
open CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative
open CVLab.FrontFifth.History (phaseOf canonical advancePast blankFuture)

private def tip (m : Nat) (h : Fin 7) : Input :=
  [⟨true,m⟩,⟨false,1+h.val⟩]

private def reset (n : Nat) (h : Fin 7) : Input :=
  ⟨false,1⟩ :: tip n h

/-- Evaluate the actual blocks and decode a response. The long incoming
    history uses canonical_long, so no walk through the past is needed. -/
private def answer (q : BlockProgram false t) (late : 60 ≤ t)
    (P : Nat) (_long : 7 ≤ P) (input : Input) (offset : Nat) : Response :=
  let prior : CompactCode false t := .inl ⟨min (2*t) P-7,by omega⟩
  q.catalog.decode late (q.advance late prior input) blankFuture offset

private def cone (t P : Nat) (input : Input) (offset : Nat) : Response :=
  let row := FrontPair.join (advancePast (canonical P) input) blankFuture
  let col := PeriodicColumns.sixthCone (PeriodicColumns.planarRule false) row t ((offset : Int)-t)
  (FrontFifth.readColumn col.outer,col.sixth)

/-- At Life age 63 the eight-history lower bound is already visible in
    one sixth-line coordinate. Compare both sides with independent cones. -/
private def matrix : IO Unit := do
  let init ← IO.monoNanosNow
  let held ← IO.mkRef (BlockProgram.prepare (t := 63) (Compiled.prepare false (phaseOf 63)))
  let q ← held.get
  let start ← IO.monoNanosNow
  let mut masks : List Nat := []
  for r in List.finRange 8 do
    let a := tip r.val 6
    let b := reset 0 6
    let mut mask := 0
    for (P,j) in alignments.zipIdx do
      if long : 7 ≤ P then
        let x := answer q (by decide) P long a 0
        let y := answer q (by decide) P long b 0
        unless x == cone 63 P a 0 && y == cone 63 P b 0 do
          throw (IO.userError s!"Cone mismatch for residue {r}, history {P}.")
        let hit := decide (111-r.val ≤ P ∧ P%8 = 7-r.val)
        unless x.2 == hit && !y.2 && (x != y) == hit do
          throw (IO.userError s!"Unexpected response for residue {r}, history {P}.")
        if x.2 != y.2 then mask := mask + 2^j
      else throw (IO.userError "Unexpected short history.")
    unless mask == 2^r.val do throw (IO.userError s!"Non-diagonal mask {mask}.")
    masks := mask :: masks
  let stop ← IO.monoNanosNow
  IO.println s!"Life t=63, 8x8 history matrix, sixth-line masks {masks.reverse}, 128 matching six-line cones."
  IO.println s!"Preparation {(start-init)/1000} us, matrix including cone checks {(stop-start)/1000} us."

/-- Very large ages are queried only through the compressed block program.
    All examples end in a dead cell, so the requested early offset is active. -/
private def large (m n : Nat) (h j : Fin 7) (closed : Bool) : IO Unit := do
  let a := tip m h
  let b := if closed then reset n j else tip n j
  let t := Flash.age m n
  let P := Flash.history m n
  let site := (Flash.site h).val
  let init ← IO.monoNanosNow
  let held ← IO.mkRef (BlockProgram.prepare (t := t) (Compiled.prepare false (phaseOf t)))
  let q ← held.get
  let start ← IO.monoNanosNow
  if long : 7 ≤ P then
    let x := (answer q (Flash.late m n) P long a site).2
    let y := (answer q (Flash.late m n) P long b site).2
    unless x && !y && FrontStream.span a != FrontStream.span b do
      throw (IO.userError s!"Missing different-width separation at age {t}.")
    let stop ← IO.monoNanosNow
    let pair := if closed then "tip/reset" else "tip/tip"
    IO.println s!"{pair} widths {FrontStream.span a}, {FrontStream.span b}, t={t}, P={P}, offset {site}: {x}, {y}. Preparation {(start-init)/1000} us, two queries {(stop-start)/1000} us."
  else throw (IO.userError "Expected a long incoming history.")

/-- Keep the age tied to the tip only. A lit reset makes the adaptive
    test move to the adjacent history, leaving the tip dark. -/
private def bounded (m n : Nat) (h j : Fin 7) : IO Unit := do
  let a := tip m h
  let b := reset n j
  let t := Flash.age m m
  let site := (Flash.site h).val
  let init ← IO.monoNanosNow
  let held ← IO.mkRef (BlockProgram.prepare (t := t) (Compiled.prepare false (phaseOf t)))
  let q ← held.get
  let start ← IO.monoNanosNow
  let choice ← IO.mkRef (Flash.choose m n h j)
  let P ← choice.get
  let chosen ← IO.monoNanosNow
  if long : 7 ≤ P then
    let x := (answer q (Flash.late m m) P long a site).2
    let y := (answer q (Flash.late m m) P long b site).2
    unless !x && y && P == Flash.adjacent m && alignments.contains P do
      throw (IO.userError s!"Expected a lit reset and a switch of history at t={t}.")
    let stop ← IO.monoNanosNow
    IO.println s!"Bounded tip/reset t={t}, P={P}, offset {site}: {x}, {y}. Preparation {(start-init)/1000} us, choice {(chosen-start)/1000} us, two queries {(stop-chosen)/1000} us."
  else throw (IO.userError "Expected a long incoming history.")

def main : IO Unit := do
  matrix
  let m := 2^80+5
  large m (m-1) 4 4 false
  large m m 4 2 false
  large m (2^96+7) 4 3 true
  bounded m (2^96+7) 4 3
