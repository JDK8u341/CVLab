import CVLab.FrontSixthAgeObstruction
import CVLab.FrontSixthCutRead

open CVLab CVLab.FrontSixth.History
open CVLab.FrontSixth.History.ActionRank.Horizon.AllAges
open Obstruction
open CVLab.FrontFifth.History (phaseOf advancePast blankFuture)
open CVLab.FrontFifth.History.ShortTail (profiles output)

private def sample (b : Nat) (i : Fin 3) (on : Bool) : Word :=
  specimen b i (width := 128+8*b) (by unfold center; omega) on

/-- A direct physical cone at the designated age and rule, for each
    side of each of the three pairs of width 128. -/
private def cones : IO Unit := do
  for i in List.finRange 3 do
    let v := center 0 i
    let rule := signalRule i
    have late : 60 ≤ v := by unfold v center; omega
    let prepared ← IO.mkRef (BlockProgram.prepare (t := v) (Compiled.prepare rule (phaseOf v)))
    let q ← prepared.get
    let blank := q.catalog.encode blankFuture
    for on in [false,true] do
      let w := sample 0 i on
      let row := FrontPair.join (advancePast blankFuture w.replay) blankFuture
      let col := PeriodicColumns.sixthCone (PeriodicColumns.planarRule rule) row v (-(v : Int))
      unless w.width == 128 && FrontStream.span w.replay == w.width && col.sixth == on &&
          w.cut q late blank false == (FrontFifth.readColumn col.outer,col.sixth) do
        throw (IO.userError s!"Direct cone mismatch for age {v}, flag {on}.")
  IO.println "Width 128, six direct cones confirmed the sixth-line bits at HighLife 61 and Life 62 and 63."

/-- Check all three pairs in the same large-age program. Both input
    histories and the bit at the cut vary independently. -/
private def comparePairs (b : Nat) (q : BlockProgram rule v) (late : 60 ≤ v) : IO Nat := do
  let codes : List (CompactCode rule v) :=
    [q.catalog.compress (.inr ⟨0,none⟩),.inl ⟨0,by omega⟩,.inl ⟨2*v-7,by omega⟩]
  let mut hits := 0
  for i in List.finRange 3 do
    let a := sample b i false
    let z := sample b i true
    let target := v == center b i && rule == signalRule i
    if target then hits := hits+1
    for code in codes do
      let first := a.apply q late code
      let second := z.apply q late code
      unless first == q.advance late code a.replay && second == q.advance late code z.replay &&
          (first != second) == target do
        throw (IO.userError s!"Action mismatch at {v}, HighLife {rule}, pair {i.val}.")
      for bit in [false,true] do
        let left := a.cut q late code bit
        let right := z.cut q late code bit
        if target then
          unless !left.2 && right.2 do throw (IO.userError "Lost the distinguishing sixth-line bit.")
        else
          unless left == right do throw (IO.userError "Unexpected response outside the sole hit.")
  return hits

private def large : IO Unit := do
  let b := 10^100
  let mut hits := 0
  for rule in [false,true] do
    for j in [:9] do
      let v := 4*b+60+j
      have late : 60 ≤ v := by unfold v; omega
      let prepared ← IO.mkRef (BlockProgram.prepare (t := v) (Compiled.prepare rule (phaseOf v)))
      hits := hits + (← comparePairs b (← prepared.get) late)
  unless hits == 3 do throw (IO.userError "Expected exactly three distinguishing rule-age pairs.")
  IO.println s!"{Nat.log2 (4*b+60)+1}-bit ages, nine ages and both rules. Three hits and 51 misses, 162 history pairs and 324 cut comparisons."

private def six (r : Response) : Nat :=
  r.2.toNat + 2*r.1.2.toNat + 4*r.1.1.2.toNat + 8*r.1.1.1.2.toNat +
    16*r.1.1.1.1.2.toNat + 32*r.1.1.1.1.1.toNat

/-- Finite exploratory search at width 248. Check whether erasing *all*
    phase-zero ages makes a new collision among resets with m in
    [108,239]. Each fixed-length digit contains both rules' full seven
    early responses. The final live count is retained explicitly. -/
private def searchPhaseZero : IO Unit := do
  let mut table : Array Nat := #[]
  for r in List.finRange 4 do
    let lt ← IO.mkRef (rows false r)
    let ht ← IO.mkRef (rows true r)
    let life ← lt.get
    let high ← ht.get
    for shape in profiles do
      for d in [:16] do
        let code := output shape d
        let l := packedKey r (fun w => life[w.val]) code
        let h := packedKey r (fun w => high[w.val]) code
        let digit := (l.2.toList ++ h.2.toList).foldl (fun x a => 64*x+six a) 0
        table := table.push digit
  -- Local version. For v divisible by four, put x=min(19,2*v+3-m).
  -- Only the Life signatures at v+1 and v+2 enter this lookup.
  let mut localMap : Std.HashMap Nat Nat := {}
  for (shape,index) in profiles.zipIdx do
    for x in [:20] do
      let pair := fun r d => table[(r*profiles.length+index)*16+min 15 d]!
      let first := pair 1 (x-2) >>> 42
      let second := pair 2 x >>> 42
      let expected := pair 0 (x-4)
      let key := (shape.2.val <<< 84) + (first <<< 42) + second
      if let some old := localMap[key]? then
        unless old == expected do
          throw (IO.userError s!"Two Life signatures split at profile {index}, x={x}.")
      else localMap := localMap.insert key expected
  IO.println s!"Local search, {20*profiles.length} reset parameters and {localMap.size} pairs of Life signatures at the next two ages. Neither rule split a pair at phase 0."
  let mut seen : Std.HashMap Nat Nat := {}
  let mut tested := 0
  for (shape,index) in profiles.zipIdx do
    for m in [108:240] do
      let mut nonzero := shape.2.val
      let mut phaseZero := 0
      for v in [60:130] do
        let r := (phaseOf v).val
        let off := min 15 (2*v-1-m)
        let digit := table[(r*profiles.length+index)*16+off]!
        if r == 0 then phaseZero := (phaseZero <<< 84)+digit
        else nonzero := (nonzero <<< 84)+digit
      if let some prior := seen[nonzero]? then
        unless prior == phaseZero do
          throw (IO.userError s!"Phase-zero separation found at profile {index}, m={m}.")
      else seen := seen.insert nonzero phaseZero
      tested := tested+1
  IO.println s!"Phase-zero search, {tested} reset descriptions, {seen.size} classes retained on phases 1 to 3. No extra split at phase 0 for ages 60 through 129 in this sample."

def main : IO Unit := do
  cones
  large
  searchPhaseZero
