import CVLab.DelayedBlockPromisedQueries

open CVLab CVLab.DelayedBlocks CVLab.DelayedBlocks.Dense CVLab.DelayedBlocks.Dense.Named
open LifeHistory LifeHistory.RectangleCover AdaptiveCellQueries

-- Physical oracle independent of the probe/label code and the atlas lookup.
private def place (high : Bool) (i : Nat) (p : Point) : Point :=
  (p.1, p.2 + (if high then 33 else 36) * (i : Int))

private def shape : Nat → List Point
  | 0 => [(0,2),(1,2),(2,2),(3,2)]
  | 1 => [(1,1),(1,2),(1,3),(2,1),(2,2),(2,3)]
  | _+2 => [(0,2),(1,1),(1,3),(2,1),(2,3),(3,2)]

private def reference (high : Bool) (names : List Nat) (time : Nat) : Config :=
  finitePattern (names.flatMap fun i => (shape time).map (place high i))

-- Every possibly live position, margins on each name, a hole between names,
-- a negative coordinate and a position just outside the declared axis.
private def outputSites (high : Bool) (n : Nat) : List Point :=
  let box := (List.range 6).flatMap fun (x : Nat) =>
    (List.range 5).map fun (y : Nat) => ((x : Int)-1,(y : Int))
  (List.range n).flatMap (fun i => box.map (place high i)) ++
    [(-100,-99),(1,20),place high n (1,2)]

private def selected {n : Nat} (names : List Nat) : Slice n :=
  ⟨((List.finRange n).filter fun i => names.contains i.val).flatMap fun i => (singleton i).runs⟩

-- At width zero there are no promised inputs. Every larger small width tests
-- every nonzero word, each of its three phases, and an independent late clock.
private def checkCase (high : Bool) (atlas : Atlas high) (n budget : Nat) (policy : Policy S Config)
    (names : List Nat) (time : Nat) (sites : List Point) : IO Nat := do
  let expected := reference high names time
  let (visits,plane) := AdaptiveCellQueries.trace policy expected policy.start budget
  let some restored := plane | throw (IO.userError s!"no answer within {budget} visits at width {n}, names {names}, time {time}")
  -- These extra reads inspect the returned decoder, after the policy has
  -- finished. They do not give the policy further accesses to the input.
  let markers := (List.range n).flatMap fun i => [place high i (0,2),place high i (1,2)]
  let result := answersLabel n (markers.map restored)
  let knownWord : Nat := (names.map fun j => 2^j).sum
  unless (RuleCapacity.labelWord result).val == knownWord &&
      RuleCapacity.labelTime result == min time 2 do
    throw (IO.userError s!"clock or mask mismatch at width {n}, input {names}, time {time}")
  unless sites.map restored == sites.map expected &&
      windowRuleAxis atlas (selected (n := n) names) time visits == visits.map expected do
    throw (IO.userError "recovered plane or physical probe response does not match the finite reference")
  if time ≤ 2 then
    let direct := evolve (rule high) time (reference high names 0)
    let (replayed,answer) := AdaptiveCellQueries.trace policy direct policy.start budget
    let some f := answer | throw (IO.userError "direct evolution exhausted the budget")
    unless replayed == visits && sites.map f == sites.map expected do
      throw (IO.userError "direct evolution took a different trace or returned a different plane")
  return visits.length

private def checkSmall (high : Bool) (atlas : Atlas high) (n budget : Nat)
    (policy : Policy S Config) : IO Unit := do
  let target := if n < 3 then 2*n else 2*n-1
  unless budget == target do throw (IO.userError s!"unexpected budget {budget} at width {n}")
  let sites := outputSites high n
  let mut count := 0
  let mut shortest := budget
  let mut longest := 0
  for word in [1:2^n] do
    let names := (List.range n).filter word.testBit
    for time in [0,1,2,10^24+13] do
      let depth ← checkCase high atlas n budget policy names time sites
      shortest := min shortest depth
      longest := max longest depth
      count := count+1
  unless count == 4*(2^n-1) && longest == target do throw (IO.userError "small width coverage or worst case")
  if n == 0 then
    IO.println "width 0: zero nonempty words"
  else
    IO.println s!"width {n}: {count} word/clock trials, actual visits {shortest}..{longest}, budget {budget}"

-- Use a sparse finite support as the live oracle. Construct the policy once,
-- then time just its actual trace (oracle and policy work included).
-- The physical verification and plane decoding are outside the timing section.
@[noinline] private def checkWide (high : Bool) (atlas : Atlas high) (n budget : Nat)
    (makePolicy : Unit → Policy S Config) : IO Unit := do
  let t₀ ← IO.monoNanosNow
  let policy := makePolicy ()
  let t₁ ← IO.monoNanosNow
  let sites := outputSites high n
  IO.println s!"width {n}: construct promised policy {t₁-t₀} ns"
  for names in [[0,2,n-3,n-1],[n-3],[n-2],[n-1]] do
    let time := 10^40+1
    let expected := reference high names time
    let start ← IO.monoNanosNow
    let (queries,answer) := AdaptiveCellQueries.trace policy expected policy.start budget
    let finished ← IO.monoNanosNow
    let depth ← checkCase high atlas n budget policy names time sites
    unless answer.isSome && depth == queries.length do throw (IO.userError "large trace did not replay")
    IO.println s!"width {n}, names {names}: {depth} visits, trace {(finished-start)/1000} μs, {sites.length} output checks"

private def runRule (high : Bool) : IO Unit := do
  let name := if high then "HighLife" else "Life"
  IO.println name
  let atlas := Atlas.build high
  for n in [:7] do
    checkSmall high atlas n (ProbeComplexity.promisedBudget n) (ProbeComplexity.promisedPolicy high n)
  let n := 97
  checkWide high atlas n (ProbeComplexity.promisedBudget n) (fun () => ProbeComplexity.promisedPolicy high n)

def main : IO Unit := do
  runRule false
  runRule true
