import CVLab.DelayedBlockRectangleAdaptive

open CVLab CVLab.DelayedBlocks CVLab.DelayedBlocks.Dense CVLab.DelayedBlocks.Dense.Named
open LifeHistory LifeHistory.RectangleCover

-- This oracle states the physical placement and all three patterns literally.
-- It does not call the atlas, lane decoder, clock encoder, or probe constructors.
private def place (high : Bool) (i : Nat) (offset : Point) : Point :=
  (offset.1, offset.2 + (if high then 33 else 36) * (i : Int))

private def cells : Nat → List Point
  | 0 => [(0,2),(1,2),(2,2),(3,2)]
  | 1 => [(1,1),(1,2),(1,3),(2,1),(2,2),(2,3)]
  | _+2 => [(0,2),(1,1),(1,3),(2,1),(2,3),(3,2)]

private def physical (high : Bool) (names : List Nat) (t : Nat) : List Point :=
  names.flatMap fun i => (cells t).map (place high i)

private def probes (high : Bool) (n : Nat) : List Point :=
  (List.range n).flatMap fun i => [place high i (0,2),place high i (1,2)]

-- Only the bounded named payloads are enumerated in this cross-check.
private def checkWidth (high : Bool) (atlas : Atlas high) (n : Nat) : IO Nat := do
  let sites := probes high n
  let mut fingerprints : List (List Bool) := []
  for word in List.finRange (2^n) do
    let names := (List.range n).filter word.val.testBit
    let a := RuleCapacity.wordSlice word
    let seed := finitePattern (physical high names 0)
    for phase in [:3] do
      let oracle := finitePattern (physical high names phase)
      let expected := sites.map oracle
      let ordinary := sites.map (evolve (rule high) phase seed)
      let decoded := windowRuleAxis atlas a phase sites
      let pairs := (List.finRange n).map fun i => probePair high i oracle
      let code := (List.finRange n).map fun i => phasePair (word.val.testBit i.val) phase
      unless decoded == expected && ordinary == expected && pairs == code &&
          (pairs.flatMap fun (x,y) => [x,y]) == expected do
        throw (IO.userError s!"physical fingerprint mismatch at width {n}, word {word}, time {phase}, rule {high}")
      fingerprints := decoded :: fingerprints
  let count := fingerprints.eraseDups.length
  unless count == 1+3*(2^n-1) do throw (IO.userError s!"fingerprint count {count} at width {n}")
  -- At every coordinate, search the three actual singleton phases for a
  -- nonblank full transcript that agrees with darkness after this deletion.
  let blank := windowRuleAxis atlas (⟨[]⟩ : Slice n) 0 sites
  unless blank == List.replicate (2*n) false do throw (IO.userError "unexpected blank fingerprint")
  for i in List.finRange n do
    let a := singleton i
    for side in [:2] do
      let k := 2*i.val+side
      let witnesses := (List.range 3).filter fun phase =>
        let row := windowRuleAxis atlas a phase sites
        row != blank && row.eraseIdx k == blank.eraseIdx k
      unless witnesses == [if side == 0 then 2 else 1] do
        throw (IO.userError s!"singleton ambiguity at width {n}, lane {i}, probe {side}, rule {high}: {witnesses}")
  return count

-- Identify all standard addresses by arithmetic. Filtering the complete finite
-- live support of a singleton visits at most six cells for this huge width.
private def isProbe (high : Bool) (n : Nat) (p : Point) : Bool :=
  let stride : Int := if high then 33 else 36
  (p.1 == 0 || p.1 == 1) && p.2 % stride == 2 && 0 ≤ p.2 && p.2 / stride < (n : Int)

private def sparseDeletion (high : Bool) (atlas : Atlas high) : IO Unit := do
  let n := 10^18+3
  let last : Fin n := ⟨n-1,by decide⟩
  let a := singleton last
  let dark : Slice n := ⟨[]⟩
  let sampled := [0,1,n/2,n-2,n-1].flatMap fun j => [place high j (0,2),place high j (1,2)]
  for (offset,phase) in ([((0,2),2),((1,2),1)] : List (Point × Nat)) do
    let missing := place high last.val offset
    let live := physical high [last.val] phase
    unless live.filter (isProbe high n) == [missing] do
      throw (IO.userError "full sparse physical support intersects another standard probe")
    let observed := windowRuleAxis atlas a phase sampled
    let survivors := sampled.erase missing
    unless observed == sampled.map (· == missing) &&
        windowRuleAxis atlas a phase survivors == windowRuleAxis atlas dark 0 survivors do
      throw (IO.userError "sparse output disagrees with the missing probe construction")

-- Each offset is dark in the indicated phase and live in the other two.
private def missesPhase : Nat → Point
  | 0 => (1,1)
  | 1 => (0,2)
  | _+2 => (1,2)

private inductive ThreeState where
  | scan (index observed : Nat)
  | fill (observed phase : Nat)
  | secondSingleton
  | done (word phase : Nat)

-- Once the phase is known, only the first-round bit at that name is missing.
private def fillBlind (high : Bool) (observed phase : Nat) :
    Sum (Nat × Nat) (Point × (Bool → ThreeState)) :=
  .inr (place high phase (missesPhase ((phase+1)%3)), fun on =>
    .done (if on then observed+2^phase else observed) phase)

private def threePolicy (high : Bool) : AdaptiveCellQueries.Policy ThreeState (Nat × Nat) where
  start := .scan 0 0
  next
    | .done word phase => .inl (word,phase)
    | .fill seen phase => fillBlind high seen phase
    | .secondSingleton =>
      .inr (place high 1 (missesPhase 2), fun on => if on then .done 2 1 else .done 4 2)
    | .scan i seen =>
      if i < 3 then
        .inr (place high i (missesPhase i), fun on => .scan (i+1) (if on then seen+2^i else seen))
      else if seen == 0 then
        -- The nonempty promise leaves precisely one active name at its blind phase.
        .inr (place high 0 (missesPhase 1), fun on => if on then .done 1 0 else .secondSingleton)
      else
        match (List.range 3).filter (fun j => !seen.testBit j) with
        | [phase] => fillBlind high seen phase
        | _ =>
          let lit := ((List.range 3).find? seen.testBit).getD 0
          let one := (lit+1)%3
          let two := (lit+2)%3
          .inr (place high lit (missesPhase one), fun on => .fill seen (if on then two else one))

private def checkThree (high : Bool) : IO (Nat × Nat) := do
  let policy := threePolicy high
  let mut four := 0
  let mut five := 0
  for word in [1:8] do
    let names := (List.range 3).filter word.testBit
    let seed := finitePattern (physical high names 0)
    for phase in [:3] do
      let oracle := finitePattern (physical high names phase)
      let (visits,answer) := AdaptiveCellQueries.trace policy oracle policy.start 5
      let ordinary := AdaptiveCellQueries.trace policy (evolve (rule high) phase seed) policy.start 5
      let visible := (names.erase phase).length
      let depth := if visible == 2 || (visible == 0 && phase == 0) then 4 else 5
      unless answer == some (word,phase) && visits.length == depth && ordinary == (visits,answer) do
        throw (IO.userError s!"adaptive recovery failed for word {word}, phase {phase}, rule {high}, trace {visits}, answer {answer}")
      if visits.length == 4 then four := four+1 else five := five+1
  unless (four,five) == (7,14) do throw (IO.userError "unexpected path length distribution")
  return (four,five)

private def checkFullPolicy (high : Bool) : IO Nat := do
  let policy := ProbeComplexity.identifyPolicy high 3
  let standard := probes high 3
  -- Cover all three templates and their immediate margins, plus sites outside the layout.
  let box := (List.range 6).flatMap fun (x : Nat) =>
    (List.range 5).map fun (y : Nat) => ((x : Int)-1,(y : Int))
  let addresses := (List.range 3).flatMap (fun i => box.map (place high i)) ++
    [(-100,-100),place high 3 (0,2), (1,20)]
  let short := AdaptiveCellQueries.trace policy (fun _ => false) policy.start 5
  unless short.1 == standard.take 5 && short.2.isNone do
    throw (IO.userError "fixed policy did not exhaust a five-query budget on the dark plane")
  for word in [:8] do
    let names := (List.range 3).filter word.testBit
    let seed := finitePattern (physical high names 0)
    for phase in [:3] do
      let direct := evolve (rule high) phase seed
      let (visits,answer) := AdaptiveCellQueries.trace policy direct policy.start 6
      let some restored := answer | throw (IO.userError "six-query policy returned no decoder")
      let expected := addresses.map (finitePattern (physical high names phase))
      unless visits == standard && addresses.map restored == expected && addresses.map direct == expected do
        throw (IO.userError s!"fixed policy failed for word {word}, phase {phase}, rule {high}")
  return 24*addresses.length

private def runRule (high : Bool) (atlas : Atlas high) : IO Unit := do
  let mut counts := []
  for n in [:7] do counts := counts ++ [← checkWidth high atlas n]
  sparseDeletion high atlas
  let (four,five) ← checkThree high
  let decoded ← checkFullPolicy high
  let name := if high then "HighLife" else "Life"
  IO.println s!"{name}: distinct full fingerprints for widths 0 through 6: {counts}; all 42 single deletions have singleton witnesses"
  IO.println s!"{name}: width {10^18+3}, each of the two omissions at the last name hides a singleton from every surviving standard probe"
  IO.println s!"{name}: identified all 21 promised nonempty three-name planes; {four} paths read four cells and {five} paths read five"
  IO.println s!"{name}: fixed policy read all six expected addresses on 24 word/phase inputs, matched {decoded} decoded cells and exhausted the five-query dark budget"

def main : IO Unit := do
  runRule false (Atlas.build false)
  runRule true (Atlas.build true)
