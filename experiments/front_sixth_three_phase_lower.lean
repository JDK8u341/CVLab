import CVLab.FrontSixthThreePhases

open CVLab.FrontSixth.History
open CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Reset
open CVLab.FrontFifth.History (ShortCode)
open CVLab.FrontFifth.History.ShortTail (output)

/- Experimental lower bound for nonadaptive selection of physical
   coordinates from these five rule/phase pairs only. It does not bound
   arbitrary encodings, adaptive queries or tests at other ages. -/

private inductive Source
  | dark
  | pulse (h : Fin 7) (a : Nat)
  deriving BEq, Repr

private def sources : List Source :=
  .dark :: (List.finRange 7).flatMap fun h => (bases h).map (Source.pulse h)

private def pairs : List (Bool × Fin 4) :=
  [(false,1),(false,2),(false,3),(true,1),(true,2)]

/-- The first five pairs isolate the five different rule/phase pairs.
    The remaining seven have larger, mutually disjoint difference sets. -/
private def tests : List (Source × Source) :=
  [(.pulse 4 116,.pulse 5 109), (.pulse 5 118,.dark), (.pulse 5 118,.pulse 5 120),
   (.pulse 4 116,.dark), (.pulse 4 115,.dark), (.pulse 4 109,.dark),
   (.pulse 3 109,.dark), (.pulse 2 109,.dark), (.pulse 1 109,.dark),
   (.pulse 0 109,.dark), (.pulse 4 109,.pulse 5 111), (.pulse 1 118,.pulse 1 120)]

private def code (r : Fin 4) : Source → ShortCode
  | .dark => ⟨0,none⟩
  | .pulse h a => output ⟨h,0⟩ (119+2*r.val-a)

private abbrev Window := Bool → Fin 4 → Vector Response 7

/-- Replay each width table once and share it across all 37 cases. -/
private def prepare : IO (Source → Window) := do
  let mut tables := []
  for (rule,r) in pairs do
    let saved ← IO.mkRef (rows rule r)
    let table ← saved.get
    let results := sources.map fun s =>
      (s,(packedKey r (fun j => table[j.val]) (code r s)).2)
    tables := ((rule,r),results) :: tables
  return fun s rule r =>
    match tables.lookup (rule,r) with
    | some bySource => (bySource.lookup s).getD (Vector.replicate 7 blank)
    | none => Vector.replicate 7 blank

private def lines (x : Response) : List Bool :=
  [x.1.1.1.1.1,x.1.1.1.1.2,x.1.1.1.2,x.1.1.2,x.1.2,x.2]

private structure Coordinate where
  rule : Bool
  phase : Fin 4
  offset : Fin 7
  line : Nat
  deriving BEq, Repr

/-- Examine all six lines at all seven offsets, including coordinates
    that the upper-bound reader never selects. -/
private def differences (a b : Window) : List Coordinate := Id.run do
  let mut result := []
  for (rule,r) in pairs do
    let xs := a rule r
    let ys := b rule r
    for o in List.finRange 7 do
      let left := lines xs[o.val]
      let right := lines ys[o.val]
      for ((x,y),i) in (left.zip right).zipIdx do
        if x != y then result := ⟨rule,r,o,i+1⟩ :: result
  return result.reverse

def main : IO Unit := do
  let lookup ← prepare
  let codes := sources.map fun s => sample3 (lookup s)
  unless sources.length == 37 && codes.eraseDups.length == 37 && sample3 (lookup .dark) == 0 do
    throw (IO.userError "The twelve-bit reader failed to distinguish the 36 pulses and darkness.")
  let mut used : List Coordinate := []
  let mut sizes : List Nat := []
  for ((a,b),i) in tests.zipIdx do
    unless sources.contains a && sources.contains b do
      throw (IO.userError s!"Test {i} uses an invalid source.")
    let diff := differences (lookup a) (lookup b)
    if diff.isEmpty || diff.any (fun point => used.contains point) then
      throw (IO.userError s!"Difference set {i} is empty or overlaps an earlier set.")
    if i < pairs.length then
      unless diff.map (fun point => (point.rule,point.phase)) == [pairs[i]!] do
        throw (IO.userError s!"Test {i} failed to isolate its rule/phase pair.")
    used := diff ++ used
    sizes := diff.length :: sizes
  unless tests.length == 12 && pairs.length == 5 do
    throw (IO.userError "Unexpected number of tests or rule/phase pairs.")
  IO.println s!"Checked 37 sources and 210 coordinates per source. Disjoint difference set sizes {sizes.reverse}."
  IO.println "Exactly 12 nonadaptive physical bits suffice and are necessary within the five fixed rule/phase pairs."
