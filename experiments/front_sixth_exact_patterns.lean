import CVLab.FrontSixthExactPatterns

open CVLab CVLab.FrontSixth.History.ActionRank.Horizon.AllAges
open Relative.Many Relative.Many.ExactOne
open Patterns (patterns single probe)
open Relative
open CVLab.FrontSixth.History.ActionRank (Input)

private def triple : Clause 4 := ⟨0,1,2⟩

private def localCases : IO Unit := do
  let one := patterns triple [0]
  let two := patterns triple [0,1]
  let three := patterns triple [0,1,2]
  unless patterns triple [] == [none] && one == [some 0,none] &&
      two == [some 0,some 1,none] && three == [some 0,some 1,some 2] &&
      patterns triple [0,0,0] == one && patterns triple [1,0,1] == two do
    throw (IO.userError "Projection changed the set of exposed true identities.")
  for c in ([⟨0,0,1⟩,⟨0,1,0⟩,⟨1,0,0⟩] : List (Clause 4)) do
    unless patterns c [0,1] == [some 1] && patterns c [0,0] == [none] do
      throw (IO.userError "A repeated operand was treated as two independent variables.")
  unless (patterns (⟨1,1,1⟩ : Clause 4) [1]).isEmpty do
    throw (IO.userError "Three references to one variable cannot sum to one.")
  let n := 10^40
  let last : Fin n := ⟨n-1,by unfold n; decide⟩
  unless patterns ⟨last,0,1⟩ [last,last,0] == [some last,some 0,none] do
    throw (IO.userError "Large sparse variable identity changed.")
  IO.println s!"Distinct exposed identities 1, 2, 3 gave {one.length}, {two.length}, {three.length} patterns. Repeated ports, repeated operands and sparse identities passed."

/-- Check the width verifier against the actual expanded blocks. The given
    physical witnesses are reused across all continuation requests. -/
private def check {n : Nat} (z placed : Nat) (x : Fin n → Input)
    (p : Payload n 1) (c : Clause n) (want : Bool) : IO Unit := do
  let r := c.request
  let actual := r.expand x
  unless (FrontStream.span actual == 25) == want &&
      verify [r] (fun _ => z) p == want && r.relative (fun _ => z) == z do
    throw (IO.userError "Physical width, relative code or certificate check failed.")
  if want && Dense.Layout.compile actual != placed then
    throw (IO.userError "A satisfied request changed the common placement code.")

private def physical : IO Unit := do
  let z := Universal.compile [⟨false,8⟩]
  unless decide (Universal.RightZero z) && Universal.locate z == 8 do
    throw (IO.userError "The selected code is not an eight-site reset.")
  let some placed := Universal.lift? z 25 | throw (IO.userError "No placement for target 25.")
  let mut masks : List Nat := []
  for i in ([0,1,2] : List (Fin 4)) do
    let b := single i
    let p := payload b
    let saved := Vector.ofFn (materialize (fun _ => z) p)
    let x := fun j : Fin 4 => saved[j.val]
    for j in List.finRange 4 do
      unless Universal.compile (x j) == z && bits x j == b j do
        throw (IO.userError "A physical input changed its identity or assigned bit.")
    check z placed x p triple true
    let projection := Patterns.encode [0,1] (bits x)
    let mut mask := 0
    for j in ([0,1] : List (Fin 4)) do
      let wanted := projection == some j
      check z placed x p (probe j 3) wanted
      if wanted then mask := mask + 2^j.val
    masks := mask :: masks
  unless masks.reverse == [1,2,0] do throw (IO.userError "Lost a continuation distinction.")
  IO.println s!"Three physical witnesses share relative code {z} and placement {placed}. Two probe answers per witness gave masks {masks.reverse}."

/-- Only one constructed history and one packed label. Each of the 256
    probes is checked against the original assignment on its three slots. -/
private def large : IO Unit := do
  let k := 128
  let w := fun i : Fin k => (⟨(7*i.val+2)%3,by omega⟩ : Fin 3)
  let clauses := Patterns.Family.history w
  let saved ← IO.mkRef (Patterns.Family.store clauses)
  let label ← saved.get
  let direct := (List.finRange k).foldl (fun r i => 3*r+(w i).val) 0
  unless clauses.length == 256 && label.val == direct && label.val.log2+1 == 203 do
    throw (IO.userError "Ternary packing or group order changed.")
  let b := Patterns.Family.assignment w
  let mut queries := 0
  let mut yes := 0
  for i in List.finRange k do
    for d in List.finRange 2 do
      let q := Patterns.Family.query i d
      let hit := Patterns.Family.answer label i d
      let sum := (b q.i).toNat + (b q.j).toNat + (b q.k).toNat
      unless hit == (sum == 1) && hit == (w i == d.castSucc) do
        throw (IO.userError s!"Continuation mismatch at group {i}, port {d}.")
      queries := queries+1
      if hit then yes := yes+1
  unless queries == 256 && yes == 85 do throw (IO.userError "Unexpected continuation count.")
  IO.println s!"{k} disjoint groups, {clauses.length} clauses. One {label.val.log2+1}-bit label. All {queries} external queries matched, {yes} accepted."

def main : IO Unit := do
  localCases
  physical
  large
