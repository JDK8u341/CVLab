import CVLab.FrontSixthExactOneHole

open CVLab CVLab.FrontSixth.History.ActionRank.Horizon.AllAges
open Relative.Many ExactOne.Diagram.Bucket.Sliding.OneHole

private def expected : Vector Nat 5 := #v[25,25,24,26,25]

/-- Only the three inputs of the missing window are materialized here. -/
private def checkGap (l r : Nat) (c : Fin 5) : IO Unit := do
  let cut := missing l r
  let b := decode l r c
  let selected := (b cut.i).toNat + (b cut.j).toNat + (b cut.k).toNat
  let actual := FrontStream.span (cut.request.expand (read l r 93 c))
  unless actual == expected[c.val] && actual == 24+selected && cut.request.target == 25 do
    throw (IO.userError s!"Omitted window mismatch for label {c.val}.")

/-- Independent comparison against the nine global residue pairs.
    No search over entire assignments is needed. -/
private def checkPairs (l r : Nat) : IO Unit := do
  let mut labels := []
  for p in List.finRange 3 do
    for q in List.finRange 3 do
      let shared := (l+1)%3
      if (shared == p.val) == (shared == q.val) then
        let word := fun i : Index l r =>
          if i.val ≤ l+1 then i.val%3 == p.val else i.val%3 == q.val
        let c := encode l r word
        unless !labels.contains c && (List.finRange (l+1+r+2)).all
            (fun i => decode l r c i == word i) do
          throw (IO.userError "Phase choices collapsed or changed.")
        labels := c :: labels
  unless labels.length == 5 do throw (IO.userError "Expected exactly five phase pairs.")

private def small : IO Unit := do
  let sizes := [(1,1),(1,2),(2,1),(3,3),(4,8),(8,4),(32,5)]
  for (l,r) in sizes do
    checkPairs l r
    let requests := (clauses l r).map ExactOne.Clause.request
    let full := (missing l r).request :: requests
    unless requests.length == l+r do throw (IO.userError "Unexpected clause count.")
    for c in List.finRange 5 do
      let y := read l r 93 c
      let b := decode l r c
      let payload := ExactOne.payload b
      unless encode l r b == c && encode l r (ExactOne.bits y) == c &&
          verify requests (fun _ => 93) payload &&
          verify full (fun _ => 93) payload == (expected[c.val] == 25) &&
          requests.all (fun row => FrontStream.span (row.expand y) == row.target) do
        throw (IO.userError s!"Physical chain mismatch at ({l},{r}), label {c.val}.")
      checkGap l r c
  IO.println s!"{sizes.length*5} short physical assignments verified. Gap spans in label order {expected.toList}. Restoring the omitted window leaves labels 0, 1 and 4."

/-- The lengths are parameters only. Never generate the clause list,
    the vector of slots or the complete assignment at these sizes. -/
private def huge : IO Unit := do
  let l := 4*10^100+62
  let r := 2^500
  let probes := [0,1,l-1,l,l+1,l+2,l+r,l+r+1,l+r+2]
  for c in List.finRange 5 do
    let y := read l r 93 c
    let b := decode l r c
    unless encode l r b == c && encode l r (ExactOne.bits y) == c do
      throw (IO.userError "Point encoding mismatch.")
    checkGap l r c
    for j in probes do
      if ok : j < l+1+r+2 then
        let i : Index l r := ⟨j,ok⟩
        let slot := y i
        unless Relative.Universal.compile slot == 93 && slot.length ≤ 9 &&
            FrontStream.span slot == 8+(b i).toNat &&
            Relative.Universal.lift? 93 (8+(b i).toNat) == some (Dense.Layout.compile slot) do
          throw (IO.userError s!"Large physical point mismatch at {j}, label {c.val}.")
      else throw (IO.userError "Bad test address.")
  IO.println s!"{l.log2+1}- and {r.log2+1}-bit segment lengths, {probes.length*5} point replays and all five gap spans verified."

def main : IO Unit := do
  unless Relative.Universal.locate 93 == 8 && decide (Relative.Universal.RightZero 93) do
    throw (IO.userError "Invalid shared action.")
  small
  huge
