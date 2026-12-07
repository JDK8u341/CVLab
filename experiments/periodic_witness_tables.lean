import CVLab.PeriodicInterfacePreimage

open CVLab CVLab.PeriodicColumns CVLab.PeriodicColumns.FrontierPreimage

private def fixturePins : List (Reading 11) :=
  [11,0,1,2,3,4,5].flatMap fun (lane : Fin 12) =>
    (([-1,0,1] : List Int).filter fun row => !((lane.val == 1 || lane.val == 3) && row == 0)).map fun row =>
      ⟨row,lane,0,((lane.val == 11 || lane.val == 5) && row != 0) || (lane.val == 2 && row == -1)⟩

private def target (mask : Nat) : List (Reading 11) :=
  [⟨0,0,1,mask.testBit 0⟩,⟨0,2,1,mask.testBit 1⟩,⟨0,4,1,mask.testBit 2⟩]

private def withPins (tree : ReadingTree p) (pins : List (Reading p)) : ReadingTree p :=
  match pins with
  | [] => tree
  | first::rest => .join tree (rest.foldl (fun prior q => .join prior (.leaf q)) (.leaf first))

private def tree (mask : Nat) : ReadingTree 11 :=
  let a : Reading 11 := ⟨0,0,1,mask.testBit 0⟩
  let b : Reading 11 := ⟨0,2,1,mask.testBit 1⟩
  let c : Reading 11 := ⟨0,4,1,mask.testBit 2⟩
  let observations := ReadingTree.join (.leaf a) (.join (.leaf b) (.leaf c))
  withPins observations fixturePins

private def pin (mask : Nat) (point : Point) : Bool :=
  if point == (1,0) then mask.testBit 0
  else if point == (3,0) then mask.testBit 1
  else mask.testBit 2

private def source (configuration : Config) : Config :=
  place (p := 11) fun y lane =>
    let point : Point := (lane.val,y)
    if point == (1,0) || point == (3,0) then configuration point
    else ((fixturePins.find? fun q => q.site == point).map Reading.value).getD false

private def agrees (rule : Rule) (requests : List (Reading p)) (seed : Config) : Bool :=
  requests.all fun q => evolve rule q.age seed q.site == q.value

private def verify (rule : LocalPolynomialRule r) : IO Unit := do
  let expose : List Point := [(3,0),(1,0),(9,40),(1,0)]
  let mut checks := 0
  for mask in List.range 8 do
    let plan := tree mask
    unless plan.boundary rule expose == [(1,0),(3,0)] do
      throw (IO.userError "the tree boundary retained an unused or duplicate coordinate")
    let prepared := plan.prepare rule expose
    let limit := (plan.clauses rule).witnessTableBudget (plan.boundary rule expose)
    unless prepared.work.rows == limit.rows && prepared.work.attempts ≤ limit.attempts do
      throw (IO.userError "preparation counters disagreed with the structural bounds")
    for bits in List.range 8 do
      let exact := agrees r (target mask) (source (pin bits))
      let found := plan.decode rule expose prepared (pin bits)
      unless found.isSome == exact do
        throw (IO.userError s!"boundary key {bits} gave the wrong admission decision for target {mask}")
      if let some grid := found then
        unless agrees r plan.requests grid && grid (1,0) == (pin bits (1,0)) && grid (3,0) == (pin bits (3,0)) &&
            grid (-11,0) == grid (1,0) do
          throw (IO.userError "the decoded witness lost a shared or wrapped address")
      checks := checks+1
    if mask == 7 then
      IO.println s!"Prepared one nested table for eight lookups: {prepared.work.rows} row slots, {prepared.work.attempts} attempts (bound {limit.attempts})."
  IO.println s!"{checks} conditioned admissions and their witnesses matched planar replay."

private def internalInterface : IO Unit := do
  let plan := tree 7
  let rule := lifeLocalPolynomial
  let prepared := plan.prepare rule []
  let some grid := plan.decode rule [] prepared (fun _ => false)
    | throw (IO.userError "failed to discover an internal shared assignment")
  unless grid (1,0) && grid (3,0) && agrees life plan.requests grid do
    throw (IO.userError "nested joins chose inconsistent internal assignments")
  let impossible := tree 5
  unless (impossible.decode rule [] (impossible.prepare rule []) (fun _ => false)).isNone do
    throw (IO.userError "locally possible requests with conflicting internal bits were admitted")
  IO.println "Two hidden separator bits were recovered jointly, and an incompatible target was rejected."

set_option exponentiation.threshold 1024 in
private def longChain (n : Nat) : IO Unit := do
  let p := 2^128-1
  let y : Int := 2^300
  let reading (i : Nat) : Reading p := ⟨y,residue p (2*(i : Int)),1,true⟩
  let queries := (List.range n).map reading
  let columns := (List.range (2*n+1)).map fun (i : Nat) => (i : Int)-1
  let fixed : List (Reading p) := columns.flatMap fun x =>
    let lane := residue p x
    if x%2 == 0 then [⟨y-1,lane,0,true⟩,⟨y,lane,0,false⟩,⟨y+1,lane,0,false⟩]
    else [⟨y-1,lane,0,false⟩,⟨y+1,lane,0,false⟩]
  let core := (queries.drop 1).foldl (fun prior q => ReadingTree.join prior (.leaf q)) (.leaf (reading 0))
  let plan := withPins core fixed
  let rule := lifeLocalPolynomial
  let prepared := plan.prepare rule []
  let some grid := plan.decode rule [] prepared (fun _ => false)
    | throw (IO.userError "connected chain failed to compile")
  unless prepared.work.rows == 16*n-3 && prepared.work.attempts == 18*n-2 && agrees life plan.requests grid &&
      ((List.range (n+1)).all fun (i : Nat) => grid (2*(i : Int)-1,y)) do
    throw (IO.userError "nested connected chain disagreed with the expected table size or planar reads")
  IO.println s!"Connected chain of {n} readings with {n+1} free initial bits: {prepared.work.rows} row slots and {prepared.work.attempts} attempts."

def main : IO Unit := do
  verify lifeLocalPolynomial
  verify highLifeLocalPolynomial
  internalInterface
  longChain 32
  longChain 64
