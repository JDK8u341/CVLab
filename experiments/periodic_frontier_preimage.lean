import CVLab.PeriodicFrontierPreimage

open CVLab CVLab.PeriodicColumns CVLab.PeriodicColumns.FrontierPreimage

private def oraclePins (p : Nat) : List (Reading p) :=
  (List.range 5).flatMap fun (i : Nat) =>
    (List.finRange (p+1)).filterMap fun lane =>
      if (i == 1 || i == 2 || i == 3) && lane.val == p then none
      else some ⟨(i : Int)-2,lane,0,(5*i+3*lane.val)%7 < 3⟩

private def oracleSeed (p : Nat) (mask : Nat) : Config :=
  place (fun y (lane : Fin (p+1)) =>
    if -2 ≤ y && y ≤ 2 then
      if -1 ≤ y && y ≤ 1 && lane.val == p then mask.testBit (y+1).toNat
      else (5*(y+2).toNat+3*lane.val)%7 < 3
    else false)

private def observations (p : Nat) (goal : Nat) : List (Reading p) :=
  [⟨1,residue p 0,1,goal.testBit 0⟩,⟨0,residue p 0,2,goal.testBit 1⟩,
   ⟨(-1 : Int),residue p (-1),1,goal.testBit 2⟩]

private def planarFits (rule : Rule) (queries : List (Reading p)) (grid : Config) : Bool :=
  queries.all fun q => evolve rule q.age grid q.site == q.value

private def checkOracle (p : Nat) (rule : LocalPolynomialRule r) : IO Unit := do
  let basePins := oraclePins p
  let mut accepted := 0
  for goal in List.range 8 do
    let cases := observations p goal
    let expected := (List.range 8).any fun mask => planarFits r cases (oracleSeed p mask)
    let request := cases ++ basePins
    let (answer,work) := compilePacked rule request
    let plain := compile rule request
    let (grouped,groupWork) := compileComponents rule request
    unless answer.isSome == expected && plain.isSome == expected && grouped.isSome == expected &&
      work.materialized ≤ work.checked && groupWork.materialized ≤ groupWork.checked do
      throw (IO.userError s!"period {p+1} target {goal} gave the wrong admission decision")
    unless (grouped.map (fun program => planarFits r request program.decode)).getD true do
      throw (IO.userError "independent witnesses did not combine into a common planar witness")
    if let some program := answer then
      let some reference := plain | throw (IO.userError "original solver omitted the witness")
      let sites : List Point := (List.range 7).flatMap fun (i : Nat) =>
        (List.range (p+4)).map fun (j : Nat) => ((j : Int)-2,(i : Int)-3)
      unless planarFits r request program.decode && program.readWindow sites == reference.readWindow sites do
        throw (IO.userError "packed frontier changed its common witness")
      unless sites.all (fun point => program.readAfter rule 1 point == step r program.decode point) do
        throw (IO.userError "future read at an arbitrary signed column differed from planar replay")
      accepted := accepted+1
  IO.println s!"Period {p+1}: {accepted} of 8 targets admitted by exhaustive local input replay."

private def sixNeighbors : List (Reading 2) :=
  (List.range 3).flatMap fun (i : Nat) =>
    (List.finRange 3).map fun lane =>
      let j := 3*i+lane.val
      ⟨(i : Int)-1,lane,0,[0,1,2,3,5,6].contains j⟩

private def checkRules : IO Unit := do
  for wanted in [false,true] do
    let q : Reading 2 := ⟨0,1,1,wanted⟩
    let queries := q :: sixNeighbors
    let lifeAnswer := (compilePacked lifeLocalPolynomial queries).1
    let highAnswer := (compilePacked highLifeLocalPolynomial queries).1
    unless lifeAnswer.isSome == !wanted && highAnswer.isSome == wanted do
      throw (IO.userError "rules did not distinguish a dead cell with six neighbors")
    unless (lifeAnswer.map (fun program => planarFits life queries program.decode)).getD true &&
      (highAnswer.map (fun program => planarFits highLife queries program.decode)).getD true do
      throw (IO.userError "different rule decisions did not replay on the plane")
  IO.println "A fixed three-lane neighborhood forced opposite Life and HighLife observations."

private def checkScopes : IO Unit := do
  let short : List (Reading 3) := [⟨0,0,1,true⟩,⟨1,3,1,false⟩,⟨2,1,1,true⟩]
  let counts := profile lifeLocalPolynomial short
  unless counts == [(0,9),(5,5),(5,4)] && FrontierWitness.candidateBound counts == 2048 do
    throw (IO.userError "period-four clipping gave the wrong frontier profile")
  let conflict : List (Reading 4) := [⟨-4,4,0,true⟩,⟨-4,4,0,false⟩,⟨-4,0,100,true⟩]
  let (rejected,work) := compilePacked lifeLocalPolynomial conflict
  let (grouped,groupWork) := compileComponents lifeLocalPolynomial conflict
  unless rejected.isNone && work.checked == 2 && work.materialized == 1 do
    throw (IO.userError "conflicting absolute pins did not short circuit")
  unless grouped.isNone && groupWork.checked == 2 && groupWork.materialized == 1 do
    throw (IO.userError "grouping hid a conflict between fixed cells")
  IO.println "Period-four clipping cut the example's candidate bound from 12288 to 2048. Conflicting pins cancelled a later age-100 check."

private def checkInterleaved : IO Unit := do
  let lanes := (List.finRange 24).filter fun lane => lane.val%3 == 1
  let row (y : Int) := lanes.map fun lane => (⟨y,lane,1,true⟩ : Reading 23)
  let requests := row 0 ++ row 1
  let counts := profile lifeLocalPolynomial requests
  unless counts[8]? == some (48,3) && (counts.map fun (held,fresh) => held+fresh).foldl max 0 == 51 do
    throw (IO.userError "expected live dependencies from eight disjoint groups at the row cut")
  let groups := componentProfiles lifeLocalPolynomial requests
  unless groups == List.replicate 8 [(0,9),(6,3)] &&
      FrontierWitness.candidateBound counts == 4575085335741440 &&
      (groups.map FrontierWitness.candidateBound).sum == 8192 do
    throw (IO.userError "independent overlapping pairs did not stay together")
  let (found,work) := compileComponents lifeLocalPolynomial requests
  let some program := found | throw (IO.userError "lost independently satisfiable components")
  unless planarFits life requests program.decode && work.checked == 7424 do
    throw (IO.userError "interleaved grouped witness disagreed with planar replay")
  IO.println s!"Eight interleaved column pairs: width 51 to 9, candidate bound 4575085335741440 to 8192, {work.checked} actual checks."

private def checkBridge : IO Unit := do
  let seed : Config := place (fun y (lane : Fin 12) => y == 0 && lane.val%2 == 0)
  let request (lane : Fin 12) : Reading 11 := ⟨0,lane,1,step highLife seed (lane.val,0)⟩
  let requests := [request 1,request 11,request 3]
  let pins : List (Reading 11) := [-1,0,1].map fun y => ⟨y,0,0,seed (0,y)⟩
  let grouped := componentProfiles highLifeLocalPolynomial requests
  let pinned := componentProfiles highLifeLocalPolynomial (requests++pins)
  unless grouped.map List.length == [3] && (pinned.map List.length).mergeSort == [1,1,1,1,2] do
    throw (IO.userError "transitive seam connection or removal of pinned dependencies was wrong")
  for word in [requests,requests++pins] do
    let (result,_) := compileComponents highLifeLocalPolynomial word
    let some program := result | throw (IO.userError "lost a seam bridge witness")
    unless planarFits highLife word program.decode do
      throw (IO.userError "seam bridge witness did not replay")
  let contradiction := { request 11 with value := !(request 11).value }
  unless (compileComponents highLifeLocalPolynomial (contradiction::requests)).1.isNone do
    throw (IO.userError "connected contradictory receiver conditions were accepted")
  IO.println "One wrapped bridge linked three HighLife requests. Fixing its shared column reduced them to two independent groups."

set_option exponentiation.threshold 1024 in
private def checkHuge : IO Unit := do
  let p := 2^256-1
  let y : Int := 2^300
  let requests : List (Reading p) := [⟨-y,0,0,true⟩,⟨y,Fin.last p,0,true⟩]
  let (answer,work) := compilePacked highLifeLocalPolynomial requests
  let some program := answer | throw (IO.userError "missing giant address witness")
  let period : Int := (p+1 : Nat)
  unless work.checked == 2 && program.readWindow [(0,-y),(period,-y),(-1,y),(0,0)] == [true,true,true,false] do
    throw (IO.userError "period/address bit-length regression")
  IO.println "Two age-zero constraints used a period of 2^256 and rows at ±2^300."

  let requests : List (Reading p) := [⟨y,0,1,true⟩,⟨y+1,0,1,true⟩,⟨y+2,0,1,true⟩]
  let counts := profile lifeLocalPolynomial requests
  let (future,search) := compilePacked lifeLocalPolynomial requests
  let some live := future | throw (IO.userError "missing giant period positive-age witness")
  unless counts == [(0,9),(6,3),(6,3)] && FrontierWitness.candidateBound counts == 1536 &&
      search.checked ≤ 1536 && planarFits life requests live.decode &&
      live.readAfter lifeLocalPolynomial 1 (-period,y) && live.readAfter lifeLocalPolynomial 1 (period,y+2) do
    throw (IO.userError "wide positive-age cone did not recover its planar reads")
  let seam : Reading p := ⟨y,0,1,true⟩
  let expected : List Point := [y-1,y,y+1].flatMap fun row => [(period-1,row),(0,row),(1,row)]
  unless coneSites seam == expected do
    throw (IO.userError "wide cone used the wrong representatives across the seam")
  IO.println s!"At the same giant period, three age-one observations used {search.checked} candidates with a bound of 1536 and nine sites per cone."

def main : IO Unit := do
  for p in [0,1,2,3,4] do
    checkOracle p lifeLocalPolynomial
    checkOracle p highLifeLocalPolynomial
  checkRules
  checkScopes
  checkInterleaved
  checkBridge
  checkHuge
