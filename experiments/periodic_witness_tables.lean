import CVLab.PeriodicInterfacePreimage
import CVLab.SeparatorBranchCost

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

private def paddedView (keys : List Point) : {view : SiteKeyView // view.sites = keys} :=
  let array := ([(99,99)] ++ keys ++ [(-99,-99)]).toArray
  let outer := (SiteKeyView.ofArray array).slice 1 (keys.length+1) (by simp [SiteKeyView.ofArray, array, Nat.add_comm])
  let inner := outer.slice 0 keys.length (by simp [outer, SiteKeyView.slice])
  ⟨inner, by
    rw [show inner = (SiteKeyView.ofArray array).slice 1 keys.length (by simp [SiteKeyView.ofArray, array]; omega)
      from SiteKeyView.slice_slice ..]
    simp [SiteKeyView.sites, SiteKeyView.slice, SiteKeyView.ofArray, array]⟩

private def checkKeys (plan : ReadingTree 11) (rule : LocalPolynomialRule r) (expose : List Point)
    (prepared : plan.Prepared rule expose) (mask : Nat)
    (view : {view : SiteKeyView // view.sites = plan.boundary rule expose})
    (order : SeparatorTree.BoundaryOrder (plan.boundary rule expose)) (prefixPlan : plan.Prefix rule expose) :
    List Nat → plan.Sparse rule expose → plan.PrefixCache prefixPlan → Nat → Except String (Nat × Nat)
  | [], sparse, _, misses => .ok (sparse.rootEntries,misses)
  | bits::rest, sparse, memo, misses => do
    let exact := agrees r (target mask) (source (pin bits))
    let found := plan.decode rule expose prepared (pin bits)
    let (pruned,prunedWork) := prefixPlan.query (pin bits)
    let (memoized,nextMemo,memoWork) := memo.query (pin bits)
    let (demand,next,work) :=
      match bits % 3 with
      | 0 => sparse.query (pin bits)
      | 1 => sparse.queryView view.val view.property (pin bits)
      | _ => sparse.queryOrder order (pin bits)
    unless found.isSome == exact && demand.isSome == exact && pruned.isSome == exact &&
        memoized.isSome == exact && memoWork.trace == prunedWork.trace do
      throw s!"boundary key {bits} gave the wrong admission decision for target {mask}"
    if let some grid := found then
      unless agrees r plan.requests grid && grid (1,0) == (pin bits (1,0)) && grid (3,0) == (pin bits (3,0)) &&
          grid (-11,0) == grid (1,0) do
        throw "the decoded witness lost a shared or wrapped address"
    if let some grid := demand then
      unless agrees r plan.requests grid && grid (1,0) == (pin bits (1,0)) && grid (3,0) == (pin bits (3,0)) do
        throw "the sparse snapshot lost a boundary assignment"
    if let some grid := pruned then
      unless agrees r plan.requests grid && (plan.boundary rule expose).all (fun p => grid p == pin bits p) &&
          grid (-11,0) == grid (1,0) &&
          (memoized.map fun result => [(1,0),(3,0),(-11,0),(9,40)].all (fun p => grid p == result p)).getD false do
        throw "the prefix witness changed its periodic or pinned reading"
    if bits ≥ 4 then
      unless work.hits == 1 && work.misses == 0 && work.attempts == 0 do
        throw "changing an unused address caused a cold lookup"
    checkKeys plan rule expose prepared mask view order prefixPlan rest next nextMemo (misses+work.misses)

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
    let keys := plan.boundary rule expose
    let view := paddedView keys
    let order := SeparatorTree.BoundaryOrder.ofList keys
    let prefixPlan := plan.preparePrefix rule expose
    let (entries,misses) ← match checkKeys plan rule expose prepared mask view order prefixPlan (List.range 8)
        (plan.prepareSparse rule expose) prefixPlan.cache 0 with
      | .ok counts => pure counts
      | .error msg => throw (IO.userError msg)
    checks := checks+8
    unless entries == 4 do
      throw (IO.userError "root entries failed to distinguish the four observable keys")
    if mask == 7 then
      IO.println s!"Eight lookups used {prepared.work.rows} dense row slots or {misses} sparse entries across all nodes."
  IO.println s!"{checks} conditioned admissions and their witnesses matched planar replay."

private def prefixRepeatedWrite : IO Unit := do
  let a : Point := (1,0)
  let b : Point := (2,0)
  let c : Point := (3,0)
  let one : LocalClause Point := ⟨[a,b],fun row => row a && !row b,fun _ _ same => by
    dsimp only
    rw [same a (by simp),same b (by simp)]⟩
  let two : LocalClause Point := ⟨[c],fun row => row c,fun _ _ same => same c (by simp)⟩
  let three : LocalClause Point := ⟨[c],fun _ => true,fun _ _ _ => rfl⟩
  let raw := SeparatorTree.join (.leaf one) (.join (.leaf two) (.leaf three))
  let schedule := [a,b,a,c]
  let plan := SeparatorTree.PrefixPlan.compile raw schedule
  let first := SeparatorTree.PrefixPlan.compile (.leaf one) schedule
  let second := SeparatorTree.PrefixPlan.compile (.leaf two) schedule
  let third := SeparatorTree.PrefixPlan.compile (.leaf three) schedule
  let composed := first.join (second.join third rfl) rfl
  let regrouped := (first.join second rfl).join third rfl
  let (picked,work) := plan.search (fun _ => false)
  let ref := raw.firstSolution schedule (fun _ => false)
  let compare (answer : Option Config) := answer.map fun row => [a,b,c].map row
  unless ((List.range 5).map fun depth => (plan.guardsAt depth).length) == [0,0,0,1,2] &&
      compare picked == compare ref && compare picked == some [true,false,true] &&
      work.rejectedPrefixes == 1 && work.guardChecks == 5 && work.leafChecks == 2 do
    throw (IO.userError "a guard ran before the last write to a repeated address")
  let counts (cost : SeparatorTree.PrefixWork) := (cost.guardChecks,cost.rejectedPrefixes,cost.leafChecks)
  let joined := composed.search (fun _ => false)
  let associated := regrouped.search (fun _ => false)
  unless compare joined.1 == compare picked && compare associated.1 == compare picked &&
      counts joined.2 == counts work && counts associated.2 == counts work do
    throw (IO.userError "composition changed the order of checks at a shared depth")
  let closed := SeparatorTree.PrefixPlan.compile (.leaf two) []
  let pass := closed.search (fun p => p == c)
  let fail := closed.search (fun _ => false)
  unless compare pass.1 == some [false,false,true] && fail.1.isNone &&
      counts pass.2 == (1,0,1) && counts fail.2 == (1,0,1) do
    throw (IO.userError "depth zero failed to check a complete assignment")

private def prefixMemoIdentity : IO Unit := do
  let a : Point := (1,0)
  let b : Point := (2,0)
  let zero : LocalClause Point := ⟨[a,a],fun row => !row a,fun _ _ close => by
    dsimp only
    rw [close a (by simp)]⟩
  let one : LocalClause Point := ⟨[a,a],fun row => row a,fun _ _ close => close a (by simp)⟩
  let compiled := SeparatorTree.PrefixPlan.compile (.join (.leaf zero) (.leaf one)) [a]
  let empty := compiled.memo
  let (first,warm,coldWork) := empty.query (fun _ => false)
  let (again,still,work) := warm.query (fun p => p == b)
  let (forked,other,forkWork) := empty.query (fun p => p == b)
  unless first.isNone && again.isNone && forked.isNone && coldWork.guardChecks == 3 &&
      coldWork.cacheHits == 0 && work.cacheHits == 3 && work.trace == coldWork.trace &&
      still.entries == 3 && empty.entries == 0 && other.entries == 3 && forkWork.cacheHits == 0 do
    throw (IO.userError "local memo lost a failed branch, an occurrence identity, or an older version")

private def prefixMemoReindex : IO Unit := do
  let a : Point := (1,0)
  let b : Point := (2,0)
  let on : LocalClause Point := ⟨[a,a],fun row => row a,fun _ _ close => close a (by simp)⟩
  let off : LocalClause Point := ⟨[b],fun row => !row b,fun _ _ close => by
    dsimp only
    rw [close b (by simp)]⟩
  let raw := SeparatorTree.join (.leaf on) (.join (.leaf off) (.leaf on))
  let source := SeparatorTree.PrefixPlan.compile raw [a,b]
  let target := SeparatorTree.PrefixPlan.compile raw [b,a]
  have sourceOne : source.guardsAt 1 = [on,on] := by
    rw [SeparatorTree.PrefixPlan.guardsAt_compile]
    rfl
  have targetOne : target.guardsAt 1 = [off] := by
    rw [SeparatorTree.PrefixPlan.guardsAt_compile]
    rfl
  have sourceTwo : source.guardsAt 2 = [off] := by
    rw [SeparatorTree.PrefixPlan.guardsAt_compile]
    rfl
  have targetTwo : target.guardsAt 2 = [on,on] := by
    rw [SeparatorTree.PrefixPlan.guardsAt_compile]
    rfl
  let base := (SeparatorTree.GuardMoves.empty source target).link (1,0) (2,0) (by rw [sourceOne,targetTwo])
  let offMove : (source.guardsAt 2)[0]? = (target.guardsAt 1)[0]? := by rw [sourceTwo,targetOne]
  let complete := (base.link (1,1) (2,1) (by rw [sourceOne,targetTwo])).link (2,0) (1,0) offMove
  let colliding := (base.link (1,1) (2,0) (by rw [sourceOne,targetTwo]; rfl)).link (2,0) (1,0) offMove
  let initial : Config := fun _ => false
  let (_,warm,_) := source.memo.query initial
  let all := warm.reindex complete
  let partialCache := warm.reindex colliding
  let (allAnswer,allNext,allWork) := all.query initial
  let (someAnswer,someNext,someWork) := partialCache.query initial
  let (reference,refWork) := target.search initial
  let bits (answer : Option Config) := answer.map fun row => [a,b].map row
  unless bits allAnswer == some [true,false] && bits allAnswer == bits reference &&
      bits someAnswer == bits allAnswer && allWork.trace == refWork.trace &&
      someWork.trace == refWork.trace && warm.entries == 4 && all.entries == 4 &&
      partialCache.entries == 3 && allNext.entries == 4 && someNext.entries == 4 &&
      allWork.cacheHits == 4 && someWork.cacheHits == 3 &&
      warm.cached (1,0) initial == some false && partialCache.cached (2,0) initial == some false &&
      partialCache.cached (2,1) initial == none do
    throw (IO.userError "guard migration lost a moved hit or conflated destination occurrences")

private def prefixCacheEdit (rule : LocalPolynomialRule r) (n age : Nat) (benchmark : Bool)
    (directFirst : Bool := false) : IO Unit := do
  let reading (i : Nat) : Reading 15 := ⟨10+11*Int.ofNat i,7,age,false⟩
  let observations := (List.range n).map reading
  let plan := (List.range (n-1)).foldl
    (fun tree i => ReadingTree.join tree (.leaf (reading (i+1)))) (.leaf (reading 0))
  let expose := observations.flatMap coneSites
  let prepared := plan.preparePrefix rule expose
  let input (i : Nat) : Config := fun p => i % 2 == 1 && p == (7,10)
  let empty := prepared.cache
  let (original,warm,first) := empty.query (input 0)
  let (changed,edited,second) := warm.query (input 1)
  let (reference,refWork) := prepared.query (input 1)
  let rotated := warm.reassociatePrefix n
  let rotatedPlan := (plan.rotatePrefix n).preparePrefix rule expose
  let (repeated,afterRotate,replayed) := rotated.query (input 0)
  let (rotatedChanged,rotatedEdited,editedWork) := afterRotate.query (input 1)
  let (rotatedRef,rotatedRefWork) := rotatedPlan.query (input 1)
  let observes (a : Option Config) := (a.map fun grid => (grid (7,10),agrees r observations grid))
  unless prepared.choices == 0 && observes original == some (false,true) &&
      observes changed == some (true,true) && observes changed == observes reference &&
      first.guardChecks == n && first.cacheHits == 0 && second.cacheHits == n-1 &&
      second.trace == refWork.trace && empty.entries == 0 && warm.entries == n && edited.entries == n+1 do
    throw (IO.userError "one edited pin did not isolate exactly one periodic observation")
  unless rotated.entries == n && afterRotate.entries == n && replayed.cacheHits == n &&
      replayed.trace == first.trace && observes repeated == observes original &&
      observes rotatedChanged == observes rotatedRef && observes rotatedChanged == observes changed &&
      editedWork.cacheHits == n-1 && editedWork.trace == rotatedRefWork.trace &&
      rotatedEdited.entries == n+1 do
    throw (IO.userError "rotating the request tree changed its cached answers or local dependencies")
  if benchmark then
    let rounds := 8
    let warmQueries : IO Nat := do
      let mut hits := 0
      let mut state := rotatedEdited
      for i in [:rounds] do
        let (answer,next,work) := state.query (input i)
        if !answer.isSome then
          throw (IO.userError "a warm periodic query rejected a feasible boundary")
        hits := hits + work.cacheHits
        state := next
      return hits
    let directQueries : IO Nat := do
      let mut checked := 0
      for i in [:rounds] do
        let (answer,work) := prepared.query (input i)
        if !answer.isSome then
          throw (IO.userError "a direct periodic query rejected a feasible boundary")
        checked := checked + work.guardChecks
      return checked
    let measure (action : IO Nat) : IO (Nat × Nat) := do
      let start ← IO.monoNanosNow
      let checks ← action
      let finish ← IO.monoNanosNow
      return ((finish-start)/1000,checks)
    let ((warmTime,hits),(directTime,checked)) ←
      if directFirst then do
        let direct ← measure directQueries
        let warm ← measure warmQueries
        pure (warm,direct)
      else do
        let warm ← measure warmQueries
        let direct ← measure directQueries
        pure (warm,direct)
    unless hits == rounds*n && checked == hits do
      throw (IO.userError "the cache benchmark changed the guard traversal")
    IO.println s!"{n} age-{age} observations: rotation kept {rotated.entries} entries, {replayed.cacheHits} hits on replay, {editedWork.cacheHits} after one edit."
    IO.println s!"{hits} hits in {rounds} queries after rotation and warmup. Warm {warmTime} μs; direct {directTime} μs."

private def prefixCacheAutoReindex (rule : LocalPolynomialRule r) : IO Unit := do
  let a : Reading 15 := ⟨10,7,1,false⟩
  let b : Reading 15 := ⟨20,7,1,false⟩
  let c : Reading 15 := ⟨30,7,1,false⟩
  let changed := {c with value := true}
  let fixed : Reading 15 := ⟨99,7,0,true⟩
  let oldTree := withPins (.join (.leaf a) (.join (.leaf b) (.join (.leaf c) (.leaf a)))) [fixed]
  let newReads : ReadingTree 15 := .join (.leaf b) (.join (.leaf changed) (.leaf a))
  let newTree := withPins newReads [fixed]
  let farTree := withPins newReads [{fixed with value := false}]
  let near : Reading 15 := ⟨29,7,0,false⟩
  let nearTree := withPins newReads [fixed,near]
  let expose := [a,b,c].flatMap coneSites
  let old := oldTree.preparePrefix rule expose
  let newExpose := expose.filter (· != b.site)
  let new := newTree.preparePrefix rule newExpose
  let farPlan := farTree.preparePrefix rule newExpose
  let nearPlan := nearTree.preparePrefix rule newExpose
  let births (y : Int) (point : Point) : Bool :=
    point.2 == y-1 && ([6,7,8] : List Int).contains point.1
  let (before,warm,coldWork) := old.cache.query (fun _ => false)
  let (fail,older,failWork) := warm.query (births a.row)
  let migrated := older.reindexTo new
  let input := births c.row
  let (answer,after,work) := migrated.query input
  let (rejected,last,rejectWork) := after.query (fun point => input point || births a.row point)
  let (reference,refWork) := new.query input
  let rejects := (new.query fun point => input point || births a.row point).1.isNone
  let observes (result : Option Config) :=
    result.map fun grid => (grid b.site,agrees r [b,changed,a,fixed] grid)
  unless before.isSome && fail.isNone && coldWork.guardChecks == 5 && failWork.guardChecks == 1 &&
      older.entries == 6 && old.choices == 0 && new.choices == 1 &&
      migrated.entries == 4 && work.cacheHits == 3 && work.guardChecks == 4 && after.entries == 5 &&
      observes answer == some (false,true) && observes answer == observes reference && work.trace == refWork.trace &&
      rejected.isNone && rejects && rejectWork.guardChecks == 2 && rejectWork.cacheHits == 2 &&
      last.entries == 5 do
    throw (IO.userError "automatic migration misidentified a moved, edited, duplicate or failed guard")
  let farMemo := older.reindexTo farPlan
  let (farAnswer,farNext,farWork) := farMemo.query input
  let nearMemo := after.reindexTo nearPlan
  let (nearAnswer,nearNext,nearWork) := nearMemo.query input
  unless farMemo.entries == 3 && farWork.guardChecks == 4 && farWork.cacheHits == 2 && farNext.entries == 5 &&
      farAnswer.map (fun grid => grid fixed.site) == some false &&
      nearMemo.entries == 4 && nearAnswer.isNone && (nearPlan.query input).1.isNone &&
      nearWork.guardChecks == 1 && nearWork.cacheHits == 0 && nearNext.entries == 5 do
    throw (IO.userError "a pin edit reused a dependent guard or discarded an unrelated result")
  IO.println "Automatic matching reused 3 checks after a request edit and replayed a prior failure. Pin edits dropped dependent results."

private def prefixAutoBenchmark (rule : LocalPolynomialRule r) : IO Unit := do
  let reading (i : Nat) : Reading 15 := ⟨11*Int.ofNat i,7,4,false⟩
  let fixed : Reading 15 := ⟨200,7,0,true⟩
  let newFixed := {fixed with value := false}
  let reads := (List.range 16).map reading
  let changed := ((reads.drop 1).reverse) ++ [newFixed]
  let sourceTree := withPins (.leaf (reading 0)) ((reads.drop 1) ++ [fixed])
  let targetTree := withPins (.leaf (reading 15)) (changed.drop 1)
  let expose := reads.flatMap coneSites
  let row : Config := fun _ => false
  let startPrepare ← IO.monoNanosNow
  let source := sourceTree.preparePrefix rule expose
  let target := targetTree.preparePrefix rule expose
  let endPrepare ← IO.monoNanosNow
  let (_,warm,_) := source.cache.query row
  unless warm.entries == 17 do
    throw (IO.userError "the automatic matching benchmark did not warm every source guard")
  let startMove ← IO.monoNanosNow
  let moved := warm.reindexTo target
  let movedEntries := moved.entries
  let endMove ← IO.monoNanosNow
  let (direct,refWork) := target.query row
  let directPresent := direct.isSome
  let endDirect ← IO.monoNanosNow
  let (reused,_,work) := moved.query row
  let reusedPresent := reused.isSome
  let endReuse ← IO.monoNanosNow
  unless source.choices == 0 && target.choices == 0 && directPresent && reusedPresent &&
      reused.map (agrees r changed) == some true &&
      movedEntries == 15 && work.cacheHits == 15 && work.guardChecks == 16 && work.trace == refWork.trace do
    throw (IO.userError "the automatic matching benchmark changed its witness or cache counts")
  IO.println s!"Automatic migration, {movedEntries}/{warm.entries} entries retained, {work.cacheHits}/{work.guardChecks} checks reused."
  IO.println s!"Preparation {(endPrepare-startPrepare)/1000} μs. Migration {(endMove-startMove)/1000} μs. Direct query {(endDirect-endMove)/1000} μs. Reused query {(endReuse-endDirect)/1000} μs."

private def indexedPinEdit (rule : LocalPolynomialRule r) : IO Unit := do
  let a : Reading 15 := ⟨10,7,1,true⟩
  let b : Reading 15 := ⟨20,7,1,false⟩
  let catalog := #v[a,b,a,{a with value := false}]
  let geometry := PinGeometry.prepare catalog
  let edited : Point := (7,9)
  let far : Point := (7,200)
  let snapshot := geometry.snapshot [(edited,false),(edited,true)]
  let seed : Config := fun point => point == (6,9) || point == (8,9)
  let next := snapshot.setPin edited (some true)
  let removed := next.setPin edited none
  let noOp := next.setPin edited (some true)
  let independent := next.setPin far (some true)
  let checkReference (pins : Config) (index : Fin 4) :=
    let reading := catalog.get index
    evolve r reading.age (place (p := 15) fun row lane => pins (lane.val,row)) reading.site == reading.value
  let base := PinCheckCache.empty 15 rule
  let (low,firstHit,one) := base.query snapshot 0 seed
  let (duplicate,sharedHit,two) := one.query snapshot 2 seed
  let (farResult,_,warm) := two.query snapshot 1 seed
  let (maintained,reused,still) := warm.query next 1 seed
  let (high,afterEdit,toggled) := still.query next 0 seed
  let (oppositeName,oppositeHit,extended) := toggled.query next 3 seed
  let (original,oldHit,again) := extended.query snapshot 0 seed
  let (oldFailure,restoredHit,_) := again.query (next.setPin edited (some false)) 0 seed
  unless geometry.affected edited == [0,2,3] && (geometry.affected far).isEmpty &&
      snapshot.changes edited (some true) == [0,2,3] && (next.changes edited (some true)).isEmpty &&
      (next.changes far (some true)).isEmpty &&
      snapshot.readPin edited == some false && next.readPin edited == some true &&
      removed.readPin edited == none && noOp.readPin edited == some true && independent.readPin far == some true &&
      !low && !firstHit && !duplicate && sharedHit && farResult && maintained && reused &&
      high && !afterEdit && !oppositeName && !oppositeHit && !original && oldHit && !oldFailure && restoredHit &&
      base.entries == 0 && one.entries == 1 && two.entries == 1 && warm.entries == 2 &&
      still.entries == 2 && toggled.entries == 3 && extended.entries == 4 &&
      high == checkReference (fun point => seed point || point == edited) 0 &&
      (removed.check rule 0 seed) == checkReference seed 0 do
    throw (IO.userError "the persistent incidence index lost a pin edit, an occurrence, or a cached verdict")

private def indexedPinBenchmark : IO Unit := do
  let catalog : Vector (Reading 15) 64 := Vector.ofFn fun i => ⟨11*Int.ofNat i.val,7,4,false⟩
  let edited : Point := (7,0)
  let edits := 80
  let value (i : Nat) := i % 2 == 0
  let start ← IO.monoNanosNow
  let geometry := PinGeometry.prepare catalog
  let snapshot := geometry.snapshot [(edited,false)]
  let affected := geometry.affected edited
  unless affected == [0] && snapshot.readPin edited == some false do
    throw (IO.userError "the benchmark edit should touch exactly one indexed observation")
  let prepared ← IO.monoNanosNow
  let mut incremental := snapshot
  for i in [:edits] do
    incremental := incremental.setPin edited (some (value i))
  let endIncremental ← IO.monoNanosNow
  let mut rebuilt := snapshot
  for i in [:edits] do
    rebuilt := geometry.snapshot [(edited,value i)]
  let endRebuild ← IO.monoNanosNow
  let seed : Config := fun _ => false
  unless incremental.readPin edited == some false && rebuilt.readPin edited == some false &&
      (List.finRange 64).all (fun i => incremental.check lifeLocalPolynomial i seed ==
        rebuilt.check lifeLocalPolynomial i seed) do
    throw (IO.userError "incremental signatures disagree with rebuilding against the same geometry")
  IO.println s!"64 observations, {edits} edits. Each edit indexed {affected.length} observation."
  IO.println s!"Preparation {(prepared-start)/1000} μs. Incremental {(endIncremental-prepared)/1000} μs. Rebuilt {(endRebuild-endIncremental)/1000} μs."

private def pinnedPrefixEdit (rule : LocalPolynomialRule r) : IO Unit := do
  let a : Reading 15 := ⟨10,7,1,true⟩
  let b : Reading 15 := ⟨9,7,0,false⟩
  let far : Reading 15 := ⟨30,7,1,false⟩
  let shared := b.site
  let edited : Point := (6,10)
  let expose := ([a,b,far].flatMap coneSites).filter (· != shared)
  let fixed : List (Point × Bool) := [((6,9),true),((8,9),true),(edited,false)]
  let catalog := #v[far,a,b]
  let plan := PinPrefix.prepare catalog rule fixed expose
  let one := PinPrefix.prepare #v[a] rule fixed expose
  let two := PinPrefix.prepare #v[b] rule fixed expose
  let pin : Config := fun _ => false
  let empty := PinCheckCache.empty 15 rule
  let (first,warm,cold) := plan.query empty pin
  let some updated := plan.setFixed edited true
    | throw (IO.userError "the original fixed cell was unavailable for editing")
  let (second,next,reuse) := updated.query warm pin
  let (repeated,reread,hot) := updated.query next pin
  let (oldAgain,_,restored) := plan.query reread pin
  let ref := updated.reference pin
  let project (answer : Option Config) :=
    answer.map fun grid => ([shared,edited,(6,9),(8,9)].map grid,agrees r [far,a,b] grid)
  unless (one.reference pin).1.map (fun grid => grid shared) == some true do
    throw (IO.userError "the future observation alone should be satisfiable")
  unless (two.reference pin).1.map (fun grid => grid shared) == some false do
    throw (IO.userError "the time-zero observation alone should be satisfiable")
  unless plan.choices == 1 && updated.choices == 1 && plan.boundary == updated.boundary &&
      (plan.setFixed shared true).isNone && first.isNone && (plan.reference pin).1.isNone && oldAgain.isNone &&
      project second == some ([false,true,true,true],true) &&
      project second == project ref.1 && project repeated == project second &&
      reuse.trace == ref.2.trace && cold.guardChecks == 4 && cold.cacheHits == 0 &&
      reuse.guardChecks == 3 && reuse.cacheHits == 1 && hot.cacheHits == 3 &&
      restored.cacheHits == 4 && restored.trace == cold.trace &&
      warm.entries == 4 && next.entries == 6 && reread.entries == 6 do
    throw (IO.userError "an edited prefix conflated distinct shared assignments or lost an older result")
  IO.println "A fixed bit edit made two separately satisfiable but jointly conflicting observations compatible."

private def pinnedPrefixBenchmark (rule : LocalPolynomialRule r) : IO Unit := do
  let catalog : Vector (Reading 15) 24 := Vector.ofFn fun i => ⟨11*Int.ofNat i.val,7,4,false⟩
  let point : Point := (7,0)
  let expose := ((List.finRange 24).flatMap fun i => coneSites (catalog.get i)).filter (· != (7,11))
  let pin : Config := fun _ => false
  let empty := PinCheckCache.empty 15 rule
  let startPrepare ← IO.monoNanosNow
  let plan := PinPrefix.prepare catalog rule [(point,false)] expose
  let endPrepare ← IO.monoNanosNow
  let (before,warm,initial) := plan.query empty pin
  unless before.isSome && initial.guardChecks == 24 && warm.entries == 24 do
    throw (IO.userError "search did not warm all source guard checks")
  let startEdit ← IO.monoNanosNow
  let some next := plan.setFixed point true
    | throw (IO.userError "the benchmark point was not fixed")
  let endEdit ← IO.monoNanosNow
  let (answer,reused,warmWork) := next.query warm pin
  let endWarm ← IO.monoNanosNow
  let (ref,cold,coldWork) := next.query empty pin
  let endCold ← IO.monoNanosNow
  let (direct,trace) := next.reference pin
  let endDirect ← IO.monoNanosNow
  let sample (x : Option Config) := x.map fun grid => [point,(7,11)].map grid
  unless plan.choices == 1 && warmWork.cacheHits == 23 && coldWork.cacheHits == 0 &&
      warmWork.trace == coldWork.trace && warmWork.trace == trace.trace &&
      reused.entries == 25 && cold.entries == 24 && sample answer == some [true,false] &&
      sample answer == sample ref && sample answer == sample direct do
    throw (IO.userError "the edited plan disagreed with fresh search on the witness or trace")
  IO.println s!"Fixed edit reused {warmWork.cacheHits} of {warmWork.guardChecks} checks with {plan.choices} hidden bit."
  IO.println s!"Preparation {(endPrepare-startPrepare)/1000} μs. Edit {(endEdit-startEdit)/1000} μs. Warm {(endWarm-endEdit)/1000} μs. Cold {(endCold-endWarm)/1000} μs. Reference with compilation {(endDirect-endCold)/1000} μs."

private def editablePrefixRegression (rule : LocalPolynomialRule r) : IO Unit := do
  let a : Reading 15 := ⟨10,7,1,true⟩
  let b : Reading 15 := ⟨9,7,0,false⟩
  let far : Reading 15 := ⟨30,7,1,false⟩
  let catalog := #v[far,a,b]
  let shared := b.site
  let fixed : List (Point × Bool) := [((6,9),true),((8,9),true),((6,10),true)]
  let expose := ([a,b,far].flatMap coneSites).filter (· != shared)
  let plan := EditablePinPrefix.prepare catalog rule fixed expose
  let input : Config := fun _ => false
  let (before,warm,baseWork) := plan.query (PinCheckCache.empty 15 rule) input
  let fixedTrue := plan.setPin shared (some true)
  let (rejected,afterFail,rejectWork) := fixedTrue.query warm input
  let fixedFalse := fixedTrue.setPin shared (some false)
  let (accepted,afterFixed,acceptWork) := fixedFalse.query afterFail input
  let restored := fixedFalse.setPin shared none
  let (again,_,restoreWork) := restored.query afterFixed input
  let reads (answer : Option Config) :=
    answer.map fun grid => (grid shared,agrees r [far,a,b] grid)
  unless [plan.choices,fixedTrue.choices,fixedFalse.choices,restored.choices] == [1,0,0,1] &&
      reads before == some (false,true) && reads before == reads (plan.reference input) &&
      rejected.isNone && (fixedTrue.reference input).isNone &&
      reads accepted == some (false,true) && reads accepted == reads (fixedFalse.reference input) &&
      reads again == reads before && reads again == reads (restored.reference input) &&
      baseWork.guardChecks == 3 && rejectWork.cacheHits == 1 && acceptWork.cacheHits == 1 &&
      restoreWork.guardChecks == 3 && restoreWork.cacheHits == 3 do
    throw (IO.userError "a fixed mask edit changed joint assignment identity or dropped an older result")
  let exposed : Reading 15 := {b with value := true}
  let port := EditablePinPrefix.prepare #v[exposed] rule [] [shared]
  let imposed := port.setPin shared (some true)
  let (forced,portWarm,_) := imposed.query afterFixed input
  let (unforced,_,_) := (imposed.setPin shared none).query portWarm input
  unless port.choices == 0 && imposed.choices == 0 && (port.reference input).isNone &&
      forced.map (fun grid => grid shared) == some true && unforced.isNone do
    throw (IO.userError "a newly fixed representative did not override its boundary value")
  let adaptive := AdaptivePinPrefix.prepare catalog rule fixed expose
  let (initial,rankWarm,initialWork) := adaptive.query (PinCheckCache.empty 15 rule) input
  let occupied := adaptive.setPin shared (some true)
  let (incompatible,rankFail,failWork) := occupied.query rankWarm input
  let compatible := occupied.setPin shared (some false)
  let (current,rankUpdated,updatedWork) := compatible.query rankFail input
  let opened := compatible.setPin shared none
  let (old,_,openedWork) := opened.query rankUpdated input
  let initialRef := adaptive.reference input
  let failRef := occupied.reference input
  let updatedRef := compatible.reference input
  let openedRef := opened.reference input
  unless adaptive.rankUpdates shared (some true) == [1,2] &&
      (occupied.rankUpdates shared (some false)).isEmpty &&
      compatible.rankUpdates shared none == [1,2] && adaptive.choices == 1 &&
      occupied.choices == 0 && compatible.choices == 0 && opened.choices == 1 &&
      reads initial == reads before && incompatible.isNone && reads current == reads accepted && reads old == reads before &&
      initialWork.trace == initialRef.2.trace && failWork.trace == failRef.2.trace &&
      updatedWork.trace == updatedRef.2.trace && openedWork.trace == openedRef.2.trace &&
      openedWork.guardChecks == 3 && openedWork.cacheHits == 3 do
    throw (IO.userError "an incrementally ranked bucket disagreed with recompilation after a pin edit")
  IO.println "Adding or removing a pin preserved the first witness and restored the direct search trace."

private def delayedMaskRejection (rule : LocalPolynomialRule r) (free : Nat) : IO Unit := do
  let catalog : Vector (Reading 15) (free+1) := Vector.ofFn fun i =>
    ⟨11*Int.ofNat i.val,7,if i.val == free then 0 else 1,i.val == free⟩
  let late : Point := (7,11*Int.ofNat free)
  let expose := (List.finRange (free+1)).flatMap fun i =>
    let q := catalog.get i
    (coneSites q).filter (· != q.site)
  let plan := EditablePinPrefix.prepare catalog rule [(late,false)] expose
  let compact := PinPrefix.prepare catalog rule [(late,false)] expose
  let seed : Config := fun _ => false
  let (answer,_,work) := plan.query (PinCheckCache.empty 15 rule) seed
  let (ref,directWork) := compact.reference seed
  let adaptive := AdaptivePinPrefix.prepare catalog rule [] expose
  let fixed := adaptive.setPin late (some false)
  let (fixedAnswer,after,rankWork) := fixed.query (PinCheckCache.empty 15 rule) seed
  let (restored,_,restoredWork) := (fixed.setPin late none).query after seed
  let restoredRef := adaptive.reference seed
  unless plan.choices == free && compact.choices == free && answer.isNone && ref.isNone &&
      work.leafChecks == 2^free && directWork.leafChecks == 0 && directWork.guardChecks == 1 &&
      rankWork.trace == directWork.trace && fixedAnswer.isNone && fixed.choices == free &&
      adaptive.choices == free+1 && (adaptive.rankUpdates late (some false)).length == 1 &&
      restored.map (fun row => row late) == some true &&
      restoredWork.trace == restoredRef.2.trace do
    throw (IO.userError "the late fixed guard did not expose the expected pruning gap")
  IO.println s!"{free} free bits. Full layout reached {work.leafChecks} leaves. One moved guard recovered the direct one-check rejection."

private def adaptivePrefixBenchmark (rule : LocalPolynomialRule r) : IO Unit := do
  let catalog : Vector (Reading 15) 24 := Vector.ofFn fun i => ⟨11*Int.ofNat i.val,7,4,false⟩
  let point : Point := (7,0)
  let other : Point := (7,11)
  let expose := ((List.finRange 24).flatMap fun i => coneSites (catalog.get i)).filter (fun p => p != point && p != other)
  let outside : Config := fun _ => false
  let empty := PinCheckCache.empty 15 rule
  let startPrepare ← IO.monoNanosNow
  let plan := AdaptivePinPrefix.prepare catalog rule [] expose
  let endPrepare ← IO.monoNanosNow
  let (before,warm,initial) := plan.query empty outside
  unless before.isSome && initial.guardChecks == 24 && warm.entries == 24 && plan.choices == 2 &&
      (plan.rankUpdates point (some true)) == [0] do
    throw (IO.userError "the benchmark should have one movable guard and two hidden bits")
  let startEdit ← IO.monoNanosNow
  let edited := plan.setPin point (some true)
  let endEdit ← IO.monoNanosNow
  let (answer,cache,warmWork) := edited.query warm outside
  let endWarm ← IO.monoNanosNow
  let (coldAnswer,_,coldWork) := edited.query empty outside
  let endCold ← IO.monoNanosNow
  let (reference,refWork) := edited.reference outside
  let endRef ← IO.monoNanosNow
  let reads (grid : Option Config) := grid.map fun g => [point,other].map g
  unless edited.choices == 1 && warmWork.cacheHits == 23 && coldWork.cacheHits == 0 &&
      cache.entries == 25 && reads answer == some [true,false] && reads coldAnswer == reads answer &&
      reads reference == reads answer && warmWork.trace == coldWork.trace && warmWork.trace == refWork.trace do
    throw (IO.userError "the incrementally ranked plan disagreed with the compiled benchmark")
  IO.println s!"One guard revisited and {warmWork.cacheHits}/{warmWork.guardChecks} checks reused."
  IO.println s!"Preparation {(endPrepare-startPrepare)/1000} μs. Edit {(endEdit-startEdit)/1000} μs. Warm {(endWarm-endEdit)/1000} μs. Cold {(endCold-endWarm)/1000} μs. Reference with compilation {(endRef-endCold)/1000} μs."

private def livePrefixBenchmark : IO Unit := do
  let count := 8192
  let rounds := 40
  let point (i : Nat) : Point := (i,0)
  let writes := (List.range count).map point
  have distinct : writes.Nodup := by
    apply List.pairwise_map.mpr
    apply List.nodup_range.imp
    intro i j different equal
    have x := congrArg Prod.fst equal
    exact different (Int.ofNat.inj x)
  let enabled : Point → Bool := fun _ => true
  let center := count/2
  let disabled (cell : Point) := cell != point center
  let start ← IO.monoNanosNow
  let ranks := SeparatorTree.WriteRanks.prepare writes
  let active := SeparatorTree.ActiveWrites.prepare ranks enabled distinct
  let layout := SeparatorTree.RankedGuards.prepare (fun _ : Fin 1 => 0)
  unless active.size == count && active.pick center == some (center+1,point center) do
    throw (IO.userError "the write index selected the wrong original slot")
  let prepared ← IO.monoNanosNow
  let edited := active.set disabled (point center) distinct (by
    intro other away
    simp [disabled,enabled,away])
  let endEdit ← IO.monoNanosNow
  let restored := edited.set enabled (point center) distinct (by
    intro other away
    simp [disabled,enabled,away])
  unless edited.size == count-1 && edited.pick center == some (center+2,point (center+1)) &&
      restored.size == count && restored.pick center == active.pick center &&
      edited.pick (count-1) == none do
    throw (IO.userError "editing a write slot lost the stable rank or the original snapshot")
  let probe (_ : Fin 1) (row : Config) (i : Nat) := (!row (-1,Int.ofNat i),false,i)
  let seed (i : Nat) : Config := fun address => address == (-1,Int.ofNat i)
  let startLive ← IO.monoNanosNow
  for i in [:rounds] do
    let (answer,_,work) := layout.queryLive edited probe (seed i) i
    unless answer.isNone && work.guardChecks == 1 && work.rejectedPrefixes == 1 && work.leafChecks == 0 do
      throw (IO.userError "root rejection unexpectedly continued along the live schedule")
  let endLive ← IO.monoNanosNow
  for i in [:rounds] do
    let (answer,_,work) := layout.query writes disabled probe (seed i) i
    unless answer.isNone && work.guardChecks == 1 && work.rejectedPrefixes == 1 && work.leafChecks == 0 do
      throw (IO.userError "materialized reference disagreed on the rejected prefix")
  let endScan ← IO.monoNanosNow
  IO.println s!"{count} potential writes. {rounds} root rejections with one guard each."
  IO.println s!"Index preparation {(prepared-start)/1000} μs. One removal {(endEdit-prepared)/1000} μs. Indexed queries {(endLive-startLive)/1000} μs. Scanning queries {(endScan-endLive)/1000} μs."

private def prefixPhysical (rule : LocalPolynomialRule r) (n : Nat) : IO Unit := do
  let on := (⟨0,7,1,true⟩ : Reading 15)
  let pins : List (Reading 15) :=
    ([-1,0,1] : List Int).flatMap fun y =>
      ([6,7,8] : List (Fin 16)).filterMap fun lane =>
        if (y,lane) == (0,8) then none else some ⟨y,lane,0,false⟩
  let independent : List (Reading 15) := (List.range n).map fun i => ⟨10+5*Int.ofNat i,7,1,false⟩
  let readingTree := withPins (.leaf on) (pins ++ independent)
  let pinsOnly : Config := fun _ => false
  let start ← IO.monoNanosNow
  let prepared := readingTree.preparePrefix rule []
  let ready ← IO.monoNanosNow
  let (found,work) := prepared.query pinsOnly
  let finished ← IO.monoNanosNow
  unless prepared.choices == 1+9*n && found.isNone && work.leafChecks == 0 &&
      work.rejectedPrefixes == 2 && work.guardChecks == 10 do
    throw (IO.userError "the periodic prefix search did not reject both choices before unrelated writes")
  if n == 1 then
    let (ref,_,_) := (readingTree.prepareSparse rule []).query pinsOnly
    unless ref.isNone do
      throw (IO.userError "the cached periodic solver disagreed with the rejected prefix")
  IO.println s!"{prepared.choices} write steps: {work.rejectedPrefixes} rejected prefixes, {work.guardChecks} guard checks, {work.leafChecks} full candidates. Prepare {(ready-start)/1000} μs; query {(finished-ready)/1000} μs."

@[noinline] private def prefixAccepted (rule : LocalPolynomialRule r) (n : Nat) : IO Unit := do
  let observation (i : Nat) : Reading 15 := ⟨10+5*Int.ofNat i,7,1,false⟩
  let readings := (List.range (n-1)).foldl
    (fun tree i => ReadingTree.join tree (.leaf (observation (i+1)))) (.leaf (observation 0))
  let ready := readings.preparePrefix rule []
  let mut checks := 0
  let mut complete := 0
  let start ← IO.monoNanosNow
  for i in [:6] do
    let (answer,work) := ready.query (fun (p : Point) => p.2 == Int.ofNat i)
    unless answer.isSome && work.rejectedPrefixes == 0 do
      throw (IO.userError "the dead plane must supply the first witness")
    checks := checks + work.guardChecks
    complete := complete + work.leafChecks
  let endTime ← IO.monoNanosNow
  unless checks == 6*n && complete == 6 &&
      ((ready.query (fun _ => false)).1.map (agrees r readings.requests)).getD false do
    throw (IO.userError "the complete assignment replayed old checks or lost its witness")
  IO.println s!"{n} readings: six queries took {(endTime-start)/1000} μs; {checks} guard checks and {complete} complete assignments."

private def sharedKeyViews : IO Unit := do
  let a : Point := (5,0)
  let b : Point := (-7,0)
  let c : Point := (1,0)
  let base := SiteKeyView.ofArray #[(0,0),a,b,a,c,(0,1)]
  let outer := base.slice 1 4 (by decide)
  let left := outer.slice 0 3 (by decide)
  let right := outer.slice 1 3 (by decide)
  have leftKeys : left.sites = [a,b,a] := by decide
  have rightKeys : right.sites = [b,a,c] := by decide
  let onlyA : Config := fun point => point == a
  let onlyB : Config := fun point => point == b
  unless (left.encode onlyA).val == 5 && (left.encode onlyB).val == 2 &&
      (right.encode onlyA).val == 2 && (right.encode onlyB).val == 1 do
    throw (IO.userError "overlapping views lost duplicate slots or changed variable identities")
  let clause : LocalClause Point := ⟨[a,b,c],fun seed => seed a && !seed b,fun _ _ same => by
    dsimp only
    rw [same a (by simp),same b (by simp)]⟩
  let cache := (SeparatorTree.leaf clause).demand [a,b,a] (by simp [SeparatorTree.scope,clause])
  let (pass,warm,_) := cache.queryView left leftKeys onlyA
  let (fail,full,_) := warm.query onlyB
  let (passAgain,_,positiveHit) := full.query onlyA
  have orderKeys : ([a,c,b].filter fun point => ![c].contains point) ++ [a] = [a,b,a] := by decide
  let order : SeparatorTree.BoundaryOrder [a,b,a] :=
    orderKeys ▸ ((SeparatorTree.BoundaryOrder.ofList [a,c,b]).remove [c]).append [a]
  let inconsistent : SiteBits [a,b,a] := ⟨4,by decide⟩
  let moved := (order.remove [a]).append [a]
  let fill := order.paste inconsistent (fun p => p == c)
  unless order.slotIndex? a == some 0 && order.slotIndex? b == some 1 &&
      (order.slotIndex? c).isNone && !fill a && !fill b && fill c &&
      moved.slotIndex? b == some 0 && moved.slotIndex? a == some 1 &&
      (moved.paste (moved.encode onlyA) (fun _ => false)) a do
    throw (IO.userError "indexed boundary reads changed the first occurrence or the exterior")
  let (failAgain,_,negativeHit) := full.queryOrder order onlyB
  unless (pass.map (fun grid => grid a && !grid b)).getD false &&
      passAgain.isSome && fail.isNone && failAgain.isNone &&
      positiveHit.hits == 1 && negativeHit.hits == 1 && full.localEntries == 2 do
    throw (IO.userError "the two encoding paths did not share positive and negative cache entries")
  let other := (SeparatorTree.leaf clause).demand [b,a,c] (by simp [SeparatorTree.scope,clause])
  let (first,warmed,_) := other.queryView right rightKeys onlyA
  let (second,_,newKey) := warmed.queryView right rightKeys (fun point => onlyA point || point == c)
  unless (first.map (fun grid => !grid c)).getD false &&
      (second.map (fun grid => grid c)).getD false && newKey.misses == 1 do
    throw (IO.userError "sharing the backing array merged distinct inputs")
  IO.println "Nested overlapping views preserved duplicate slots and shared both cache outcomes."

@[noinline] private def positionalKey (keys : List Point) (config : Config) : Nat :=
  packBits (fun i => config (keys[i]?.getD (0,0))) 0 keys.length

@[noinline] private def timeKeys (encode : Config → Nat) (rounds : Nat) : IO (Nat × Nat) := do
  let start ← IO.monoNanosNow
  let mut checksum := 0
  for i in [:rounds] do
    let input : Config := fun p => p.1.toNat % 11 == i % 11 || p.1.toNat % 17 == i % 17
    checksum := checksum + encode input
  let finish ← IO.monoNanosNow
  return ((finish-start)/1000,checksum)

private def keyBenchmark (width rounds : Nat) (viewFirst : Bool) : IO Unit := do
  let keys : List Point := (List.range width).map (fun i => (Int.ofNat i,1))
  let view := (paddedView keys).val
  let reference := timeKeys (positionalKey keys) rounds
  let sequential := timeKeys (fun input => (encodeSites keys input).val) rounds
  let shared := timeKeys (fun input => (view.encode input).val) rounds
  let ((referenceTime,a),(sequentialTime,b),(viewTime,c)) ←
    if viewFirst then do
      let x ← shared
      let y ← sequential
      let z ← reference
      pure (z,y,x)
    else do
      let x ← reference
      let y ← sequential
      let z ← shared
      pure (x,y,z)
  unless a == b && b == c do
    throw (IO.userError "boundary encoding benchmark checksums differed")
  IO.println s!"{rounds} encodings at width {width}: positional {referenceTime} μs, sequential {sequentialTime} μs, shared view {viewTime} μs."

@[noinline] private def timeReads (read : Config) (queries : List Point) : IO (Nat × Nat) := do
  let start ← IO.monoNanosNow
  let mut hits := 0
  for point in queries do
    if read point then
      hits := hits + 1
  let finish ← IO.monoNanosNow
  return ((finish-start)/1000,hits)

private def readBenchmark (width rounds : Nat) (indexFirst : Bool) : IO Unit := do
  let address (i : Nat) : Point := (Int.ofNat (4*i+1),-5)
  let keys := (List.range width).map address
  let order := SeparatorTree.BoundaryOrder.ofList keys
  let code := encodeSites keys (fun p => p.1 % 3 == 1)
  let outside : Config := fun p => p.1 % 7 == 2
  let reference := pasteRegion keys (decodeSites keys code) outside
  let indexed := order.paste code outside
  let queries := (List.range rounds).map fun i =>
    let p := address ((53*i+i/13) % width)
    if i % 4 == 0 then (p.1+1,p.2) else p
  let ((listTime,a),(indexTime,b)) ←
    if indexFirst then do
      let indexedResult ← timeReads indexed queries
      let listResult ← timeReads reference queries
      pure (listResult,indexedResult)
    else do
      let listResult ← timeReads reference queries
      let indexedResult ← timeReads indexed queries
      pure (listResult,indexedResult)
  unless a == b && queries.all (fun p => indexed p == reference p) do
    throw (IO.userError "the packed boundary read benchmark disagreed pointwise")
  IO.println s!"{rounds} reads at width {width}: list {listTime} μs, ranked tree {indexTime} μs."

private def repeatedWireSlots : IO Unit := do
  let a : Point := (4,0)
  let b : Point := (-5,0)
  let c : Point := (0,0)
  let d : Point := (-3,0)
  let parent := SeparatorTree.BoundaryOrder.ofList [a,c,a]
  let child := [a,b,c,b,a,d]
  let plan := SeparatorTree.PortWires.compile parent child
  let encoded : SiteBits [a,c,a] := ⟨6,by decide⟩
  let known := encodeSites child (parent.paste encoded (fun _ => false))
  let read (point : Point) := (plan.complete known (fun p => p == point)).val
  unless plan.openSlots == [(b,1),(b,3),(d,5)] &&
      read a == 4 && read b == 14 && read c == 4 && read d == 36 do
    throw (IO.userError "a wire changed duplicate output slots or ignored a fixed first occurrence")
  let edits := plan.edits
  let zero : SiteBits child := ⟨0,by decide⟩
  let afterBoth := (edits.at d).assign ((edits.at b).assign zero true) true
  let afterClear := (edits.at b).assign afterBoth false
  let afterRepeat := (edits.at b).assign afterClear false
  let afterPinned := (edits.at c).assign afterRepeat false
  unless (edits.at b).offsets == [3,1] &&
      (SeparatorTree.mergePortKey known afterBoth).val == 46 &&
      (SeparatorTree.mergePortKey known afterClear).val == 36 &&
      (SeparatorTree.mergePortKey known afterPinned).val == 36 &&
      ((edits.at b).assign afterClear ((edits.at b).remember afterBoth)).val == afterBoth.val &&
      ((edits.at c).assign afterBoth ((edits.at c).remember afterBoth)).val == afterBoth.val do
    throw (IO.userError "a repeated assignment flipped an unchanged value or cleared a fixed port")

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
  let (sparse,_,_) := (plan.prepareSparse rule []).query (fun _ => false)
  let (sparseFailure,_,_) := (impossible.prepareSparse rule []).query (fun _ => false)
  unless (sparse.map (fun seed => seed (1,0) && seed (3,0) && agrees life plan.requests seed)).getD false &&
      sparseFailure.isNone do
    throw (IO.userError "depth-first shared assignments lost the common witness or returned a spurious one")
  IO.println "Two hidden separator bits were recovered jointly, and an incompatible target was rejected."

private def migration (rule : LocalPolynomialRule r) : IO Unit := do
  let left : ReadingTree 11 := .leaf ⟨0,0,1,true⟩
  let middleRight : ReadingTree 11 := .join (.leaf ⟨0,2,1,true⟩) (.leaf ⟨0,4,1,true⟩)
  let first :: rest := fixturePins | throw (IO.userError "missing fixed cells")
  let fixed := rest.foldl (fun prior q => ReadingTree.join prior (.leaf q)) (.leaf first)
  let old := (left.join middleRight).join fixed
  let new := left.join (middleRight.join fixed)
  let seams : List Point := [(1,0),(3,0)]
  let (witness,warm,_) := (old.prepareSparse rule seams).query (pin 3)
  let (failed,mixed,_) := warm.query (pin 0)
  let moved := mixed.reassociate
  let (kept,_,goodHit) := moved.query (pin 3)
  let (stillFailed,_,badHit) := moved.query (pin 0)
  let (unseen,afterMiss,miss) := moved.query (pin 1)
  let (freshUnseen,_,coldMiss) := (new.prepareSparse rule seams).query (pin 1)
  let some before := witness | throw (IO.userError "original witness missing")
  let some after := kept | throw (IO.userError "reassociated witness missing")
  let checkedSites := seams ++ fixturePins.map Reading.site
  unless failed.isNone && stillFailed.isNone && unseen.isNone && agrees r new.requests after &&
      (checkedSites.all fun point => before point == after point) && moved.rootEntries == 2 &&
      goodHit.hits == 1 && goodHit.misses == 0 && goodHit.attempts == 0 &&
      badHit.hits == 1 && badHit.misses == 0 && badHit.attempts == 0 &&
      freshUnseen.isNone && miss.hits > 0 && miss.attempts < coldMiss.attempts &&
      miss.misses > 0 && afterMiss.rootEntries == 3 do
    throw (IO.userError "reassociation lost a prior answer or treated an unseen key as cached")
  IO.println s!"A previously unseen root key after rotation took {miss.attempts} attempts with the prior branches and {coldMiss.attempts} from scratch."
  let base := left.join fixed
  let outer : List Point := [(1,0)]
  let (found,one,_) := (base.prepareSparse rule outer).query (pin 1)
  let (absent,two,_) := one.query (pin 0)
  let right : Reading 11 := ⟨0,4,1,true⟩
  let retained := two.addReading {right with value := false} (by decide)
  let replaced := two.addReading right (by decide)
  let (keptAfterEdit,_,retainedHit) := retained.query (pin 1)
  let (absentAfterEdit,_,negativeHit) := replaced.query (pin 0)
  let (foundNew,filled,recovery) := replaced.query (pin 1)
  let extended := base.join (.leaf right)
  let (coldWitness,_,coldRecovery) := (extended.prepareSparse rule outer).query (pin 1)
  let (_,_,replacementHit) := filled.query (pin 1)
  let some oldGrid := found | throw (IO.userError "the old request should admit a witness")
  let some newGrid := foundNew | throw (IO.userError "an invalidated witness hid an admissible key")
  unless two.rootEntries == 2 && retained.rootEntries == 2 && replaced.rootEntries == 1 &&
      filled.rootEntries == 2 && absent.isNone && absentAfterEdit.isNone &&
      (keptAfterEdit.map (agrees r (base.requests ++ [{right with value := false}]))).getD false &&
      !oldGrid (3,0) && newGrid (3,0) && newGrid (1,0) &&
      agrees r (base.requests ++ [right]) newGrid &&
      retainedHit.hits == 1 && retainedHit.misses == 0 && retainedHit.attempts == 0 &&
      negativeHit.hits == 1 && negativeHit.misses == 0 && negativeHit.attempts == 0 &&
      (coldWitness.map (agrees r extended.requests)).getD false &&
      recovery.hits == 1 && recovery.attempts < coldRecovery.attempts &&
      replacementHit.hits == 1 && replacementHit.attempts == 0 do
    throw (IO.userError "strengthening lost a compatible answer or failed to replace an invalid witness")
  let (_,initiallyWarm,_) := (base.prepareSparse rule seams).query (pin 1)
  let widened := initiallyWarm.addReading right (by decide)
  let (incompatible,_,changedMiss) := widened.query (pin 1)
  unless initiallyWarm.rootEntries == 1 && widened.rootEntries == 0 &&
      incompatible.isNone && changedMiss.hits == 1 && changedMiss.misses > 0 do
    throw (IO.userError "widening the root lost a compatible child or reused its root answer")
  let both := (left.join (.leaf {right with value := false})).join fixed
  let (beforeJoin,seen,_) := (both.prepareSparse rule outer).query (pin 1)
  let conjunct : Reading 11 := ⟨0,2,1,true⟩
  let changedChild := seen.addReading conjunct (by decide)
  let (conflict,_,childWork) := changedChild.query (pin 1)
  let (coldConflict,_,coldChildWork) := ((both.join (.leaf conjunct)).prepareSparse rule outer).query (pin 1)
  unless beforeJoin.isSome && changedChild.rootEntries == 0 && conflict.isNone && coldConflict.isNone &&
      childWork.hits == coldChildWork.hits && childWork.misses == coldChildWork.misses &&
      childWork.attempts == coldChildWork.attempts do
    throw (IO.userError "a subtree was reused after adding a hidden shared variable to its interface")
  IO.println s!"Rebracketing preserved two answers with zero attempts. Adding a reading recovered a different witness in {recovery.attempts} attempts with the old subtree and {coldRecovery.attempts} from scratch."

private theorem orderChange_keys :
    let x : Point := (0,0)
    let y : Point := (1,0)
    let ab := SeparatorTree.childBoundary [] (regionUnion [x,y] [x]) [y]
    let before := SeparatorTree.childBoundary ab [x,y] [x]
    let after := SeparatorTree.childBoundary [] [x,y] (regionUnion [x] [y])
    before = [y,x] ∧ after = [x,y] ∧
      (encodeSites before (fun point => point == x)).val = (encodeSites after (fun point => point == y)).val := by
  decide

private def orderChange : IO Unit := do
  let x : Point := (0,0)
  let y : Point := (1,0)
  let active : SeparatorTree Point := .leaf ⟨[x,y],fun seed => seed x,fun _ _ same => same x (by simp)⟩
  let inert : SeparatorTree Point := .leaf ⟨[],fun _ => true,fun _ _ _ => rfl⟩
  let a := active.join inert
  let b : SeparatorTree Point := .leaf ⟨[x],fun _ => true,fun _ _ _ => rfl⟩
  let c : SeparatorTree Point := .leaf ⟨[y],fun _ => true,fun _ _ _ => rfl⟩
  let withX : Config := fun point => point == x
  let withY : Config := fun point => point == y
  let neither : Config := fun _ => false
  let (accepted,warm,_) := ((a.join b).join c).demand [] (by simp) |>.query withX
  let changed := warm.rotate a b c (by simp)
  let (oldA,_) := warm.branches.1.branches
  let (newA,newBC) := changed.branches
  let (newB,newC) := newBC.branches
  let (rightAssignment,_,successHit) := newA.query withX
  let (knownFailure,_,negativeHit) := newA.query neither
  let (newFailure,updated,miss) := newA.query withY
  let (_,_,nestedHit) := newA.branches.1.query withX
  let (_,_,retainedB) := newB.query withX
  let (_,_,retainedC) := newC.query withX
  unless accepted.isSome && (oldA.cached withX).any Option.isSome && newA.localEntries == oldA.localEntries &&
      (rightAssignment.map (fun seed => seed x && !seed y)).getD false &&
      (newA.cached withY).isNone && newFailure.isNone && miss.misses > 0 &&
      (updated.cached withY).any Option.isNone &&
      successHit.hits == 1 && successHit.attempts == 0 && knownFailure.isNone &&
      negativeHit.hits == 1 && negativeHit.attempts == 0 &&
      nestedHit.hits == 1 && nestedHit.attempts == 0 &&
      retainedB.hits == 1 && retainedB.attempts == 0 &&
      retainedC.hits == 1 && retainedC.attempts == 0 do
    throw (IO.userError "rotation lost a prior key, its child cache, or its address interpretation")
  IO.println "Across a bit permutation, a prior success, a prior failure, and a nested entry all hit. The unseen assignment sharing the old integer code was rejected."

private def physicalOrderChange (rule : LocalPolynomialRule r) : IO Unit := do
  let a : ReadingTree 11 := .leaf ⟨0,2,1,true⟩
  let b : ReadingTree 11 := .leaf ⟨0,0,1,true⟩
  let c := withPins (ReadingTree.leaf (⟨0,4,1,true⟩ : Reading 11)) fixturePins
  let old := (a.join b).join c
  let .join (.join left middle) right := old.clauses rule | throw (IO.userError "unexpected clause structure")
  let oldLeft := SeparatorTree.childBoundary
    (SeparatorTree.childBoundary [] (left.join middle).scope right.scope) left.scope middle.scope
  let newLeft := SeparatorTree.childBoundary [] left.scope (middle.join right).scope
  unless oldLeft == [(3,0),(1,0)] && newLeft == [(1,0),(3,0)] do
    throw (IO.userError s!"expected a physical boundary permutation, obtained {oldLeft} and {newLeft}")
  let (_,warm,_) := ((left.join middle).join right).demand [] (by simp) |>.query (pin 0)
  let moved := warm.rotate left middle right (by simp)
  let (answer,_,work) := moved.branches.1.query (pin 3)
  unless (answer.map (fun seed => agrees r old.requests (source seed))).getD false && work.hits == 1 && work.attempts == 0 do
    throw (IO.userError "a translated physical boundary key failed to select the original witness")
  IO.println "A reordered physical interface hit an existing entry and agreed with planar replay."

private def indexedPriority : IO Unit := do
  let x : Point := (-3,2)
  let y : Point := (4,2)
  let z : Point := (100,2)
  let outside : Point := (900,2)
  let left : SeparatorTree.Witness := .join [z] (.leaf (fun _ => false)) (.leaf (fun _ => true))
  let right : SeparatorTree.Witness := .join [x,y] (.leaf (fun _ => false)) (.leaf (fun _ => true))
  let witness := SeparatorTree.Witness.join [x,x] left right
  let index := witness.index
  let shared := witness.indexShared
  let over := index.overlay [(x,false),(x,true),(z,true),(z,false)]
  unless index.entries == 2 && witness.indexWrites == 5 &&
      index.hasOverride x && index.read x && index.hasOverride y && !index.read y &&
      !index.hasOverride z && index.read z && !index.hasOverride outside && index.read outside &&
      shared.writes == 5 && ([x,y,z,outside].all fun point => shared.index.read point == witness.read point) &&
      over.entries == 3 && !over.read x && over.read z && !over.read y && over.read outside do
    throw (IO.userError "index changed overlap priority, duplicate keys, or the rightmost fallback")
  let compatible := SeparatorTree.Witness.join [z,x,x] left (.leaf (fun _ => false))
  let fast := compatible.indexShared
  let mismatched := SeparatorTree.Witness.join [x] left (.leaf (fun _ => true))
  let rebuilt := mismatched.indexShared
  let prepared := SeparatorTree.Witness.merge (.grown [z] [x,x] [z,x,x] rfl) left (.leaf (fun _ => false))
  let recorded := prepared.indexShared
  let stale := SeparatorTree.Witness.merge (.grown [x] [] [x] rfl) left (.leaf (fun _ => true))
  let fallback := stale.indexShared
  unless fast.writes == 3 && fast.prefixChecks == 1 && fast.index.entries == 2 &&
      !fast.index.read z && fast.index.read x && !fast.index.read outside &&
      rebuilt.writes == 2 && rebuilt.prefixChecks == 1 && !rebuilt.index.hasOverride z && rebuilt.index.read z &&
      recorded.writes == fast.writes && recorded.prefixChecks == 0 &&
      recorded.preparedHits == 1 && recorded.preparedChecks == 1 &&
      ([x,y,z,outside].all fun pt => recorded.index.read pt == fast.index.read pt) &&
      fallback.preparedChecks == 1 && fallback.preparedHits == 0 && fallback.prefixChecks == 1 &&
      ([x,y,z,outside].all fun pt => fallback.index.read pt == rebuilt.index.read pt) do
    throw (IO.userError "sharing a prefix did not preserve the left table and the new right fallback")
  IO.println "Duplicate and overlapping scopes gave two overrides after five insertion calls. A hidden left decision and points outside the index use the original fallback."

private def orderedGeometry : IO Unit := do
  let a : Point := (-4,9)
  let b : Point := (7,9)
  let c : Point := (32,9)
  let left : SeparatorTree Point := .leaf ⟨[b,a,b],fun _ => true,fun _ _ _ => rfl⟩
  let right : SeparatorTree Point := .leaf ⟨[c,b,c,a],fun _ => true,fun _ _ _ => rfl⟩
  let lo := SeparatorTree.ScopePlan.prepare left
  let hi := SeparatorTree.ScopePlan.prepare right
  let ports := lo.ports hi [a,c,a]
  let scope := (SeparatorTree.ScopePlan.prepare (left.join right)).geometry.sites
  let test (keys : List Point) (within : ∀ point ∈ keys, point ∈ (left.join right).scope) :=
    lo.indexedPorts hi keys (SeparatorTree.AddressIndex.ofList keys) within
  let allFixed := test [a,b,c] (by simp [left,right,SeparatorTree.scope,a,b,c] <;> grind)
  let partlyFixed := test [a,c,a] (by simp [left,right,SeparatorTree.scope,a,b,c] <;> grind)
  let retained := test [a,b,b,a] (by simp [left,right,SeparatorTree.scope,a,b,c] <;> grind)
  let bigRight : SeparatorTree Point := .leaf ⟨(List.range 20).map fun (i : Nat) => ((i : Int),0),fun _ => true,fun _ _ _ => rfl⟩
  let wide := lo.indexedPorts (SeparatorTree.ScopePlan.prepare bigRight) [a]
    (SeparatorTree.AddressIndex.ofList [a]) (by
      intro point listed
      have hit : point = a := by simpa using listed
      subst point
      exact (SeparatorTree.mem_join_scope _ _ _).mpr (Or.inl (by simp [left,SeparatorTree.scope])))
  let original := SeparatorTree.BoundaryOrder.ofList [a,c,b,a,c,b]
  let edited := (original.remove [c,c,(99,99)]).append [a,c,b]
  let leftOrder := lo.leftPortOrder hi (SeparatorTree.BoundaryOrder.ofList [a,c,a]) (by
    simp [left,right,SeparatorTree.scope,a,b,c] <;> grind)
  let wholePlan := SeparatorTree.ScopePlan.prepare (left.join right)
  let projected := wholePlan.leftOrderAt (SeparatorTree.BoundaryOrder.ofList [a,c,a]) (by
    simp [left,right,SeparatorTree.scope,a,b,c] <;> grind) 40
  unless scope == [b,a,b,c,c] && ports.lo == [a,a,b,b] && ports.hi == [a,c,a,b] && ports.free == [b,b] &&
      allFixed.ordered.free.isEmpty && !allFixed.scannedLeftScope && allFixed.leftErases == 2 &&
      partlyFixed.ordered.lo == ports.lo && partlyFixed.ordered.hi == ports.hi && partlyFixed.ordered.free == ports.free &&
      partlyFixed.scannedLeftScope && !partlyFixed.reusedLeftBoundary &&
      retained.reusedLeftBoundary && retained.ordered.lo == [a,b,b,a] && !retained.scannedLeftScope &&
      retained.leftErases == 0 && partlyFixed.usedRightOrder && !wide.usedRightOrder && wide.ordered.hi.isEmpty &&
      edited.toList == [a,b,a,b,a,c,b] && edited.select [b,a,b] == [a,b,a,b,a,b] && edited.select [c] == [c] &&
      (edited.encode (fun p => p == a)).val == 21 && leftOrder.toList == ports.lo &&
      projected.toList == ports.lo && (projected.encode (fun p => p == b)).val == 12 &&
      original.select [c,c,a] == [a,c,a,c] && (edited.select [(900,0)]).isEmpty do
    throw (IO.userError "geometry changed the address order or discarded the repetitions of the reference lists")
  IO.println "Repeated slots survive projection. A covered seam skips the left scope scan and an unchanged left boundary is reused."

private def projectionWork {shape : SeparatorTree Point} :
    (plan : SeparatorTree.ScopePlan shape) → (keys : List Point) → SeparatorTree.AddressIndex keys →
    SeparatorTree.BoundaryOrder keys → (∀ point ∈ keys, point ∈ shape.scope) → Nat × Nat × Nat × Nat × Nat
  | .leaf _ _, _, _, _, _ => (0,0,0,0,0)
  | .join (left := left) (right := right) lo hi _, keys, index, order, within =>
    let child := lo.indexedPortsFromOrder hi keys index order within
    let (oldLo,scanLo,eraseLo,oldRightLo,probesLo) := projectionWork lo child.ordered.lo child.loIndex child.loOrder
      (fun p h => SeparatorTree.childBoundary_subset keys left.scope right.scope p (child.ordered.lo_eq ▸ h))
    let (oldHi,scanHi,eraseHi,oldRightHi,probesHi) := projectionWork hi child.ordered.hi child.hiIndex child.hiOrder
      (fun p h => SeparatorTree.childBoundary_subset keys right.scope left.scope p (child.ordered.hi_eq ▸ h))
    let visits := lo.geometry.sites.length
    (oldLo + oldHi + visits,
      scanLo + scanHi + (if child.scannedLeftScope then visits else 0),
      eraseLo + eraseHi + child.leftErases,
      oldRightLo + oldRightHi + keys.length,
      probesLo + probesHi + (if child.usedRightOrder then hi.geometry.sites.length else 0))

@[noinline] private def timePreparation {tree : SeparatorTree Point} {boundary : List Point}
    (prepare : Unit → SeparatorTree.Demand tree boundary) (edited : Config) :
    IO (Nat × Nat × SeparatorTree.CacheWork × SeparatorTree.CacheWork) := do
  let start ← IO.monoNanosNow
  let built := prepare ()
  let finish ← IO.monoNanosNow
  let (good,warm,accepted) := built.query (fun _ => true)
  let (bad,_,rejected) := warm.query edited
  let checked ← IO.monoNanosNow
  unless built.localEntries == 0 && (good.map (fun grid => boundary.all grid)).getD false && bad.isNone do
    throw (IO.userError "a prepared geometry failed the admission checks")
  return ((finish-start)/1000,(checked-finish)/1000,accepted,rejected)

-- This fixture exposes every shared site, so left projection is just stable restriction.
private def coveredListAt {shape : SeparatorTree Point} : SeparatorTree.ScopePlan shape → List Point → Nat → List Point
  | .join lo _ _, keys, depth+1 => coveredListAt lo (lo.restrict keys) depth
  | _, keys, _ => keys

@[noinline] private def timeProjection (build : Unit → α) : IO (Nat × α) := do
  let start ← IO.monoNanosNow
  let result := build ()
  let finish ← IO.monoNanosNow
  return ((finish-start)/1000,result)

private def wireBenchmark (width rounds : Nat) (sparseFirst : Bool) : IO Unit := do
  let fixed : List Point := (List.range width).map (fun i => (Int.ofNat i,3))
  let openSites : List Point := (List.range 8).map (fun i => (-1-Int.ofNat i,3))
  let child := fixed ++ openSites ++ openSites
  let parent := SeparatorTree.BoundaryOrder.ofList fixed
  let given := encodeSites fixed (fun point => point.1 % 3 == 0)
  let (compileTime,plan) ← timeProjection (fun _ => SeparatorTree.PortWires.compile parent child)
  let (prepackTime,base) ← timeProjection (fun _ => encodeSites child (parent.paste given (fun _ => false)))
  let rows : List Config := (List.range rounds).map (fun i p => i.testBit (-p.1-1).toNat)
  let reference (row : Config) := (encodeSites child (parent.paste given row)).val
  let packed (row : Config) := (plan.complete base row).val
  let measure (read : Config → Nat) := timeProjection (fun _ => rows.foldl (fun sum row => sum + read row) 0)
  let ((listTime,a),(sparseTime,b)) ←
    if sparseFirst then do
      let sparse ← measure packed
      let list ← measure reference
      pure (list,sparse)
    else do
      let list ← measure reference
      let sparse ← measure packed
      pure (list,sparse)
  unless a == b && plan.openSlots.length == 16 && rows.all (fun row => reference row == packed row) do
    throw (IO.userError "split child keys differed from full re-encoding")
  IO.println s!"{rounds} candidates at width {width+16}, 16 open slots. Compile {compileTime} μs, prepack {prepackTime} μs, full {listTime} μs, sparse {sparseTime} μs."

@[noinline] private def sumCandidateKeys (assign : κ → Bool → ρ → ρ) (read : ρ → Nat) :
    List κ → ρ → Nat
  | [], base => read base
  | site::rest, base =>
    sumCandidateKeys assign read rest (assign site false base) +
      sumCandidateKeys assign read rest (assign site true base)

private def editBenchmark (width : Nat) (editsFirst : Bool) : IO Unit := do
  let fixed : List Point := (List.range width).map (fun i => (Int.ofNat i,3))
  let openSites : List Point := (List.range 10).map (fun i => (-1-Int.ofNat i,3))
  let child := fixed ++ openSites ++ openSites
  let schedule := openSites ++ [(-1,3)]
  let parent := SeparatorTree.BoundaryOrder.ofList fixed
  let given := encodeSites fixed (fun point => point.1 % 3 == 0)
  let plan := SeparatorTree.PortWires.compile parent child
  let known := encodeSites child (parent.paste given (fun _ => false))
  let (setup,steps) ← timeProjection (fun _ =>
    let edits := plan.edits
    schedule.map fun p => (⟨p,edits.at p⟩ : Σ point, SeparatorTree.PortEdit fixed child point))
  let zero : SiteBits child := ⟨0,Nat.two_pow_pos _⟩
  let rebuild := timeProjection (fun _ => sumCandidateKeys
    (fun p value (prev : Config) => fun q => if q = p then value else prev q)
    (fun row => (plan.complete known row).val) schedule (fun _ => false))
  let incremental := timeProjection (fun _ => sumCandidateKeys
    (fun step value openKey => step.2.assign openKey value)
    (fun openKey => (SeparatorTree.mergePortKey known openKey).val) steps zero)
  let ((oldTime,a),(newTime,b)) ←
    if editsFirst then do
      let newResult ← incremental
      let oldResult ← rebuild
      pure (oldResult,newResult)
    else do
      let oldResult ← rebuild
      let newResult ← incremental
      pure (oldResult,newResult)
  unless a == b && plan.openSlots.length == 20 && steps.length == 11 do
    throw (IO.userError "the incremental branch trace disagreed with sparse reconstruction")
  IO.println s!"2048 candidates at width {width+20}: edit setup {setup} μs, sparse {oldTime} μs, incremental {newTime} μs."

private def branchOrderRegression : IO Unit := do
  for (weights,expected) in [([5,1],(14,13)),([1,5],(22,11))] do
    let choices := [false,true].flatMap fun first =>
      [false,true].map fun second => if weights.head? == some 5 then (first,second) else (second,first)
    let first := ((choices.findIdx? fun (a,b) => a && !b).map (·+1)).getD choices.length
    let observed := (SeparatorTree.fullBranchInspections weights,SeparatorTree.prefixBranchInspections weights first)
    unless observed == expected do
      throw (IO.userError "the full-search order example did not reverse at the first witness")
  IO.println "The heavier-first order uses 14 rather than 22 inspections for exhaustive search, and 13 rather than 11 before the first witness."

private def wireJoinRegression (repeatAddress : Bool) : IO Unit := do
  let originalHidden : List Point := (List.range 5).map (fun i => (-1-Int.ofNat i,0))
  let hidden := if repeatAddress then originalHidden ++ [(-1,0)] else originalHidden
  let leftSlots : List Point := (List.range 64).map (fun i => (Int.ofNat i,1))
  let rightSlots : List Point := (List.range 64).map (fun i => (Int.ofNat i,2))
  let clause (external : List Point) (value : Bool) : LocalClause Point :=
    ⟨external ++ hidden,fun seed => hidden.all (fun p => seed p == value),fun a b same => by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true]
      constructor
      · intro good point occurs
        rw [← same point (List.mem_append_right _ occurs)]
        exact good point occurs
      · intro good point occurs
        rw [same point (List.mem_append_right _ occurs)]
        exact good point occurs⟩
  for want in [true,false] do
    let left := SeparatorTree.leaf (clause leftSlots true)
    let right := SeparatorTree.leaf (clause rightSlots want)
    let tree := left.join right
    let boundary := leftSlots ++ rightSlots
    have within : ∀ p ∈ boundary, p ∈ tree.scope := by
      intro p listed
      apply (SeparatorTree.mem_join_scope left right p).mpr
      rcases List.mem_append.mp listed with onLeft | onRight
      · exact Or.inl (List.mem_append_left _ onLeft)
      · exact Or.inr (List.mem_append_left _ onRight)
    let original := tree.demand boundary within
    let indexed := (SeparatorTree.ScopePlan.prepare tree).demand boundary within
    let pins : Config := fun p => p.1 % 3 == 0
    let (answer,warmed,work) := indexed.query pins
    let (ref,_,refWork) := original.query pins
    let (_,_,hit) := warmed.query pins
    let counters (w : SeparatorTree.CacheWork) := (w.hits,w.misses,w.attempts)
    unless answer.isSome == want && ref.isSome == want &&
        counters work == counters refWork && work.attempts ≥ 32 && hit.hits == 1 && hit.attempts == 0 do
      throw (IO.userError "the wired join changed search, admission, or cached work")
    if let some witness := answer then
      unless hidden.all witness && boundary.all (fun p => witness p == pins p) do
        throw (IO.userError "the wired join lost the common assignment")
    IO.println s!"Wide join with {hidden.length} writes and right phase {want}: {work.attempts} attempts and a warm replay without search."

set_option exponentiation.threshold 1024 in
private def geometryBenchmark (n : Nat) (indexFirst : Bool) : IO Unit := do
  let site (i : Nat) : Point := ((2*i : Nat),2^300)
  let obs (i : Nat) : SeparatorTree Point :=
    let a := site i
    let b := site (i+1)
    .leaf ⟨[a,b],fun seed => seed a && seed b,fun _ _ same => by
      dsimp only
      rw [same a (by simp),same b (by simp)]⟩
  let tree := (List.range (n-1)).foldl (fun tree i => tree.join (obs (i+1))) (obs 0)
  let expose := (List.range (n+1)).map site
  let boundary := (Std.TreeSet.ofList (SeparatorTree.restrict expose tree.scope)).toList
  have within : ∀ point ∈ boundary, point ∈ tree.scope := by
    intro point listed
    have found : point ∈ SeparatorTree.restrict expose tree.scope := by
      simpa only [boundary,Std.TreeSet.mem_toList,Std.TreeSet.mem_iff_contains,Std.TreeSet.contains_ofList,
        List.contains_iff_mem] using listed
    exact ((SeparatorTree.mem_restrict point ..).mp found).2
  let slow : Unit → SeparatorTree.Demand tree boundary := fun _ => tree.demand boundary within
  let fast : Unit → SeparatorTree.Demand tree boundary := fun _ => (SeparatorTree.ScopePlan.prepare tree).demand boundary within
  let edited : Config := fun point => point != site (n/2)
  let ((slowTime,slowQuery,refCost,refBadCost),(fastTime,fastQuery,gotCost,gotBadCost)) ←
    if indexFirst then do
      let new ← timePreparation fast edited
      let old ← timePreparation slow edited
      pure (old,new)
    else do
      let old ← timePreparation slow edited
      let new ← timePreparation fast edited
      pure (old,new)
  let counts (work : SeparatorTree.CacheWork) := (work.hits,work.misses,work.attempts)
  unless counts refCost == counts gotCost && counts refBadCost == counts gotBadCost do
    throw (IO.userError "prepared geometry disagreed with the reference solver")
  IO.println s!"{n} leaves. Reference preparation {slowTime} μs, indexed preparation {fastTime} μs."
  IO.println s!"The admitted and rejected queries took {slowQuery} μs with list reads and {fastQuery} μs with ranked reads."
  let (priorScan,currentScan,erases,rightScan,rightProbes) := projectionWork (SeparatorTree.ScopePlan.prepare tree) boundary
    (SeparatorTree.AddressIndex.ofList boundary) (SeparatorTree.BoundaryOrder.ofList boundary) within
  unless priorScan == n*(n+1)/2-1 && currentScan == 0 && erases == n-1 &&
      rightScan == (n+1)*(n+2)/2-3 && rightProbes == 2*(n-1) do
    throw (IO.userError "the preparation scan counters did not match the covered chain")
  IO.println s!"Left shared-scope visits {priorScan} to {currentScan}, left membership deletions {erases}."
  IO.println s!"Right projection previously read {rightScan} parent slots. It now probes {rightProbes} address buckets."
  let plan := SeparatorTree.ScopePlan.prepare tree
  let order := SeparatorTree.BoundaryOrder.ofList boundary
  let ((listTime,listKeys),(orderTime,last)) ←
    if indexFirst then do
      let shared ← timeProjection (fun _ => plan.leftOrderAt order within (n-1))
      let materialized ← timeProjection (fun _ => coveredListAt plan boundary (n-1))
      pure (materialized,shared)
    else do
      let materialized ← timeProjection (fun _ => coveredListAt plan boundary (n-1))
      let shared ← timeProjection (fun _ => plan.leftOrderAt order within (n-1))
      pure (materialized,shared)
  unless listKeys == [site 0,site 1] && last.toList == listKeys && order.toList == boundary &&
      (last.encode (fun point => point == site 1)).val == 2 do
    throw (IO.userError "the left walk changed the order of the retained boundary")
  IO.println s!"The {n-1}-edge left walk took {listTime} μs with lists and {orderTime} μs with shared positions."

set_option exponentiation.threshold 1024 in
private def longChain (rule : LocalPolynomialRule r) (n : Nat) : IO Unit := do
  unless n ≥ 2 do
    throw (IO.userError "rebracketing requires at least two readings")
  let p := 2^128-1
  let y : Int := 2^300
  let reading (i : Nat) : Reading p := ⟨y,residue p (2*(i : Int)),1,true⟩
  let queries := (List.range n).map reading
  let columns := (List.range (2*n+1)).map fun (i : Nat) => (i : Int)-1
  let fixed : List (Reading p) := columns.flatMap fun x =>
    let lane := residue p x
    if x%2 == 0 then [⟨y-1,lane,0,true⟩,⟨y,lane,0,false⟩,⟨y+1,lane,0,false⟩]
    else [⟨y-1,lane,0,false⟩,⟨y+1,lane,0,false⟩]
  let preceding := ((queries.drop 1).take (n-2)).foldl (fun prior q => ReadingTree.join prior (.leaf q)) (.leaf (reading 0))
  let last := ReadingTree.leaf (reading (n-1))
  let firstPin :: rest := fixed | throw (IO.userError "missing fixed cells")
  let fixedTree := rest.foldl (fun prior q => ReadingTree.join prior (.leaf q)) (.leaf firstPin)
  let plan := (preceding.join last).join fixedTree
  let prepared := plan.prepare rule []
  let some grid := plan.decode rule [] prepared (fun _ => false)
    | throw (IO.userError "connected chain failed to compile")
  unless prepared.work.rows == 16*n-3 && prepared.work.attempts == 18*n-2 && agrees r plan.requests grid &&
      ((List.range (n+1)).all fun (i : Nat) => grid (2*(i : Int)-1,y)) do
    throw (IO.userError "nested connected chain disagreed with the expected table size or planar reads")
  IO.println s!"Connected chain of {n} readings with {n+1} free initial bits: {prepared.work.rows} row slots and {prepared.work.attempts} attempts."
  let exposed : List Point := (List.range (n+1)).map fun (i : Nat) => ((residue p (2*(i : Int)-1)).val,y)
  let cold := plan.prepareSparse rule exposed
  let full : Config := fun _ => true
  let alteredSite : Point := (2*((n/2 : Nat) : Int)-1,y)
  let altered : Config := fun point => point != alteredSite
  let (admitted,warm,first) := cold.query full
  let (rejected,mixed,second) := warm.query altered
  let (sameFailure,afterFailure,failHit) := mixed.query altered
  let (sameWitness,_,goodHit) := afterFailure.query full
  let (_,separate,againCold) := cold.query altered
  let budget := (plan.clauses rule).witnessTableBudget (plan.boundary rule exposed)
  unless cold.rootEntries == 0 && warm.rootEntries == 1 && mixed.rootEntries == 2 && separate.rootEntries == 1 &&
      (admitted.map (agrees r plan.requests)).getD false && rejected.isNone && sameFailure.isNone &&
      (sameWitness.map (agrees r plan.requests)).getD false &&
      failHit.hits == 1 && failHit.misses == 0 && failHit.attempts == 0 && goodHit.hits == 1 &&
      goodHit.attempts == 0 && first.misses == 12*n+3 &&
      second.hits == 1 && second.misses == n/2+3 && second.attempts == n/2+3 && againCold.attempts == n+n/2 &&
      (plan.boundary rule exposed).length == n+1 && budget.rows ≥ 2^(n+1) do
    throw (IO.userError s!"root counts {[cold.rootEntries,warm.rootEntries,mixed.rootEntries,separate.rootEntries]}, admissions {[admitted.isSome,rejected.isSome,sameFailure.isSome,sameWitness.isSome]}, after edit {repr second}, repeated failure {repr failHit}, repeated success {repr goodHit}, cold edit {repr againCold}")
  IO.println s!"{n+1} exposed bits: {first.misses} first-query entries, {second.misses} new entries after one edit, {second.hits} child hits. Warm edit: {second.attempts} attempts, cold edit: {againCold.attempts}."
  let moved := mixed.reassociate
  let (good,_,movedGood) := moved.query full
  let (bad,_,movedBad) := moved.query altered
  let downstream := preceding.join (last.join fixedTree)
  let (newGood,firstRead,newGoodWork) := (downstream.prepareSparse rule exposed).query full
  let (newBad,_,newBadWork) := firstRead.query altered
  unless moved.rootEntries == 2 && (good.map (agrees r downstream.requests)).getD false && bad.isNone &&
      (newGood.map (agrees r downstream.requests)).getD false && newBad.isNone &&
      movedGood.hits == 1 && movedGood.misses == 0 && movedGood.attempts == 0 &&
      movedBad.hits == 1 && movedBad.misses == 0 && movedBad.attempts == 0 &&
      newGoodWork.attempts > 0 && newBadWork.attempts > 0 do
    throw (IO.userError "the long chain lost known answers or the cold comparison did not perform search")
  IO.println s!"Rebracketed {n}-reading chain: two known keys used {movedGood.attempts+movedBad.attempts} attempts after migration and {newGoodWork.attempts+newBadWork.attempts} attempts in a fresh snapshot of the same tree."
  let exclusive : Point := (2*(n : Int)-1,y)
  let lateEdit : Config := fun point => point != exclusive
  let (newKey,_,newKeyWork) := moved.query lateEdit
  let (coldKey,_,coldKeyWork) := (downstream.prepareSparse rule exposed).query lateEdit
  unless (moved.cached lateEdit).isNone && newKey.isNone && coldKey.isNone &&
      newKeyWork.hits > 0 && newKeyWork.attempts < coldKeyWork.attempts do
    throw (IO.userError "an unseen key did not benefit from the reused prefix")
  IO.println s!"An unseen key after rotating the {n}-reading chain took {newKeyWork.attempts} attempts with reuse and {coldKeyWork.attempts} from scratch."
  let rotatedPlan := plan.rotatePrefix n
  let rotated := mixed.reassociatePrefix n
  let (oldGood,_,knownGood) := rotated.query full
  let (oldBad,_,knownBad) := rotated.query altered
  let (coldGood,regenerated,coldWork) := (rotatedPlan.prepareSparse rule exposed).query full
  let headSite : Point := (-1,y)
  let tailSite : Point := (2*(n : Int)-1,y)
  let oldDepths := (mixed.cachedReadDepth full headSite,mixed.cachedReadDepth full tailSite)
  let copiedDepths := (rotated.cachedReadDepth full headSite,rotated.cachedReadDepth full tailSite)
  let freshDepths := (regenerated.cachedReadDepth full headSite,regenerated.cachedReadDepth full tailSite)
  unless (plan.clauses rule).leftDepth == n && (rotatedPlan.clauses rule).leftDepth == 1 &&
      oldDepths == (some n,some 2) && copiedDepths == oldDepths && freshDepths == (some 1,some n) &&
      rotated.cachedReadDepth full (0,y-1) == some 0 && (rotated.cachedReadDepth altered headSite).isNone &&
      (oldGood.map (agrees r rotatedPlan.requests)).getD false && oldBad.isNone &&
      (coldGood.map (agrees r rotatedPlan.requests)).getD false && coldWork.attempts > 0 &&
      knownGood.hits == 1 && knownGood.attempts == 0 && knownBad.hits == 1 && knownBad.attempts == 0 do
    throw (IO.userError s!"prefix rotations changed a cached answer or gave unexpected read depths {repr oldDepths}, {repr copiedDepths}, {repr freshDepths}")
  IO.println s!"After {n-1} prefix rotations, warm queries took zero attempts. Endpoints traverse {n}/2 joins in the retained witness and 1/{n} in a fresh witness ({coldWork.attempts} search attempts)."
  let some (some indexed) := rotated.indexCached full
    | throw (IO.userError "failed to index the retained successful witness")
  let some original := oldGood
    | throw (IO.userError "missing the retained initial state")
  let points := (List.range (2*n+5)).flatMap fun (column : Nat) =>
    ([-2,-1,0,1,2] : List Int).map fun row => ((column : Int)-2,y+row)
  let writes := n*(n+3)/2 + 5*n+2
  unless indexed.entries == 6*n+3 && indexed.read headSite && indexed.read tailSite &&
      indexed.writes == 6*n+3 && indexed.prefixChecks == 0 &&
      indexed.preparedChecks == n-1 && indexed.preparedHits == n-1 &&
      rotated.cachedUnsharedIndexWrites full == some writes &&
      agrees r rotatedPlan.requests indexed.read &&
      (points.all fun point => indexed.read point == original point) &&
      indexed.read ((2^128 : Int)-1,y) == original headSite &&
      (rotated.indexCached altered).any Option.isNone && (rotated.indexCached lateEdit).isNone do
    throw (IO.userError s!"indexed periodic witness failed ({indexed.entries} entries, {indexed.writes} writes, {indexed.prefixChecks} prefix comparisons, {indexed.preparedHits}/{indexed.preparedChecks} prepared matches)")
  IO.println s!"Indexed the retained witness with {indexed.entries} entries using {indexed.writes} insertion calls (reference {writes}) and {indexed.prefixChecks} generic prefix comparisons. {indexed.preparedHits}/{indexed.preparedChecks} prepared splits matched."
  let followup : Reading p := ⟨y+8,residue p 0,1,true⟩
  let edited := plan.join (.leaf followup)
  let attached := mixed.addReading followup (by decide)
  let (warmWitness,_,warmAttach) := attached.query full
  let (coldWitness,_,coldAttach) := (edited.prepareSparse rule exposed).query full
  unless attached.rootEntries == 1 && (warmWitness.map (agrees r edited.requests)).getD false &&
      (coldWitness.map (agrees r edited.requests)).getD false &&
      warmAttach.hits == 1 && warmAttach.misses < coldAttach.misses &&
      warmAttach.attempts < coldAttach.attempts do
    throw (IO.userError "an independent extension did not reuse the complete old subtree")
  IO.println s!"Extended {n}-reading chain: {warmAttach.attempts} attempts with the old subtree, {coldAttach.attempts} from scratch."

def main (args : List String) : IO Unit := do
  if args == ["prefix-live"] then
    livePrefixBenchmark
    return
  if args == ["prefix-pin-mask"] then
    editablePrefixRegression lifeLocalPolynomial
    editablePrefixRegression highLifeLocalPolynomial
    delayedMaskRejection lifeLocalPolynomial 8
    delayedMaskRejection highLifeLocalPolynomial 8
    adaptivePrefixBenchmark lifeLocalPolynomial
    adaptivePrefixBenchmark highLifeLocalPolynomial
    return
  if args == ["prefix-pinned-search"] then
    pinnedPrefixEdit lifeLocalPolynomial
    pinnedPrefixEdit highLifeLocalPolynomial
    pinnedPrefixBenchmark lifeLocalPolynomial
    pinnedPrefixBenchmark highLifeLocalPolynomial
    return
  if args == ["prefix-pin-index"] then
    indexedPinEdit lifeLocalPolynomial
    indexedPinEdit highLifeLocalPolynomial
    indexedPinBenchmark
    return
  if args == ["prefix-auto"] then
    prefixAutoBenchmark lifeLocalPolynomial
    prefixAutoBenchmark highLifeLocalPolynomial
    return
  if args.head? == some "prefix-cache" then
    let directFirst := args == ["prefix-cache","direct-first"]
    prefixCacheEdit lifeLocalPolynomial 8 4 true directFirst
    prefixCacheEdit highLifeLocalPolynomial 8 4 true directFirst
    return
  if args.head? == some "accepted-prefix" then
    prefixAccepted lifeLocalPolynomial 32
    prefixAccepted highLifeLocalPolynomial 32
    prefixAccepted lifeLocalPolynomial 64
    prefixAccepted highLifeLocalPolynomial 64
    return
  if args.head? == some "prefix" then
    prefixPhysical lifeLocalPolynomial 128
    prefixPhysical highLifeLocalPolynomial 128
    return
  if args.head? == some "edits" then
    let first := args == ["edits","incremental-first"]
    editBenchmark 256 first
    editBenchmark 1024 first
    editBenchmark 4096 first
    return
  if args.head? == some "wires" then
    let first := args == ["wires","sparse-first"]
    wireBenchmark 256 32 first
    wireBenchmark 1024 32 first
    wireBenchmark 4096 32 first
    return
  if args.head? == some "reads" then
    let first := args == ["reads","index-first"]
    readBenchmark 256 4096 first
    readBenchmark 1024 4096 first
    readBenchmark 4096 4096 first
    return
  if args.head? == some "keys" then
    let first := args == ["keys","view-first"]
    keyBenchmark 256 64 first
    keyBenchmark 1024 32 first
    keyBenchmark 4096 8 first
    return
  if args.head? == some "geometry" then
    let first := args == ["geometry","index-first"]
    geometryBenchmark 128 first
    geometryBenchmark 256 first
    geometryBenchmark 512 first
    return
  verify lifeLocalPolynomial
  verify highLifeLocalPolynomial
  prefixRepeatedWrite
  prefixMemoIdentity
  prefixMemoReindex
  prefixCacheEdit lifeLocalPolynomial 3 2 false
  prefixCacheEdit highLifeLocalPolynomial 3 2 false
  prefixCacheAutoReindex lifeLocalPolynomial
  prefixCacheAutoReindex highLifeLocalPolynomial
  indexedPinEdit lifeLocalPolynomial
  indexedPinEdit highLifeLocalPolynomial
  pinnedPrefixEdit lifeLocalPolynomial
  pinnedPrefixEdit highLifeLocalPolynomial
  editablePrefixRegression lifeLocalPolynomial
  editablePrefixRegression highLifeLocalPolynomial
  prefixPhysical lifeLocalPolynomial 1
  prefixPhysical highLifeLocalPolynomial 1
  sharedKeyViews
  repeatedWireSlots
  branchOrderRegression
  internalInterface
  wireJoinRegression false
  wireJoinRegression true
  migration lifeLocalPolynomial
  migration highLifeLocalPolynomial
  orderChange
  physicalOrderChange lifeLocalPolynomial
  physicalOrderChange highLifeLocalPolynomial
  indexedPriority
  orderedGeometry
  longChain lifeLocalPolynomial 32
  longChain lifeLocalPolynomial 64
  longChain highLifeLocalPolynomial 32
