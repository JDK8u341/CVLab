import CVLab.HighLifeWindowPlan

open CVLab CVLab.HighLifeRowBlocks
open CVLab.HighLifeRowBlocks.Clause

private def bagNames : Fin 3 → Fin 4 := fun i => if i.val = 2 then 3 else ⟨i.val,by omega⟩

private def joinPlan (localRules : List (Clause (Fin 3)) := []) : Assembly 2 2 2 :=
  ⟨3,fun i => ⟨i.val,by omega⟩,fun i => ⟨i.val+1,by omega⟩,fun i => ⟨2*i.val,by omega⟩,localRules⟩

private def leftBody (bits : Nat) : List (Clause (Fin 4)) :=
  [.arrow 0 0,.arrow 1 1] ++
  (if bits.testBit 0 then [.arrow 0 1] else []) ++
  (if bits.testBit 1 then [.arrow 1 0] else []) ++
  (if bits.testBit 2 then [.pin 1 false] else []) ++
  (if bits.testBit 3 then [.pin 0 true] else [])

private def rightBody (bits : Nat) : List (Clause (Fin 4)) :=
  [.arrow 1 1,.arrow 2 2,.arrow 3 3] ++
  (if bits.testBit 4 then [.arrow 1 2] else []) ++
  (if bits.testBit 5 then [.arrow 2 3] else []) ++
  (if bits.testBit 6 then [.arrow 3 2] else []) ++
  (if bits.testBit 7 then [.pin 2 false] else [])

private def tree (bits : Nat) : NamedNetwork 4 2 :=
  let a := joinPlan (if bits%3 = 0 then [.pin 1 true] else [])
  .join a (.leaf (leftBody bits) (bagNames ∘ a.leftSlot)) (.leaf (rightBody bits) (bagNames ∘ a.rightSlot))

private def formulas (bits : Nat) : List (Clause (Fin 4)) :=
  (if bits%3 = 0 then [.pin 1 true] else []) ++ leftBody bits ++ rightBody bits

private def probes : List (Address 4 × Fin 4) :=
  [(.left (.leaf 0),0),(.left (.leaf 1),1),(.right (.leaf 1),1),(.right (.leaf 2),2),
   (.right (.leaf 3),3),(.bag 1,1)]

private def packet : Batch 4 :=
  .node [.bag 0,.bag 1]
    (.node [.leaf 0,.leaf 1] (.node [.leaf 0] .empty .empty) .empty)
    (.node [.leaf 1,.leaf 2,.leaf 3] .empty .empty)

private def checked : IO Unit := do
  let mut good := 0
  let mut reads := 0
  let mut unions := 0
  for bits in [:256] do
    let view := (tree bits).withWitness
    let constraints := formulas bits
    for root in [:4] do
      let v : Fin 2 → Bool := fun i => root.testBit i.val
      let candidates := (List.range 16).filter fun mask =>
        constraints.all (eval fun i => mask.testBit i.val) &&
          mask.testBit 0 == v 0 && mask.testBit 3 == v 1
      match view.openSession v with
      | none =>
        unless candidates.isEmpty do throw (IO.userError "partition discarded a feasible root boundary")
      | some session =>
        if candidates.isEmpty then throw (IO.userError "partition accepted an impossible root boundary")
        unless view.batch session.requested packet == packet.addresses.map (view.query session.requested) do
          throw (IO.userError "a batched query changed a value, address failure, or output order")
        for (address,key) in probes do
          let expected := candidates.all fun mask => mask.testBit key.val
          unless view.query session.requested address == some expected do
            throw (IO.userError "local witness differs from the global minimum")
          reads := reads+1
        good := good+1
    for p in [:4] do
      for q in [:4] do
        let a : Fin 2 → Bool := fun i => p.testBit i.val
        let b : Fin 2 → Bool := fun i => q.testBit i.val
        if view.summary.check a && view.summary.check b then
          let joined := unionValues a b
          unless view.summary.check joined do
            throw (IO.userError "joining feasible boundaries should be feasible")
          for (route,_) in probes do
            unless view.query joined route == ((view.query a route).bind fun x =>
                (view.query b route).map fun y => x || y) do
              throw (IO.userError "witness bit failed to preserve pointwise union")
            unions := unions+1
  IO.println s!"{good} feasible of 1024 root boundaries; {reads} local reads and {unions} union checks."

private def first : List (Clause (Fin 4)) := [.arrow 0 1]
private def second : List (Clause (Fin 4)) := [.arrow 1 2,.arrow 2 3]
private def plan := joinPlan
private def exampleNet : NamedNetwork 4 2 :=
  .join plan (.leaf first (bagNames ∘ plan.leftSlot)) (.leaf second (bagNames ∘ plan.rightSlot))

private def exampleCertificate :
    NamedNetwork.Represents 4 exampleNet (bagNames ∘ plan.keep)
      (plan.localClauses.map (rename bagNames) ++ first ++ second) :=
  .join plan bagNames (.leaf first _) (.leaf second _) ((checkNamedAssembly_exact plan bagNames first second).mp (by decide))

private theorem usesEdge {cs : List (Clause (Fin 4))} {a b : Fin 4} (mem : .arrow a b ∈ cs) :
    Uses cs b := ⟨_,mem,Or.inr rfl⟩

private def sharedRoute (fromLeft : Bool) :
    ReadName exampleNet (bagNames ∘ plan.keep) (plan.localClauses.map (rename bagNames) ++ first ++ second) :=
  let seam := (checkNamedAssembly_exact plan bagNames first second).mp (by decide)
  if fromLeft then
    ⟨1,.left (.leaf 1),.left plan bagNames
      (.leaf first _ 1 (usesEdge (a := 0) (by simp [first]))) (.leaf second _) seam⟩
  else
    ⟨1,.bag 1,.bag plan bagNames (.leaf first _) (.leaf second _) seam (⟨1,by decide⟩ : Fin plan.size)
      ⟨Clause.arrow (0 : Fin 4) 1,by simp [plan,joinPlan,first],Or.inr rfl⟩⟩

private def innerRoute :
    ReadName exampleNet (bagNames ∘ plan.keep) (plan.localClauses.map (rename bagNames) ++ first ++ second) :=
  ⟨2,.right (.leaf 2),
    .right plan bagNames (.leaf first _) (.leaf second _ 2 (usesEdge (a := 1) (by simp [second])))
      ((checkNamedAssembly_exact plan bagNames first second).mp (by decide))⟩

example (opened : Session exampleNet.withWitness) :=
  opened.decode_common exampleCertificate (fun i : Int => if i%3 = 2 then innerRoute else sharedRoute (i%3 = 0))

private def sinkRoute :
    ReadName exampleNet (bagNames ∘ plan.keep) (plan.localClauses.map (rename bagNames) ++ first ++ second) :=
  ⟨3,.right (.leaf 3),
    .right plan bagNames (.leaf first _) (.leaf second _ 3 (usesEdge (a := 2) (by simp [second])))
      ((checkNamedAssembly_exact plan bagNames first second).mp (by decide))⟩

private def windowWire (i : Int) :
    ReadName exampleNet (bagNames ∘ plan.keep) (plan.localClauses.map (rename bagNames) ++ first ++ second) :=
  if i%5 < 2 then sharedRoute (i%5 = 0) else if i%5 = 2 then innerRoute else sinkRoute

private def checkWindows : IO Unit := do
  let view := exampleNet.withWitness
  let clocks : List Int := [4,1,-1,0,2,-(10^100)+3,1]
  let points : List Point := [(-14,9),(2,-1),(0,4),(0,4),(-90,-10),(10^70,-4),(-3,0),(3,13),(3,14),(3,15)]
  let pixels : List Pixel := clocks.flatMap fun clock => points.map fun p => ⟨clock,p⟩
  let schedule := WindowPlan.compile windowWire pixels
  let replay := schedule.prepareReplay
  unless schedule.keys.length == 3 && schedule.cells.length == pixels.length do
    throw (IO.userError "the mixed window did not compile to exactly its three distinct source names")
  for mask in [:8] do
    let bits := (List.range 3).map (fun i => mask.testBit i)
    unless replayIndexed replay bits == schedule.replay bits do
      throw (IO.userError "direct array replay disagrees with name-indexed replay")
  let aliases := WindowPlan.compile windowWire [⟨1,(0,4)⟩,⟨3,(-2,-16)⟩,⟨1,(9,4)⟩]
  let fixed := WindowPlan.compile windowWire [⟨0,(0,0)⟩,⟨-1,(2,2)⟩,⟨2,(2,-2)⟩,⟨2,(2,-32)⟩]
  unless aliases.keys.isEmpty && fixed.keys.isEmpty do
    throw (IO.userError "constant cells and equal-name implications must require no witness inputs")
  let origin : Point := (-(10^100),-41)
  let compressed := RectanglePlan.compile windowWire (-3) origin (10^100) 96
  let strip := Pixel.rectangle (-3) origin 1 96
  unless compressed.rowPlan.cells.length == 96 && compressed.rowPlan.keys.length == 3 do
    throw (IO.userError "rectangle compilation expanded the horizontal copies")
  for source in [false,true] do
    let wanted : Fin 2 → Bool := fun i => source || i.val == 1
    let some session := view.openSession wanted
      | throw (IO.userError "the window example must accept a true sink")
    let reference (p : Pixel) := read (fun i => source || decide (3 ≤ i%5)) p.clock p.point
    let first := schedule.read view session.requested
    unless first == pixels.map reference && first == pixels.map (fun p => session.decode windowWire p.clock p.point) &&
        session.window windowWire [] == [] do
      throw (IO.userError "general window replay changed the ordering, duplicates, or source identity")
    unless aliases.read view session.requested == [true,true,true] &&
        fixed.read view session.requested == [false,true,false,false] do
      throw (IO.userError "constant recipes disagreed with their expected bits")
    let dense := session.rectangle windowWire (-3) origin 17 96
    unless dense == (Pixel.rectangle (-3) origin 17 96).map reference &&
        compressed.readRows view session.requested == strip.map reference &&
        session.rectangle windowWire (-3) origin 0 13 == [] &&
        session.rectangle windowWire (-3) origin 17 0 == [] do
      throw (IO.userError "row-major dense or compressed rectangle replay differed")
  let a : Fin 2 → Bool := fun i => i.val = 1
  let b : Fin 2 → Bool := fun _ => true
  let bitsA := schedule.sample view a
  let bitsB := schedule.sample view b
  let combined := schedule.replay (List.zipWith (· || ·) bitsA bitsB)
  unless combined == schedule.read view (unionValues a b) &&
      replayIndexed replay (List.zipWith (· || ·) bitsA bitsB) == combined &&
      combined != List.zipWith (· || ·) (schedule.replay bitsA) (schedule.replay bitsB) do
    throw (IO.userError "union must replay the witness bits before applying the cell recipes")
  IO.println s!"Reused one {schedule.cells.length}-cell schedule with {schedule.keys.length} witness reads per session."
  IO.println "A rectangle of width 10^100 retained 96 row recipes and never allocated the dense output."
  IO.println "Direct array and union replay agreed with the named cache; pixelwise union gave a different result."

private def checkPhysical : IO Unit := do
  let wire := fun i : Int => if i%3 = 2 then innerRoute else sharedRoute (i%3 = 0)
  let mut checks := 0
  for source in [false,true] do
    let v := fun i : Fin 2 => source || i.val == 1
    let some opened := exampleNet.withWitness.openSession v
      | throw (IO.userError "a true sink is a feasible boundary")
    for t in [-11,-1,0,1,2,3,4,17,-(10^100)+1] do
      for y in [:80] do
        let p : Point := (9,(y : Int)-40)
        unless opened.decode wire t p == read (fun _ => source) t p do
          throw (IO.userError s!"physical read disagrees with the known least bits at {p}")
        checks := checks+1
  IO.println s!"{checks} signed physical reads through repeated routes to the same name."

private def primal : WitnessView 2 2 := (NamedNetwork.leaf [.arrow 0 1] id).withWitness

private def serial : Assembly 2 2 2 :=
  ⟨3,fun i => ⟨i.val,by omega⟩,fun i => ⟨i.val+1,by omega⟩,fun i => ⟨2*i.val,by omega⟩,[]⟩

private def repeated : Nat → WitnessView 2 2
  | 0 => primal
  | h+1 => let child := repeated h; WitnessView.join serial child child

private def last : Nat → Address 2
  | 0 => .leaf 0
  | h+1 => .right (last h)

private def sharedPacket : Nat → Batch 2
  | 0 => .node (List.replicate 256 (.leaf 0)) .empty .empty
  | h+1 => .node [] .empty (sharedPacket h)

private def checkShared : IO Unit := do
  let depth := 128
  let huge := repeated depth
  let some fromFalse := huge.openSession (fun i => i.val = 1)
    | throw (IO.userError "the repeated summary should accept a false source")
  let some fromTrue := huge.openSession (fun _ => true)
    | throw (IO.userError "the repeated summary should accept a true source")
  let path := last depth
  unless path.depth == depth && huge.query fromFalse.requested path == some false &&
      huge.query fromTrue.requested path == some true do
    throw (IO.userError "shared rightmost lookup failed to follow the requested boundary")
  let many := sharedPacket depth
  unless many.nodes == depth+1 &&
      huge.batch fromFalse.requested many == List.replicate 256 (some false) &&
      huge.batch fromTrue.requested many == List.replicate 256 (some true) do
    throw (IO.userError "shared prefix should carry all 256 queries in a single descent")
  IO.println s!"Queried an occurrence at depth {depth} in a shared view denoting {2^depth} edge occurrences."
  IO.println s!"Batched 256 queries through {many.nodes} visited packet nodes."

def main : IO Unit := do
  checked
  checkPhysical
  checkShared
  checkWindows
