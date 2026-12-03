import CVLab.HighLifeEvidenceCache

open CVLab CVLab.HighLifeRowBlocks CVLab.HighLifeRowBlocks.Clause

private def values (mask : Nat) (i : Fin 3) : Bool := mask.testBit i.val

private def constraints (edges pins : Nat) : List (Clause (Fin 3)) :=
  let links : List (Fin 3 × Fin 3) := [(0,1),(0,2),(1,0),(1,2),(2,0),(2,1)]
  (links.zipIdx.filterMap fun ((i,j),bit) => if edges.testBit bit then some (.arrow i j) else none) ++
  ((List.finRange 3).filterMap fun i =>
    match pins / (3^i.val) % 3 with
    | 0 => none
    | 1 => some (.pin i false)
    | _ => some (.pin i true))

private def recipes : List (CellRecipe (Fin 3)) :=
  [.literal false,.literal true] ++
  ((List.finRange 3).flatMap fun i => [.bit i false,.bit i true]) ++
  ((List.finRange 3).flatMap fun i => (List.finRange 3).map fun j => .implication i j)

private def evidence (n : Nat) (code : Nat) (bit : Bool) : List (Fin n) :=
  (List.finRange n).filter fun i => code / (3 ^ i.val) % 3 == if bit then 2 else 1

private def exhaustive : IO Unit := do
  let mut live := 0
  let mut checks := 0
  for edges in [:64] do
    for pins in [:27] do
      let cs := constraints edges pins
      let table := summarize cs id
      let models := ((List.range 8).map values).filter (fun v => cs.all (eval v))
      unless table.conflict == models.isEmpty do
        throw (IO.userError "the conflict flag disagrees with enumerated assignments")
      if !models.isEmpty then
        live := live+1
        for recipe in recipes do
          let reduced := table.reduce recipe
          unless models.all (fun v => reduced.eval v == recipe.eval v) do
            throw (IO.userError "conditional simplification changed a legal output")
          for mask in [:8] do
            let probes := (List.finRange 3).filter (values mask)
            let determines := models.all fun a => models.all fun b =>
              !(probes.all (fun key => a key == b key)) || recipe.eval a == recipe.eval b
            let hits := reduced.sources.all fun i => probes.any fun j =>
              table.reaches i j && table.reaches j i
            unless determines == hits do
              throw (IO.userError s!"a proposed probe set disagrees with the reference for {edges}, {pins}, {mask}")
            checks := checks+1
  IO.println s!"{checks} fixed-probe cases across {live} satisfiable graph/pin cases."

private def partialEvidence : IO Unit := do
  let mut checks := 0
  for edges in [:64] do
    for pins in [:27] do
      let cs := constraints edges pins
      let table := summarize cs id
      let root : Fin 2 → Fin 3 := fun i =>
        if edges.testBit 2 then (if i.val = 0 then 0 else 2) else 1
      let index := Summary.EvidenceIndex.build table root
      let checkpoint := Summary.EvidenceCache.empty index
      let models := ((List.range 8).map values).filter (fun v => cs.all (eval v))
      unless table.feasible root [] [] == !models.isEmpty && checkpoint.feasible == !models.isEmpty do
        throw (IO.userError "the empty evidence was accepted for an inconsistent summary")
      if !models.isEmpty then
        let least := (List.range 4).filterMap fun mask =>
          let fits := models.filter fun v => (List.finRange 2).all (fun i => v (root i) == mask.testBit i.val)
          if fits.isEmpty then none else some (fun key => fits.all (fun v => v key))
        for code in [:27] do
          let on := evidence 3 code true
          let off := evidence 3 code false
          let history := on.map (·,true) ++ off.map (·,false)
          let cache := checkpoint.replay history
          let fits := least.filter (fun v => on.all v && off.all (fun key => !v key))
          unless table.feasible root on off == !fits.isEmpty && cache.feasible == !fits.isEmpty do
            throw (IO.userError s!"incorrect least-witness completion for {edges}, {pins}, {code}")
          for recipe in recipes do
            for bit in [false,true] do
              let expected := fits.any (fun v => recipe.eval v == bit)
              unless table.possibleCell root on off recipe bit == expected && cache.possibleCell recipe bit == expected do
                throw (IO.userError s!"incorrect possible cell value for {edges}, {pins}, {code}")
              checks := checks+1
  IO.println s!"Checked {checks} possible cell values against jointly admissible least witnesses."

private def firstPart : List (Clause (Fin 5)) := [.pin 0 true,.arrow 1 2,.arrow 2 1]
private def secondPart : List (Clause (Fin 5)) := [.arrow 2 3,.pin 4 false]
private def body : List (Clause (Fin 5)) := firstPart ++ secondPart

private def root : Fin 2 → Fin 5 := fun i => if i.val = 0 then 1 else 3

private def exampleNet : NamedNetwork 5 2 := .leaf body root

private theorem used (i : Fin 5) : Uses body i := by
  have casesI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide +revert
  rcases casesI with rfl | rfl | rfl | rfl | rfl
  · exact ⟨.pin 0 true,by decide,rfl⟩
  · exact ⟨.arrow 1 2,by decide,Or.inl rfl⟩
  · exact ⟨.arrow 1 2,by decide,Or.inr rfl⟩
  · exact ⟨.arrow 2 3,by decide,Or.inr rfl⟩
  · exact ⟨.pin 4 false,by decide,rfl⟩

private def routes (i : Fin 5) : ReadName exampleNet root body :=
  ⟨i,.leaf i,.leaf body root i (used i)⟩

private def wire (i : Int) : Fin 5 :=
  ⟨(i%5).toNat,by
    have small := Int.emod_lt_of_pos i (by decide : (0 : Int) < 5)
    omega⟩

private def joinBoth : Assembly 3 3 5 :=
  ⟨5,fun i => ⟨i.val,by omega⟩,fun i => ⟨2+i.val,by omega⟩,id,[]⟩

private def splitProjection : Projection body (ReadName.key ∘ routes) :=
  Projection.ofNetwork
    (.join joinBoth id (.leaf firstPart joinBoth.leftSlot) (.leaf secondPart joinBoth.rightSlot)
      ((checkNamedAssembly_exact joinBoth id firstPart secondPart).mp (by decide)))

private def physical : IO Unit := do
  let p := Projection.buildLocal body (ReadName.key ∘ routes)
  let pixels : List Pixel := [⟨0,(-7,1)⟩,⟨0,(6,5)⟩,⟨0,(0,9)⟩,⟨1,(8,12)⟩,
    ⟨-1,(9,-4)⟩,⟨1,(2,12)⟩,⟨2,(0,17)⟩,⟨-(10^100)+1,(3,-8)⟩]
  let opt := p.compileWindow routes wire pixels
  let other := splitProjection.compileWindow routes wire pixels
  let plain := WindowPlan.compile (routes ∘ wire) pixels
  unless opt.keys.length == 1 && plain.keys.length == 5 do
    throw (IO.userError s!"expected to reduce [0,1,2,3,4] to one probe, got {opt.keys.length}, {plain.keys.length}")
  let view := exampleNet.withWitness
  let sessions := (List.range 4).filterMap (fun mask => view.openSession (fun i => mask.testBit i.val))
  let mut checks := 0
  let mut directChecks := 0
  for session in sessions do
    let reduced := opt.read view session.requested
    unless opt.keys == other.keys && reduced == other.read view session.requested &&
        reduced == session.window (routes ∘ wire) pixels do
      throw (IO.userError "conditional window changed a physical read")
    for name in List.finRange 5 do
      unless view.query session.requested (.leaf name) ==
          some (splitProjection.summary.choose root session.requested name) do
        throw (IO.userError "direct boundary transfer changed the least witness")
      directChecks := directChecks+1
    checks := checks+1
  IO.println s!"Reduced five physical source probes to one across {checks} feasible root boundaries."
  IO.println s!"Compared {directChecks} direct boundary transfers with recursive witness recovery."
  let index := Summary.EvidenceIndex.build splitProjection.summary root
  let mut evidenceChecks := 0
  for code in [:243] do
    let on := evidence 5 code true
    let off := evidence 5 code false
    let cache := Summary.EvidenceCache.load index on off
    let fits := sessions.filter fun session =>
      let actual (i : Fin 5) := view.query session.requested (.leaf i)
      on.all (fun i => actual i == some true) && off.all (fun i => actual i == some false)
    for point in pixels do
      for bit in [false,true] do
        let expected := fits.any (fun session => session.decode (routes ∘ wire) point.clock point.point == bit)
        unless cache.possibleCell (point.recipe wire) bit == expected do
          throw (IO.userError "partial witness evidence changed a physical read")
        evidenceChecks := evidenceChecks+1
  IO.println s!"Compared {evidenceChecks} partial-evidence answers with the physical decoder."

private def wideRoot : IO Unit := do
  let table := summarize ([.arrow 0 128,.arrow 128 129] : List (Clause (Fin 130))) id
  let root : Fin 128 → Fin 130 := fun i => ⟨i.val,by omega⟩
  let index := Summary.EvidenceIndex.build table root
  let checkpoint := (Summary.EvidenceCache.empty index).withOn 0
  let repeated := checkpoint.replay (List.replicate 2048 (129,false))
  let alternate := checkpoint.withOff 1
  unless table.feasible root [1] [129] && !(table.feasible root [0] [129]) &&
      table.possibleCell root [0] [] (.bit 129 false) true &&
      !(table.possibleCell root [0] [] (.bit 129 false) false) do
    throw (IO.userError "failed joint evidence propagation across the wide root interface")
  unless checkpoint.feasible && alternate.feasible && !repeated.feasible &&
      (index.supporters.get 129).length == 1 && repeated.blocked.size == 1 && checkpoint.blocked.isEmpty do
    throw (IO.userError "sparse update or rollback changed the evidence state")
  IO.println s!"Resolved joint evidence on an interface with {(2^128 : Nat)} feasible root assignments."
  IO.println "Replayed 2048 negative observations through one indexed supporter and preserved a divergent branch."

private def sparse : IO Unit := do
  let size := 2^128
  let names : Fin 2 → Fin size := fun i =>
    if i.val = 0 then ⟨2^120,by decide⟩ else ⟨2^126,by decide⟩
  let cs : List (Clause (Fin size)) := [.arrow (names 0) (names 1),.arrow (names 1) (names 0)]
  let table := (Projection.buildLocal cs names).summary
  unless (table.probes [.bit 0 false,.bit 1 true,.implication 0 1]).length == 1 do
    throw (IO.userError "sparse projected names were not simplified with their original identity")
  IO.println s!"Projected two actual names from a universe of {size}, using one probe."

def main : IO Unit := do
  exhaustive
  partialEvidence
  physical
  wideRoot
  sparse
