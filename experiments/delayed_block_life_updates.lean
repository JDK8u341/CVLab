import CVLab.DelayedBlockLifeHistoryCatalog
import CVLab.DelayedBlockLifeHistoryStar
import CVLab.DelayedBlockLifeHistoryLayers
import CVLab.DelayedBlockLifeHistoryIndex

open CVLab CVLab.DelayedBlocks CVLab.DelayedBlocks.Dense CVLab.DelayedBlocks.Dense.Named
open LifeHistory LifeHistory.Incremental NamedDownwardFactors
open SeparatorEncoding (BagTree compileBags)

private def sameDigits (g : LifeIndependent.Edges n) (got expected : Residual (system g)) : Bool :=
  let names : List (Name n g.size) := (List.finRange n).map Sum.inl ++ (List.finRange g.size).map Sum.inr
  got.isSome == expected.isSome && names.all fun i => [false,true].all fun b => response got i b == response expected i b

private def same (g : LifeIndependent.Edges n) (actual : State g) := sameDigits g (decode actual)

-- Every canonical history is reachable. Test every outgoing named observation
-- and both outcomes for independent space-time samples, from the same root.
private def exhaustive (g : LifeIndependent.Edges (n+1)) (atlas : Atlas false) : IO Unit := do
  let names : List (Name (n+1) g.size) := (List.finRange (n+1)).map Sum.inl ++ (List.finRange g.size).map Sum.inr
  let tree := BagTree.node (List.finRange (n+1)).toArray (List.finRange g.size) .nil
  let some plan := compileBags g tree | throw (IO.userError "regression decomposition rejected")
  let codec := (inputCatalog plan).code.withNone
  let r := build g
  let layered := planLayers r.index 0
  let ix := ReverseIndex.buildIndex r.index 0
  let base := ReverseIndex.start ix (summary g atlas [])
  let empty := start (summary g atlas [])
  let named := names.flatMap fun i => [probe g i false,probe g i true]
  let places : List (Nat × Point) := [(1,(0,2)),(2,(1,1)),(1000000000000001,(0,2)),(4,(-98,90))]
  let queries := named ++ places.flatMap fun (t,x) => [⟨t,x,false⟩,⟨t,x,true⟩]
  for k in List.finRange ((inputCatalog plan).count+1) do
    let prior := codec.unrank k
    let xs := witnessHistory (.inl 0) prior
    let s := replay r atlas empty xs
    let shared := replayUsing layered.push r atlas empty xs
    let indexed := ReverseIndex.replay r ix atlas base xs
    unless same g s prior && same g shared prior && sameDigits g (ReverseIndex.decode indexed) prior do throw (IO.userError "history construction disagrees with catalog")
    for o in queries do
      let got := observe r atlas s o
      let next := summary g atlas (xs ++ [o])
      let fork := observeUsing layered.push r atlas shared o
      let update := ReverseIndex.observe r ix atlas indexed o
      unless sameDigits g (ReverseIndex.decode update) next &&
          sameDigits g (ReverseIndex.decode (ReverseIndex.observe r ix atlas update o)) next && same g got next && same g (observe r atlas got o) next &&
          same g fork next && same g (observeUsing layered.push r atlas fork o) next do
        throw (IO.userError s!"branch or repeated observation disagrees at ordinal {k.val}")
    unless same g s prior do throw (IO.userError "updating a branch changed its parent")
  IO.println s!"{n+1} vertices, {g.size} edges: {(inputCatalog plan).count+1} histories, {((inputCatalog plan).count+1)*queries.length} branch checks plus repeats"

private def scale (leaves : Nat) (atlas : Atlas false) : IO Unit := do
  let g := Star.graph leaves
  let center : Name (leaves+1) g.size := .inl 0
  let r := build g
  let empty := start (summary g atlas [])
  let admitted := step r.index empty (center,false)
  let selected := step r.index empty (center,true)
  let some off := admitted | throw (IO.userError "center off rejected")
  let some on_ := selected | throw (IO.userError "center on rejected")
  let some again := step r.index selected (center,true) | throw (IO.userError "redundant pin rejected")
  unless (step r.index selected (center,false)).isNone && off.data.pins.size == 1 &&
      on_.data.pins.size == 2*leaves+1 && again.data.pins.size == on_.data.pins.size do
    throw (IO.userError "star write counts or conflict")
  for i in List.finRange (leaves+1) do
    unless on_.data.read (.inl i) == Star.digits leaves (some true) (.inl i) &&
        off.data.read (.inl i) == Star.digits leaves (some false) (.inl i) do throw (IO.userError "star vertex mismatch")
  for j in List.finRange g.size do
    unless on_.data.read (.inr j) == Star.digits leaves (some true) (.inr j) &&
        off.data.read (.inr j) == Star.digits leaves (some false) (.inr j) do throw (IO.userError "star side mismatch")
  IO.println s!"{leaves}-leaf star: {off.data.pins.size} and {on_.data.pins.size} stored entries on sibling branches"

-- Nonadjacent high-degree vertices share leaves. Their maps can be stacked
-- in either order. A private edge update between them must retain its own name.
private def hubs (k : Nat) : LifeIndependent.Edges (k+3) :=
  let leaves := (Array.ofFn fun i : Fin k => (⟨i.val+3,by omega⟩ : Fin (k+3)))
  (leaves.map (0,·)) ++ (leaves.map (fun i => (i,1))) ++ #[(2,2)]

private def countSiblings (k : Nat) {g : LifeIndependent.Edges (k+3)}
    (push : State g → Pin g → State g) (empty : State g) (u : Pin g) : Nat :=
  (List.finRange k).foldl (fun total i =>
    let leaf : Fin (k+3) := ⟨i.val+3,by omega⟩
    let prior := push empty (.inl leaf,false)
    let fork := push prior u
    match fork with
    | none => total
    | some c => if c.data.read (.inl leaf) == 1 && c.data.read (.inl 0) == 2 then total+1 else total) 0

private def hubBranches (k : Nat) (atlas : Atlas false) : IO Unit := do
  let g := hubs k
  let r := build g
  let plan := planLayers r.index 2
  let empty := start (summary g atlas [])
  let u : Pin g := (.inl 0,true)
  let v : Pin g := (.inl 1,true)
  let mid : Name (k+3) g.size := .inl 2
  let some j := (List.finRange g.size).getLast? | throw (IO.userError "missing loop")
  let privatePin : Pin g := (.inr j,true)
  let requests := [u,privatePin,v,u,v]
  let events := installations plan empty requests
  unless events.map Fin.val == [0,1] do throw (IO.userError "unexpected layers on the branch")
  let branch := requests.foldl plan.push empty
  let other := ([v,privatePin,u] : List (Pin g)).foldl plan.push empty
  let impossible := plan.push branch (.inr j,false)
  unless impossible.isNone do throw (IO.userError "missed private side contradiction")
  let xs := requests.map fun (i,b) => probe g i b
  let expected := summary g atlas xs
  unless same g branch expected && same g other expected &&
      same g (replayUsing plan.push r atlas empty xs) expected do
    throw (IO.userError "layer order, branch lookup or physical replay")
  let ix := ReverseIndex.buildIndex r.index 2
  let base := ReverseIndex.start ix (summary g atlas [])
  let indexed := requests.foldl (ReverseIndex.push ix r.index) base
  let reversed := ([v,privatePin,u] : List (Pin g)).foldl (ReverseIndex.push ix r.index) base
  unless sameDigits g (ReverseIndex.decode indexed) expected && sameDigits g (ReverseIndex.decode reversed) expected &&
      (ReverseIndex.push ix r.index indexed (.inr j,false)).isNone do
    throw (IO.userError "indexed versions or auxiliary conflict")
  let some parent := plan.push empty privatePin | throw (IO.userError "loop auxiliary rejected")
  let parentReads := parent.data.read mid == 1 && parent.data.read (.inl 0) == 0
  unless parentReads do throw (IO.userError "private pin altered unrelated endpoints")
  -- A changing, separately retained parent under each new root prevents the
  -- branch loop from just reading one precomputed result.
  let siblings := countSiblings k plan.push empty u
  unless siblings == k do throw (IO.userError "lost a sibling")
  IO.println s!"two hubs, {k} common leaves, one loop: {events.length} layers, {siblings} independently conditioned branches"

-- A name outside every star is absent from each precompiled map. This
-- family can accumulate many layers on a single feasible branch.
private def separateStars (k : Nat) : LifeIndependent.Edges (k + k*k + 1) :=
  (Array.ofFn fun u : Fin k => Array.ofFn fun j : Fin k =>
    ((⟨u.val,by omega⟩ : Fin (k + k*k + 1)),
     (⟨k + k*u.val + j.val,by
       have limit := Nat.mul_le_mul_left k (Nat.succ_le_of_lt u.isLt)
       rw [Nat.mul_succ] at limit
       omega⟩ : Fin (k + k*k + 1)))).flatten

private def disjointLayers (k : Nat) (atlas : Atlas false) : IO Unit := do
  let g := separateStars k
  let r := build g
  let policy := planLayers r.index (k-1)
  let empty := start (summary g atlas [])
  let pins : List (Pin g) := (List.finRange k).map fun i => (.inl ⟨i.val,by omega⟩,true)
  let outside : Name (k+k*k+1) g.size := .inl (Fin.last _)
  let events := installations policy empty (pins ++ pins)
  let some c := (pins ++ pins).foldl policy.push empty | throw (IO.userError "disjoint center conflict")
  unless events.length == k && c.data.read outside == 0 && same g (some c)
      (summary g atlas (pins.map fun (i,b) => probe g i b)) do
    throw (IO.userError "fall-through digit or layer count")
  let ix := ReverseIndex.buildIndex r.index (k-1)
  let indexed := (pins ++ pins).foldl (ReverseIndex.push ix r.index) (ReverseIndex.start ix (summary g atlas []))
  let some branch := indexed | throw (IO.userError "reverse index lost disjoint centers")
  let cost := ReverseIndex.probes ix branch.data outside
  unless branch.data.active.size == k && cost == 0 && ReverseIndex.read ix branch.data outside == 0 &&
      sameDigits g (ReverseIndex.decode indexed) (decode (some c)) do throw (IO.userError "isolated query visited a source")
  IO.println s!"isolated name: {cost} entries inspected with {branch.data.active.size} active centers"
  IO.println s!"{k} disjoint stars, {g.size} edges: {events.length} layers; an isolated name remains free"

private def indexBenchmark (k : Nat) (atlas : Atlas false) : IO Unit := do
  let g := separateStars k
  let r := build g
  let root := summary g atlas []
  let pins : List (Pin g) := (List.finRange k).map fun i => (.inl ⟨i.val,by omega⟩,true)
  let names : List (Name (k+k*k+1) g.size) :=
    (List.finRange (k+k*k+1)).map Sum.inl ++ (List.finRange g.size).map Sum.inr
  let t₀ ← IO.monoNanosNow
  let layers := planLayers r.index (k-1)
  let t₁ ← IO.monoNanosNow
  let ix := ReverseIndex.buildIndex r.index (k-1)
  let t₂ ← IO.monoNanosNow
  let some layered := pins.foldl layers.push (start root) | throw (IO.userError "layer construction failed")
  let t₃ ← IO.monoNanosNow
  let some branch := pins.foldl (ReverseIndex.push ix r.index) (ReverseIndex.start ix root)
    | throw (IO.userError "index construction failed")
  let t₄ ← IO.monoNanosNow
  let firstSum := names.foldl (fun acc i => acc + (layered.data.read i).val) 0
  let t₅ ← IO.monoNanosNow
  let secondSum := names.foldl (fun acc i => acc + (ReverseIndex.read ix branch.data i).val) 0
  let t₆ ← IO.monoNanosNow
  unless firstSum == secondSum && firstSum == 2*k+2*k*k do throw (IO.userError "benchmark answer")
  IO.println s!"{k} disjoint centers, {names.length} distinct queries, microseconds"
  IO.println s!"prepare layer/index {(t₁-t₀)/1000} / {(t₂-t₁)/1000}, install {(t₃-t₂)/1000} / {(t₄-t₃)/1000}, read {(t₅-t₄)/1000} / {(t₆-t₅)/1000}"

private def emptyLayout (atlas : Atlas false) : IO Unit := do
  let g : LifeIndependent.Edges 0 := #[]
  let r := build g
  let plan := planLayers r.index 0
  for b in [false,true] do
    let xs : List Observation := [⟨1000000000000001,(-321,123),b⟩]
    let out := replayUsing plan.push r atlas (start (summary g atlas [])) xs
    unless out.isSome == !b && same g out (summary g atlas xs) do
      throw (IO.userError "empty plane")
  IO.println "empty layout: both outcomes at a far space-time coordinate agree"

private def benchmark (k : Nat) (atlas : Atlas false) : IO Unit := do
  let g := hubs k
  let t₀ ← IO.monoNanosNow
  let r := build g
  let empty := start (summary g atlas [])
  let t₁ ← IO.monoNanosNow
  let policy := planLayers r.index 2
  let t₂ ← IO.monoNanosNow
  let count₁ := countSiblings k (step r.index) empty (.inl 0,true)
  let t₃ ← IO.monoNanosNow
  let count₂ := countSiblings k policy.push empty (.inl 0,true)
  let t₄ ← IO.monoNanosNow
  unless count₁ == k && count₂ == k do throw (IO.userError "branch benchmark mismatch")
  IO.println s!"{k} fork-and-read checks, microseconds: layout/index/base {(t₁-t₀)/1000}, static maps {(t₂-t₁)/1000}, eager {(t₃-t₂)/1000}, layered {(t₄-t₃)/1000}"

def main (args : List String) : IO Unit := do
  let atlas := Atlas.build false
  if args == ["index-bench"] then return ← indexBenchmark 80 atlas
  if args == ["bench"] then return ← benchmark 1024 atlas
  emptyLayout atlas
  exhaustive (n := 0) #[] atlas
  exhaustive (n := 0) #[(0,0)] atlas
  exhaustive (n := 2) #[(0,1),(0,1),(1,0),(1,1)] atlas
  scale 4096 atlas
  hubBranches 2048 atlas
  disjointLayers 48 atlas
