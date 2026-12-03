import CVLab.ThresholdMarkerPatch
import CVLab.HighLifeBoundaryCache

open CVLab CVLab.HighLifeRowBlocks CVLab.HighLifeRowBlocks.Clause
open CVLab.ThresholdSeamClosure
open CVLab.ThresholdSeamClosure.MarkerInterface (Observation)

private def names : Fin 3 → Fin 3 := id
private def units : Assembly 3 3 3 := ⟨3,id,id,id,[]⟩
private def ports : Assembly 3 3 4 := ⟨3,id,id,fun i => if i.val = 0 then 0 else ⟨i.val-1,by omega⟩,[]⟩

private def old : List (Clause (Fin 3)) := [.arrow 0 1]
private def edited : List (Clause (Fin 3)) := []
private def constant : List (Clause (Fin 3)) := [.pin 2 true]

private def oldTree : NamedNetwork 3 3 := .leaf old names
private def editedTree : NamedNetwork 3 3 := .leaf edited names
private def constantTree : NamedNetwork 3 3 := .leaf constant names
private def constantReady : Prepared constantTree := Prepared.build constantTree

private def path : WitnessPath 3 3 4 := .left ports (.right units constantReady .here) constantReady

private theorem certificate : NamedPatch 3 names old edited path (names ∘ ports.keep)
    ((units.localClauses.map (rename names) ++ constant ++ old) ++ constant)
    ((units.localClauses.map (rename names) ++ constant ++ edited) ++ constant) := by
  have inner := NamedPatch.right units names constantReady (.leaf constant names)
    (NamedPatch.here (edited := edited) (old := old) (holeNames := names) (UsesOnly.of_subset (by simp [edited])))
    ((checkNamedAssembly_exact units names constant old).mp (by decide))
  exact NamedPatch.left ports names inner constantReady (.leaf constant names)
    ((checkNamedAssembly_exact ports names (units.localClauses.map (rename names) ++ constant ++ old) constant).mp (by decide))

private abbrev widths : Fin 3 → Nat := fun _ => 1

private def seam : Seam widths := ⟨0,0,1,0⟩

private def expose (i : Fin 4) : Observation widths :=
  ⟨(i.val+1)*(10^110)+i.val,names (ports.keep i),0⟩

private def pins : List (Observation widths × Bool) := [(⟨17,2,0⟩,true)]

private theorem patched_evolution (rule : Rule) (supported : rule = life ∨ rule = highLife) (values : Fin 4 → Bool) :
    (path.apply (Prepared.build editedTree)).view.summary.check values = true ↔
      ∃ cut : IndependentGliderQueries.Thresholds widths,
        (∀ p ∈ pins, p.1.read rule cut = p.2) ∧ ∀ i, (expose i).read rule cut = values i := by
  rw [certificate.apply_exact _ (.leaf edited names)]
  simp only [edited,constant,units,List.map_nil,List.nil_append,List.append_nil,List.cons_append,
    List.all_cons,List.all_nil,Bool.and_true,eval,beq_iff_eq,Bool.and_self]
  have atSlot (cut : IndependentGliderQueries.Thresholds widths) (p : Observation widths) :
      p.read rule cut = decide ((cut p.lane).val = 0) := by
    rw [p.read_exact rule supported]
    have zero : p.slot.val = 0 := by have small := p.slot.isLt; change p.slot.val < 1 at small; omega
    simp [MarkerInterface.bit,Observation.name,zero]
  constructor
  · rintro ⟨f,flag,edge⟩
    let cut : IndependentGliderQueries.Thresholds widths := fun j => if f j then 0 else 1
    have get (i : Fin 3) : decide ((cut i).val = 0) = f i := by cases found : f i <;> simp [cut,found]
    refine ⟨cut,?_,fun i => (atSlot cut (expose i)).trans ((get _).trans (edge i))⟩
    intro p mem
    rcases List.mem_singleton.mp mem with rfl
    exact (atSlot cut _).trans ((get _).trans flag)
  · rintro ⟨cut,fixed,edge⟩
    let f := fun i : Fin 3 => decide ((cut i).val = 0)
    refine ⟨f,?_,fun i => (atSlot cut (expose i)).symm.trans (edge i)⟩
    exact (atSlot cut ⟨17,2,0⟩).symm.trans (fixed (⟨17,2,0⟩,true) (by simp [pins]))

private def small : IO Unit := do
  let (patched,joins) := path.applyCounted (Prepared.build editedTree)
  let previous := path.apply (Prepared.build oldTree)
  let complete := (path.plug editedTree).withWitness
  let before := Prepared.build oldTree
  let after := Prepared.build editedTree
  let cache := path.summaryPath.prepare before.view.summary before.summary_closed
  let (updated,rejoined) := cache.replace after.view.summary after.summary_closed
  let reference := MarkerInterface.compilePhysical [] pins expose
  let priorReference := MarkerInterface.compilePhysical [seam] pins expose
  unless joins == 2 && rejoined == joins do throw (IO.userError "the named update did not recompile exactly two joins")
  for mask in [:16] do
    let values : Fin 4 → Bool := fun i => mask.testBit i.val
    unless patched.view.summary.check values == reference.check values &&
        previous.view.summary.check values == priorReference.check values && updated.root.check values == reference.check values do
      throw (IO.userError s!"named and flat marker interfaces disagree on {mask}")
    let route : Batch 3 := .node [.bag 0] (.node [.bag 2] .empty (.node [.leaf 1] .empty .empty)) .empty
    unless patched.view.batch values route == complete.batch values route do
      throw (IO.userError "patched witness differs from full recompilation")
  IO.println "Compared 16 physical interface requests and cached named witnesses on a two-join replacement."

private def allowed : List (Fin 3) := [0,1]
private def reverseEdge : List (Clause (Fin 3)) := [.arrow 1 0]
private def reservedPath : WitnessPath 3 3 3 := .right units constantReady .here

private theorem reservedPatch : NamedPatch 3 names (reserve allowed old) (reserve allowed reverseEdge)
    reservedPath names (constant ++ reserve allowed old) (constant ++ reserve allowed reverseEdge) := by
  have scope := (checkReserved_exact allowed reverseEdge).mp (by decide)
  exact .right units names constantReady (.leaf constant names) (.here (UsesOnly.reserve allowed old reverseEdge scope))
    ((checkNamedAssembly_exact units names constant (reserve allowed old)).mp (by decide))

private theorem reverse_exact (ready : Prepared (.leaf (reserve allowed reverseEdge) names)) (v : Fin 3 → Bool) :
    (reservedPath.apply ready).view.summary.check v = (v 2 && (!v 1 || v 0)) := by
  apply Bool.eq_iff_iff.mpr
  rw [reservedPatch.apply_exact ready (.leaf _ _)]
  simp only [List.all_append,Bool.and_eq_true_iff,reserve_models,constant,reverseEdge,List.all_cons,List.all_nil,
    Bool.and_true,eval,beq_iff_eq]
  constructor
  · rintro ⟨f,⟨fixed,arrow⟩,agrees⟩
    simp only [names,id_eq] at agrees
    exact ⟨(agrees 2).symm.trans fixed,by simpa only [agrees 1,agrees 0] using arrow⟩
  · rintro ⟨fixed,arrow⟩
    exact ⟨v,⟨fixed,arrow⟩,fun _ => rfl⟩

private def reserved : IO Unit := do
  let invalid := prepareReserved allowed [.arrow 0 2] names
  unless !invalid.isSome do throw (IO.userError "a replacement may not call a name outside the reservation")
  let some oldReady := prepareReserved allowed old names | throw (IO.userError "the original edge was rejected")
  let some newReady := prepareReserved allowed reverseEdge names | throw (IO.userError "a registered edge was rejected")
  let oldView := reservedPath.apply oldReady
  let newView := reservedPath.apply newReady
  for mask in [:8] do
    let v : Fin 3 → Bool := fun i => mask.testBit i.val
    unless oldView.view.summary.check v == (v 2 && (!v 0 || v 1)) &&
        newView.view.summary.check v == (v 2 && (!v 1 || v 0)) do
      throw (IO.userError "a reserved replacement changed an unrelated constraint")
  IO.println "Reversed an edge using reserved endpoint identities and rejected an unreserved endpoint."

private def carrier : NamedNetwork 3 3 := .leaf [.arrow 1 2] names

private def shared : Nat → (program : NamedNetwork 3 3) × Prepared program
  | 0 => ⟨carrier,Prepared.build carrier⟩
  | depth+1 =>
    let ⟨tree,child⟩ := shared depth
    ⟨.join units tree tree,Prepared.join units child child⟩

private theorem allNames (left right : List (Clause (Fin 3))) : NamedAssembly units names left right where
  distinct := id
  leftVisible := fun key _ => ⟨key,rfl⟩
  rightVisible := fun key _ => ⟨key,rfl⟩
  common := fun key _ _ => ⟨key,rfl⟩

private theorem shared_certified (depth : Nat) : ∃ body,
    (shared depth).1.Represents 3 names body ∧
    ∀ f, body.all (eval f) = (!f 1 || f 2) := by
  induction depth with
  | zero => exact ⟨[.arrow 1 2],.leaf _ _,by intro f; simp [eval]⟩
  | succ depth ih =>
    obtain ⟨body,cert,evals⟩ := ih
    refine ⟨body ++ body,?_,?_⟩
    · have joined := NamedNetwork.Represents.join units names cert cert (allNames body body)
      simpa [shared,units] using joined
    · intro f
      simp [List.all_append,evals]

private def longPath {tree : NamedNetwork 3 3} (sibling : Prepared tree) : Nat → WitnessPath 3 3 3
  | 0 => .here
  | depth+1 => .right units sibling (longPath sibling depth)

private theorem longPath_certified {tree : NamedNetwork 3 3} (ready : Prepared tree)
    (cert : tree.Represents 3 names stable) (body : ∀ f, stable.all (eval f) = (!f 1 || f 2)) (depth : Nat) :
    ∃ before after, NamedPatch 3 names old edited (longPath ready depth) names before after ∧
      (∀ f, before.all (eval f) = ((if depth = 0 then true else !f 1 || f 2) && (!f 0 || f 1))) ∧
      (∀ f, after.all (eval f) = (if depth = 0 then true else !f 1 || f 2)) := by
  induction depth with
  | zero =>
    exact ⟨old,edited,.here (UsesOnly.of_subset (by simp [edited])),by intro f; simp [old,eval],by intro f; rfl⟩
  | succ depth ih =>
    obtain ⟨before,after,patch,truth,changed⟩ := ih
    refine ⟨stable ++ before,stable ++ after,.right units names ready cert patch (allNames stable before),?_,?_⟩
    · intro f
      by_cases empty : depth = 0 <;> simp [List.all_append,truth,body,empty,Bool.and_assoc]
    · intro f
      by_cases empty : depth = 0 <;> simp [List.all_append,changed,body,empty]

private theorem longPath_check (height : Nat) (someFrames : 0 < height) (v : Fin 3 → Bool) :
    ((longPath (shared height).2 height).apply (Prepared.build editedTree)).view.summary.check v = (!v 1 || v 2) := by
  obtain ⟨body,cert,evals⟩ := shared_certified height
  obtain ⟨_,after,patch,_,truth⟩ := longPath_certified _ cert evals height
  apply Bool.eq_iff_iff.mpr
  rw [patch.apply_exact _ (.leaf edited names)]
  simp only [truth,if_neg (Nat.ne_of_gt someFrames),names,id_eq]
  exact ⟨fun ⟨f,valid,edges⟩ => by simpa [edges 1,edges 2] using valid, fun valid => ⟨v,valid,fun _ => rfl⟩⟩

private def wide : IO Unit := do
  let height := 128
  let ⟨_,sibling⟩ := shared height
  let path := longPath sibling height
  let previous := path.apply (Prepared.build oldTree)
  let (patched,joins) := path.applyCounted (Prepared.build editedTree)
  for mask in [:8] do
    let v : Fin 3 → Bool := fun i => mask.testBit i.val
    let retained := !v 1 || v 2
    unless patched.view.summary.check v == retained &&
        previous.view.summary.check v == (retained && (!v 0 || v 1)) do
      throw (IO.userError "shared sibling effects changed after a local patch")
  unless joins == height do throw (IO.userError "the counted update visited a sibling")
  IO.println s!"Reused a shared sibling denoting {(2 : Nat)^height} leaf occurrences at each frame and rebuilt {joins} joins."

  let pinned : List (Clause (Fin 3)) := [.pin 0 false]
  let oldLeaf := (Prepared.build (.leaf (pinned ++ old) names)).view.summary
  let newLeaf := (Prepared.build (.leaf pinned names)).view.summary
  let cache := path.summaryPath.plug oldLeaf
  let (retained,changed) := path.summaryPath.updateRoot cache oldLeaf newLeaf
  unless changed == 0 && ((List.range 8).all fun mask =>
      let v : Fin 3 → Bool := fun i => mask.testBit i.val
      retained.check v == (!v 0 && (!v 1 || v 2))) do
    throw (IO.userError "a redundant edge made the root boundary cache unusable")
  IO.println "An edit that changed the path table but preserved the boundary reused the root with zero joins."

private def checkEquivalence : IO Unit := do
  let mut tables : Array (Summary 2) := #[]
  for edges in [:4] do
    for pins in [:9] do
      let fixed := (List.finRange 2).filterMap fun i =>
        match pins / (3^i.val) % 3 with
        | 1 => some (.pin i false)
        | 2 => some (.pin i true)
        | _ => none
      let arrows := ([(0,1),(1,0)] : List (Fin 2 × Fin 2)).zipIdx.filterMap fun ((a,b),pos) =>
        if edges.testBit pos then some (.arrow a b) else none
      tables := tables.push (summarize (fixed ++ arrows) id)
  for left in tables do
    for right in tables do
      let agrees := (List.range 4).all fun mask =>
        let v : Fin 2 → Bool := fun i => mask.testBit i.val
        left.check v == right.check v
      unless left.equivalent right == agrees do throw (IO.userError "incorrect semantic boundary comparison")
  let showRoot : Fin 1 → Fin 2 := fun _ => 0
  let points : List (Fin 2) := [0,1]
  let beforeBody := reserve points [.arrow 0 1]
  let afterBody := reserve points []
  let before := Prepared.build (.leaf beforeBody showRoot)
  let after := Prepared.build (.leaf afterBody showRoot)
  let some original := before.openSession (fun _ => true) | throw (IO.userError "old boundary was rejected")
  let some changed := after.openSession (fun _ => true) | throw (IO.userError "new boundary was rejected")
  have hiddenBefore : Uses beforeBody 1 := ⟨.arrow 1 1,by decide,Or.inl rfl⟩
  have hiddenAfter : Uses afterBody 1 := ⟨.arrow 1 1,by decide,Or.inl rfl⟩
  unless before.view.summary.equivalent after.view.summary && before.read original (.leaf _ _ _ hiddenBefore) &&
      !(after.read changed (.leaf _ _ _ hiddenAfter)) do
    throw (IO.userError "equal boundary summaries may still require refreshing witness reads")
  IO.println s!"Compared {tables.size*tables.size} pairs of closed tables, and found an unchanged interface with a changed hidden bit."

def main : IO Unit := do
  small
  reserved
  wide
  checkEquivalence
