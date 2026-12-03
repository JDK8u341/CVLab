import CVLab.FiniteCutRepair

namespace CVLab.FiniteCapacityFlow.CutReuse

variable {n source sink : Nat} {base reduced : List WeightedArc}

private def detourCapacity (net : SparseNetwork) (u v amount i j : Nat) : Nat :=
  if ((u = i ∧ v = j) ∨ (v = i ∧ u = j)) ∨ net.capacity i j < amount then 0
  else net.capacity i j

private theorem detourCapacity_positive (net : SparseNetwork) (u v amount i j : Nat)
    (live : 0 < detourCapacity net u v amount i j) :
    ¬((u = i ∧ v = j) ∨ (v = i ∧ u = j)) ∧ amount ≤ net.capacity i j ∧ 0 < net.capacity i j := by
  unfold detourCapacity at live
  split at live
  · omega
  · rename_i consistent
    exact ⟨fun h => consistent (.inl h),Nat.le_of_not_gt (fun h => consistent (.inr h)),live⟩

private def detourReference (net : SparseNetwork) (u v threshold : Nat) : Network :=
  Network.ofFn net.size (detourCapacity net u v threshold)

@[simp] private theorem detourReference_size (net : SparseNetwork) (u v threshold : Nat) :
    (detourReference net u v threshold).size = net.size := Network.size_ofFn ..

private theorem detourReference_capacity (net : SparseNetwork) (u v threshold i j : Nat)
    (hi : i < net.size) (hj : j < net.size) :
    (detourReference net u v threshold).capacity i j = detourCapacity net u v threshold i j :=
  Network.capacity_ofFn _ _ hi hj

private structure DetourPath (net : SparseNetwork) (u v amount : Nat) where
  path : List Arc
  valid : AugmentingPath net.dense path
  fits : ∀ p ∈ path, amount ≤ net.dense.capacity p.1 p.2
  noForward : (u,v) ∉ path
  noBack : (v,u) ∉ path
  hit : ((detourReference net u v amount).search u v).reached v = true
  found : ((detourReference net u v amount).search u v).path u v = some path
  filtered : AugmentingPath (detourReference net u v amount) path
  rows : ∀ sent, (∀ p ∈ path, sent ≤ net.dense.capacity p.1 p.2) → ∀ i,
    ((net.dense.augment sent path).rowTotal i : Int) =
      (net.dense.rowTotal i : Int) + (if i = v then (sent : Int) else 0) -
        (if i = u then (sent : Int) else 0)

private def searchDetour (session : Session n base source sink) (u v amount : Nat) : Search :=
  searchWithCapacity session.run.residual.size (detourCapacity session.run.residual u v amount)
    u v session.neighbors.vertices

private theorem searchDetour_exact (session : Session n base source sink) (u v amount : Nat) :
    searchDetour session u v amount = (detourReference session.run.residual u v amount).search u v := by
  let net := session.run.residual
  let ref := detourReference net u v amount
  let reader := detourCapacity net u v amount
  have size : ref.size = net.size := detourReference_size ..
  change searchWithCapacity net.size reader u v session.neighbors.vertices = ref.search u v
  rw [← size]
  calc
    searchWithCapacity ref.size reader u v session.neighbors.vertices =
      searchWithCapacity ref.size ref.capacity u v session.neighbors.vertices :=
        searchWithCapacity_congr _ _ _ _ fun i j hi hj =>
          (detourReference_capacity net u v amount i j (size ▸ hi) (size ▸ hj)).symm
    _ = ref.search u v := by
      apply Network.searchWith_supported session.neighbors
        (size.trans (session.residualSize.trans (Network.size_ofArcs ..).symm))
      intro i j hi hj live
      rw [detourReference_capacity net u v amount i j (size ▸ hi) (size ▸ hj)] at live
      have old := (detourCapacity_positive net u v amount i j live).2.2
      rw [← net.dense_capacity (size ▸ hi) (size ▸ hj)] at old
      have pairs := session.conserved.pairs i j
      change net.dense.capacity i j + net.dense.capacity j i = _ at pairs
      omega

private def findDetourFrom (session : Session n base source sink) {u v amount : Nat}
    (hu : u < n) (hv : v < n) (distinct : u ≠ v) (query : Search)
    (same : query = searchDetour session u v amount) : Option (DetourPath session.run.residual u v amount) := by
  let net := session.run.residual
  let ref := detourReference net u v amount
  have size : ref.size = net.size := detourReference_size ..
  have exactSearch : query = ref.search u v := same.trans (searchDetour_exact session u v amount)
  if hit : query.reached v = true then
    have reaches : (ref.search u v).reached v = true := exactSearch ▸ hit
    have fromBound : u < ref.size := (size.trans session.residualSize).symm ▸ hu
    have toBound : v < ref.size := (size.trans session.residualSize).symm ▸ hv
    have witness := ref.search_augmenting_path fromBound toBound distinct reaches
    let raw := query.path u v
    have returns : raw.isSome = true := by
      obtain ⟨path,found,_⟩ := witness
      simp [raw,exactSearch,found]
    let path := raw.get returns
    have read : (ref.search u v).path u v = some path := by simp [path,raw,exactSearch]
    have valid : AugmentingPath ref path := by
      obtain ⟨xs,found,good⟩ := witness
      rw [read] at found
      exact (Option.some.inj found).symm ▸ good
    have usable (p : Arc) (used : p ∈ path) :
        ¬((u = p.1 ∧ v = p.2) ∨ (v = p.1 ∧ u = p.2)) ∧
          amount ≤ net.dense.capacity p.1 p.2 ∧ 0 < net.dense.capacity p.1 p.2 := by
      have live := valid.positive p used
      obtain ⟨hi,hj⟩ := Network.capacity_bounds (net := ref) (@Network.square_ofFn net.size _) live
      rw [detourReference_capacity net u v amount p.1 p.2 (size ▸ hi) (size ▸ hj)] at live
      rw [net.dense_capacity (size ▸ hi) (size ▸ hj)]
      exact detourCapacity_positive net u v amount p.1 p.2 live
    refine some ⟨path,⟨valid.nonempty,fun p h => (usable p h).2.2,valid.distinct,valid.noReverse⟩,
      fun p h => (usable p h).2.1,fun h => (usable (u,v) h).1 (.inl ⟨rfl,rfl⟩),
      fun h => (usable (v,u) h).1 (.inr ⟨rfl,rfl⟩),reaches,read,valid,?_⟩
    intro sent fits i
    obtain ⟨xs,found,walk⟩ := ref.search_path_witness fromBound toBound reaches
    rw [read] at found
    have maps : path = xs.map rawArc := Option.some.inj found
    rw [maps]
    exact Network.augment_row walk (by simp [size]) net.dense_square sent
      (fun p used => fits (rawArc p) (maps.symm ▸ List.mem_map.mpr ⟨p,used,rfl⟩)) i
  else
    exact none

private def findDetour (session : Session n base source sink) {u v amount : Nat}
    (hu : u < n) (hv : v < n) (distinct : u ≠ v) : Option (DetourPath session.run.residual u v amount) :=
  findDetourFrom session hu hv distinct (searchDetour session u v amount) rfl

private theorem findDetourFrom_isSome (session : Session n base source sink) {u v amount : Nat}
    (hu : u < n) (hv : v < n) (distinct : u ≠ v) (query : Search)
    (same : query = searchDetour session u v amount) :
    (findDetourFrom session hu hv distinct query same).isSome = query.reached v := by
  unfold findDetourFrom
  dsimp only
  split <;> rename_i hits <;> simp [hits]

private theorem findDetour_isSome (session : Session n base source sink) {u v amount : Nat}
    (hu : u < n) (hv : v < n) (distinct : u ≠ v) :
    (findDetour session (amount := amount) hu hv distinct).isSome = (searchDetour session u v amount).reached v :=
  findDetourFrom_isSome session hu hv distinct _ rfl

private structure Circulation (net : SparseNetwork) (u v amount : Nat) where
  next : SparseNetwork
  size : next.size = net.size
  slots : next.slotCount = net.slotCount
  symmetric : next.Symmetric
  added : next.capacity u v = net.capacity u v+amount
  pairs : ∀ i j, next.dense.capacity i j+next.dense.capacity j i =
    net.dense.capacity i j+net.dense.capacity j i
  rows : ∀ i, next.dense.rowTotal i = net.dense.rowTotal i

private def DetourPath.close (detour : DetourPath net u v threshold) (amount : Nat)
    (fits : ∀ p ∈ detour.path, amount ≤ net.dense.capacity p.1 p.2)
    (hu : u < net.size) (hv : v < net.size) (different : u ≠ v) (positive : 0 < amount)
    (room : amount ≤ net.capacity v u) (symmetry : net.Symmetric) :
    { cycle : Circulation net u v amount // ∀ i j, ¬((u = i ∧ v = j) ∨ (v = i ∧ u = j)) →
      cycle.next.dense.capacity i j = (net.dense.augment amount detour.path).capacity i j } := by
  let away := net.augment amount detour.path
  let back := away.augment amount [(v,u)]
  have awayDense : away.dense = net.dense.augment amount detour.path := net.dense_augment amount symmetry detour.valid
  have awaySym := net.augment_symmetric amount detour.path symmetry
  have awayCapacity (p : Arc) (forward : p ∉ detour.path) (reverse : flipArc p ∉ detour.path) :
      away.dense.capacity p.1 p.2 = net.dense.capacity p.1 p.2 := by
    rw [awayDense,Network.augment_capacity net.dense_square amount
      (fun a used => Network.capacity_bounds net.dense_square (detour.valid.positive a used))
      detour.valid.distinct detour.valid.noReverse,if_neg forward,if_neg reverse]
  have reverseSame := awayCapacity (v,u) detour.noBack detour.noForward
  have forwardSame := awayCapacity (u,v) detour.noForward detour.noBack
  have roomAfter : amount ≤ away.dense.capacity v u := by
    rw [reverseSame,net.dense_capacity hv hu]
    exact room
  have single : AugmentingPath away.dense [(v,u)] := by
    refine ⟨by simp,?_,by simp,?_⟩
    · intro a used
      obtain rfl := List.mem_singleton.mp used
      exact Nat.lt_of_lt_of_le positive roomAfter
    · intro a used
      obtain rfl := List.mem_singleton.mp used
      simp [different]
  have backDense : back.dense = away.dense.augmentArc amount (v,u) :=
    away.dense_augment amount awaySym single
  have inside : v < away.dense.size ∧ u < away.dense.size := by simpa [away] using And.intro hv hu
  have pairDiff : flipArc (v,u) ≠ (v,u) := fun eq => different (congrArg Prod.fst eq)
  refine ⟨⟨back,by simp [back,away],by simp [back,away],away.augment_symmetric _ _ awaySym,?_,?_,?_⟩,?_⟩
  · rw [← back.dense_capacity (by simpa [back,away] using hu) (by simpa [back,away] using hv),backDense,
      Network.augmentArc_capacity away.dense_square amount inside pairDiff (u,v)]
    simp [flipArc,Ne.symm different,forwardSame,net.dense_capacity hu hv]
  · intro i j
    rw [away.dense_augment amount awaySym single]
    rw [Network.augment_pair away.dense_square amount single
      (fun a used => by obtain rfl := List.mem_singleton.mp used; exact roomAfter)]
    rw [awayDense]
    exact Network.augment_pair net.dense_square amount detour.valid fits i j
  · intro i
    have there := detour.rows amount fits i
    have returning := Network.row_augmentArc (arc := (v,u)) away.dense_square amount inside (Ne.symm different) roomAfter i
    rw [← awayDense] at there
    rw [← backDense] at returning
    simp only [Prod.fst,Prod.snd] at returning
    omega
  · intro i j separate
    change back.dense.capacity i j = _
    rw [backDense,Network.augmentArc_capacity away.dense_square amount inside pairDiff (i,j)]
    have first : (v,u) ≠ (i,j) := fun eq => separate (.inr (Prod.mk.inj eq))
    have second : flipArc (v,u) ≠ (i,j) := fun eq => separate (.inl (Prod.mk.inj eq))
    rw [if_neg first,if_neg second,awayDense]

@[inline] private def Session.rerouted (session : Session n base source sink)
    (cycle : Circulation session.run.residual u v amount) : Session n base source sink := by
  have step : Conserved session.run.residual.dense cycle.next.dense source sink :=
    ⟨by simpa using cycle.size,cycle.pairs,fun i _ _ => cycle.rows i⟩
  have keep := step.cut_balance (by simpa [session.residualSize] using session.sourceBound)
    session.terminal.1 session.terminal.2
  rw [session.closed,cycle.rows source] at keep
  refine ⟨session.bounded,session.sourceBound,session.sinkBound,session.distinct,session.rows,
    ⟨cycle.next,session.run.cut,0⟩,session.conserved.trans step,cycle.symmetric,session.terminal,
    by change cycle.next.dense.cutCost session.run.cut.reached = 0; omega,
    by simpa [cycle.slots] using session.slots_le,session.minimum,session.minimum_eq⟩

private theorem detourRoom (session : Session n base source sink) (edit : DecreaseEdit n base reduced)
    (positive : session.run.residual.capacity edit.removed.tail edit.removed.head < edit.removed.capacity) :
    edit.removed.tail ≠ edit.removed.head ∧ edit.removed.capacity-
      session.run.residual.capacity edit.removed.tail edit.removed.head ≤
      session.run.residual.capacity edit.removed.head edit.removed.tail := by
  let net := session.run.residual
  let u := edit.removed.tail
  let v := edit.removed.head
  have hu : u < net.size := session.residualSize.symm ▸ edit.bounded.1
  have hv : v < net.size := session.residualSize.symm ▸ edit.bounded.2
  have pair := session.conserved.pairs u v
  rw [net.dense_capacity hu hv,net.dense_capacity hv hu] at pair
  have old := edit.capacity u v
  rw [Network.capacity_singleArc _ _ edit.bounded,if_pos ⟨rfl,rfl⟩] at old
  change net.capacity u v < edit.removed.capacity at positive
  refine ⟨?_,by change edit.removed.capacity-net.capacity u v ≤ net.capacity v u; omega⟩
  intro equal
  change u = v at equal
  rw [equal] at pair old positive
  omega

/-- Try a single detour able to carry the entire capacity shortfall. The original edge and
its reverse are excluded from the search. The reverse is used once to close the circulation. -/
@[inline] def Session.tryDecreaseDetour (session : Session n base source sink) (edit : DecreaseEdit n base reduced) :
    Option (Session n reduced source sink) := by
  let net := session.run.residual
  let u := edit.removed.tail
  let v := edit.removed.head
  let amount := edit.removed.capacity-net.capacity u v
  if positive : 0 < amount then
    have hu : u < net.size := session.residualSize.symm ▸ edit.bounded.1
    have hv : v < net.size := session.residualSize.symm ▸ edit.bounded.2
    have under : net.capacity u v < edit.removed.capacity := Nat.sub_pos_iff_lt.mp positive
    have distinct := (detourRoom session edit under).1
    have room := (detourRoom session edit under).2
    exact (findDetour session (u := u) (v := v) (amount := amount) edit.bounded.1 edit.bounded.2 distinct).map fun path =>
      let cycle := (path.close amount path.fits hu hv distinct positive room session.symmetric).val
      let rerouted := session.rerouted cycle
      have sufficient : edit.removed.capacity ≤ rerouted.run.residual.capacity u v := by
        change edit.removed.capacity ≤ cycle.next.capacity u v
        rw [cycle.added]
        change edit.removed.capacity ≤ net.capacity u v+(edit.removed.capacity-net.capacity u v)
        omega
      rerouted.decreaseCovered edit sufficient
  else
    exact none

theorem Session.tryDecreaseDetour_minimum (session : Session n base source sink) (edit : DecreaseEdit n base reduced)
    {next : Session n reduced source sink} (result : session.tryDecreaseDetour edit = some next) :
    next.minimum = session.minimum := by
  unfold tryDecreaseDetour at result
  dsimp only at result
  split at result
  · generalize findDetour session (amount := edit.removed.capacity - session.run.residual.capacity
      edit.removed.tail edit.removed.head) edit.bounded.1 edit.bounded.2 _ = path at result
    cases path with
    | none => simp at result
    | some _ => obtain rfl := Option.some.inj result; rfl
  · contradiction

/-- Detects precisely the positive shortfalls that one path in the thresholded residual can carry. -/
theorem Session.tryDecreaseDetour_isSome (session : Session n base source sink) (edit : DecreaseEdit n base reduced) :
    let u := edit.removed.tail
    let v := edit.removed.head
    let deficit := edit.removed.capacity-session.run.residual.capacity u v
    (session.tryDecreaseDetour edit).isSome = true ↔ 0 < deficit ∧ (searchDetour session u v deficit).reached v = true := by
  unfold tryDecreaseDetour
  dsimp only
  split <;> simp_all [findDetour_isSome]

private theorem detourReference_one (net : SparseNetwork) (u v i j : Nat) :
    (detourReference net u v 1).capacity i j =
      if (u = i ∧ v = j) ∨ (v = i ∧ u = j) then 0 else net.dense.capacity i j := by
  by_cases inside : i < net.size ∧ j < net.size
  · rw [detourReference_capacity _ _ _ _ _ _ inside.1 inside.2,net.dense_capacity inside.1 inside.2]
    unfold detourCapacity
    split
    · rename_i masked
      rcases masked with masked | small
      · rw [if_pos masked]
      · have zero : net.capacity i j = 0 := by omega
        split <;> simp [zero]
    · rename_i h
      rw [if_neg (fun m => h (.inl m))]
  · have former : ¬ (i < (detourReference net u v 1).size ∧ j < (detourReference net u v 1).size) := by
      simpa using inside
    have latter : ¬ (i < net.dense.size ∧ j < net.dense.size) := by simpa using inside
    rw [Network.capacity_outside (net := detourReference net u v 1) (@Network.square_ofFn net.size _) former,
      Network.capacity_outside net.dense_square latter]
    split <;> rfl

private theorem DetourPath.shadowStep (detour : DetourPath net u v 1) (sent : Nat)
    (cycle : Circulation net u v sent)
    (offPair : ∀ i j, ¬((u = i ∧ v = j) ∨ (v = i ∧ u = j)) →
      cycle.next.dense.capacity i j = (net.dense.augment sent detour.path).capacity i j) :
    detourReference cycle.next u v 1 = (detourReference net u v 1).augment sent detour.path := by
  let ref := detourReference net u v 1
  have square : ref.Square := @Network.square_ofFn net.size _
  apply SparseNetwork.dense_ext (x := detourReference cycle.next u v 1) (y := ref.augment sent detour.path)
    (by simp [ref,cycle.size]) (@Network.square_ofFn cycle.next.size _)
    (Network.square_augment square sent detour.path)
  intro i j _ _
  rw [detourReference_one,Network.augment_capacity square sent
    (fun a used => Network.capacity_bounds square (detour.filtered.positive a used))
    detour.filtered.distinct detour.filtered.noReverse (i,j)]
  change (if _ then _ else _) =
    (if (i,j) ∈ detour.path then ref.capacity i j-sent else
      if (j,i) ∈ detour.path then ref.capacity i j+sent else ref.capacity i j)
  have value : ref.capacity i j = if (u = i ∧ v = j) ∨ (v = i ∧ u = j)
      then 0 else net.dense.capacity i j := detourReference_one ..
  rw [value]
  by_cases hit : (u = i ∧ v = j) ∨ (v = i ∧ u = j)
  · rcases hit with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [detour.noForward,detour.noBack]
  · rw [if_neg hit,offPair i j hit,Network.augment_capacity net.dense_square sent
      (fun a used => Network.capacity_bounds net.dense_square (detour.valid.positive a used))
      detour.valid.distinct detour.valid.noReverse (i,j)]
    simp only [if_neg hit,flipArc,Prod.fst,Prod.snd]

private theorem DetourPath.bottleneck_ref (detour : DetourPath net u v 1) :
    net.bottleneck detour.path = (detourReference net u v 1).bottleneck detour.path := by
  let ref := detourReference net u v 1
  have ensure : ∀ p ∈ detour.path, p.1 < net.size ∧ p.2 < net.size := by
    intro p used
    simpa using Network.capacity_bounds net.dense_square (detour.valid.positive p used)
  have eq (p : Arc) (used : p ∈ detour.path) : ref.capacity p.1 p.2 = net.dense.capacity p.1 p.2 := by
    change (detourReference net u v 1).capacity p.1 p.2 = _
    rw [detourReference_one]
    have separate : ¬((u = p.1 ∧ v = p.2) ∨ (v = p.1 ∧ u = p.2)) := by
      intro h
      exact h.elim (fun ports => detour.noForward ((Prod.ext (x := (u,v)) (y := p) ports.1 ports.2).symm ▸ used))
        (fun ports => detour.noBack ((Prod.ext (x := (v,u)) (y := p) ports.1 ports.2).symm ▸ used))
    rw [if_neg separate]
  rw [net.bottleneck_dense detour.path ensure]
  apply Nat.le_antisymm
  · apply (ref.bottleneck_exact detour.path detour.valid.nonempty _).mpr
    intro p used
    rw [eq p used]
    exact (net.dense.bottleneck_exact detour.path detour.valid.nonempty _).mp (Nat.le_refl _) p used
  · apply (net.dense.bottleneck_exact detour.path detour.valid.nonempty _).mpr
    intro p used
    rw [← eq p used]
    exact (ref.bottleneck_exact detour.path detour.valid.nonempty _).mp (Nat.le_refl _) p used

/-- Exact value and a minimizing cut when a single decrease strictly lowers the optimum. -/
structure DecreaseLoss (n source sink : Nat) (reduced : List WeightedArc) (oldValue : Nat) where
  amount : Nat
  positive : 0 < amount
  amount_le : amount ≤ oldValue
  cut : Search
  legal : SourceSide source sink cut.reached
  cost : (Network.ofArcs n reduced).cutCost cut.reached = oldValue-amount
  lower : ∀ side, SourceSide source sink side → oldValue-amount ≤ (Network.ofArcs n reduced).cutCost side

theorem DecreaseLoss.exact (loss : DecreaseLoss n source sink reduced oldValue)
    (reference : Session n reduced source sink) : reference.minimum = oldValue-loss.amount := by
  have upper := reference.optimal loss.cut.reached loss.legal
  have lower := loss.lower reference.run.cut.reached reference.terminal
  rw [loss.cost] at upper
  rw [← reference.minimum_exact] at lower
  omega

/-- A blocked detour leaves the edited arc as the only possible forward residual slot of the cut. -/
structure DecreaseCancellation (session : Session n base source sink) (edit : DecreaseEdit n base reduced) where
  loss : DecreaseLoss n source sink reduced session.minimum
  ports : SourceSide edit.removed.tail edit.removed.head loss.cut.reached
  sole : ∀ i j, loss.cut.reached i = true → loss.cut.reached j = false →
    0 < session.run.residual.dense.capacity i j → i = edit.removed.tail ∧ j = edit.removed.head
  amount_eq : session.run.residual.capacity edit.removed.tail edit.removed.head + loss.amount = edit.removed.capacity

private def Session.detourBlocked (session : Session n base source sink) (edit : DecreaseEdit n base reduced)
    (query : Search) (same : query = searchDetour session edit.removed.tail edit.removed.head 1)
    (missing : query.reached edit.removed.head = false)
    (under : session.run.residual.capacity edit.removed.tail edit.removed.head < edit.removed.capacity) :
    DecreaseCancellation session edit := by
  let u := edit.removed.tail
  let v := edit.removed.head
  let original := Network.ofArcs n base
  let reducedNet := Network.ofArcs n reduced
  let net := session.run.residual
  let ref := detourReference net u v 1
  let side := query.reached
  have replay : query = ref.search u v := same.trans (searchDetour_exact session u v 1)
  have netSize : net.size = n := session.residualSize
  have stops : side v = false := missing
  have liveU : u < net.size := session.residualSize.symm ▸ edit.bounded.1
  have liveV : v < net.size := session.residualSize.symm ▸ edit.bounded.2
  have starts : side u = true := by
    change query.reached u = true
    rw [replay]
    exact ref.search_source (by simpa [ref] using liveU)
  let drop : WeightedArc := ⟨u,v,net.capacity u v⟩
  let clipped := net.reduce drop
  have dropBound : drop.bounded n := edit.bounded
  have dropFit : drop.bounded net.size := ⟨liveU,liveV⟩
  have singular (a : WeightedArc) (fit : a.bounded n) (e : WeightedArc) (used : e ∈ [a]) : e.bounded n :=
    (List.mem_singleton.mp used).symm ▸ fit
  have sole (i j : Nat) (fromOn : side i = true) (toOff : side j = false)
      (positive : 0 < net.dense.capacity i j) : i = u ∧ j = v := by
    by_cases pair : (u = i ∧ v = j) ∨ (v = i ∧ u = j)
    · rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨rfl,rfl⟩
      · simp [stops] at fromOn
    · obtain ⟨hi,hj⟩ := Network.capacity_bounds net.dense_square positive
      have enabled : 0 < ref.capacity i j := by
        rw [detourReference_one,if_neg pair]
        exact positive
      have shut := ref.search_closed (by simpa [ref] using liveU)
        (show (ref.search u v).reached v = false from replay ▸ stops)
        (show (ref.search u v).reached i = true from replay ▸ fromOn)
        (by simpa [ref] using hi) (by simpa [ref] using hj) enabled
      have visited : side j = true := by
        change query.reached j = true
        rwa [replay]
      simp [toOff] at visited
  have clippedClosed : clipped.dense.cutCost side = 0 := by
    apply Network.cutCost_zero
    intro i j fromOn toOff
    apply Nat.eq_zero_of_not_pos
    intro positive
    have point := cancel_slot net drop dropFit (Nat.le_refl _) i j
    change net.dense.capacity i j = clipped.dense.capacity i j + _ at point
    obtain ⟨rfl,rfl⟩ := sole i j fromOn toOff (by omega)
    rw [clipped.dense_capacity (by simpa [clipped] using liveU) (by simpa [clipped] using liveV),
      net.reduce_capacity] at positive
    simp [drop] at positive
  have residualCost : net.dense.cutCost side = net.capacity u v := by
    rw [Network.cutCost_add_capacity (base := clipped.dense) (delta := Network.ofArcs n [drop])
      (by simp [clipped]) (by simp [clipped,Network.size_ofArcs,netSize])
      (fun i j => by simpa only [netSize] using cancel_slot net drop dropFit (Nat.le_refl _) i j),
      clippedClosed,Nat.zero_add,Network.cutCost_ofArcs _ _ (singular drop dropBound)]
    simp [drop,WeightedArc.crossing,starts,stops]

  have hs : source < original.size := by simpa [original,Network.size_ofArcs] using session.sourceBound
  have ht : sink < original.size := by simpa [original,Network.size_ofArcs] using session.sinkBound
  let deficit := edit.removed.capacity-net.capacity u v
  have positive : 0 < deficit := Nat.sub_pos_iff_lt.mpr under
  have row := session.conserved.cut_balance hs session.terminal.1 session.terminal.2
  rw [← session.minimum_exact,session.closed,Nat.zero_add] at row
  have shift := session.conserved.cut_shift hs ht session.distinct (row.symm.trans (Nat.add_comm _ _)) side
  change original.cutCost side + _ = net.dense.cutCost side + _ at shift
  rw [residualCost] at shift
  have cost := edit.cutCost side
  change original.cutCost side = reducedNet.cutCost side + edit.removed.crossing side at cost
  have crossed : edit.removed.crossing side = edit.removed.capacity := by
    have ends : side edit.removed.tail = true ∧ side edit.removed.head = false := ⟨starts,stops⟩
    simp [WeightedArc.crossing,ends.1,ends.2]
  rw [crossed] at cost
  change net.capacity u v < edit.removed.capacity at under
  have separates : SourceSide source sink side := by
    cases left : side source <;> cases right : side sink <;>
      simp [left,right,SourceSide] at shift ⊢ <;> omega
  simp [separates.1,separates.2] at shift
  refine ⟨⟨deficit,positive,by change edit.removed.capacity-net.capacity u v ≤ session.minimum; omega,
    query,separates,?_,?_⟩,⟨starts,stops⟩,sole,?_⟩
  · change reducedNet.cutCost side = session.minimum - (edit.removed.capacity-net.capacity u v)
    omega
  · intro candidate legal
    have balance := session.conserved.cut_excess hs session.terminal.1 session.terminal.2 session.closed legal.1 legal.2
    rw [← session.minimum_exact,edit.cutCost candidate] at balance
    change reducedNet.cutCost candidate + edit.removed.crossing candidate =
      session.minimum + net.dense.cutCost candidate at balance
    change session.minimum - (edit.removed.capacity-net.capacity u v) ≤ reducedNet.cutCost candidate
    cases first : candidate edit.removed.tail <;> cases second : candidate edit.removed.head <;>
      simp [WeightedArc.crossing,first,second] at balance <;> try omega
    have slot := net.dense.capacity_le_cutCost (by simpa using liveU) (by simpa using liveV) first second
    rw [net.dense_capacity liveU liveV] at slot
    omega
  · change net.capacity u v + (edit.removed.capacity-net.capacity u v) = edit.removed.capacity
    omega

private def cancellationCapacity (net : SparseNetwork) (side : Nat → Bool) (u v amount i j : Nat) : Nat :=
  if (side i = side j ∨ (i = v ∧ j = u)) ∧ amount ≤ net.capacity i j then net.capacity i j else 0

private theorem cancellationCapacity_positive (net : SparseNetwork) (side : Nat → Bool) (u v amount i j : Nat)
    (live : 0 < cancellationCapacity net side u v amount i j) :
    (side i = side j ∨ (i = v ∧ j = u)) ∧ amount ≤ net.capacity i j ∧ 0 < net.capacity i j := by
  unfold cancellationCapacity at live
  split at live
  · rename_i enabled
    exact ⟨enabled.1,enabled.2,live⟩
  · omega

/-- A single reverse path traversing the edited arc can cancel the exact unavoidable loss.
Search stays on each cut side until crossing the edited pair in the reverse direction. -/
def DecreaseCancellation.tryReverse {session : Session n base source sink} {edit : DecreaseEdit n base reduced}
    (plan : DecreaseCancellation session edit) : Option (Session n reduced source sink) := by
  let net := session.run.residual
  let u := edit.removed.tail
  let v := edit.removed.head
  let side := plan.loss.cut.reached
  let amount := plan.loss.amount
  let reader := cancellationCapacity net side u v amount
  let ref := Network.ofFn net.size reader
  let query := searchWithCapacity net.size reader sink source session.neighbors.vertices
  have size : ref.size = net.size := Network.size_ofFn ..
  have capacity (i j : Nat) (hi : i < ref.size) (hj : j < ref.size) :
      ref.capacity i j = reader i j := Network.capacity_ofFn _ _ (size ▸ hi) (size ▸ hj)
  have allowed (i j : Nat) (live : 0 < ref.capacity i j) :
      (side i = side j ∨ (i = v ∧ j = u)) ∧ amount ≤ net.dense.capacity i j ∧ 0 < net.dense.capacity i j := by
    obtain ⟨hi,hj⟩ := Network.capacity_bounds (net := ref) (@Network.square_ofFn net.size reader) live
    rw [capacity i j hi hj] at live
    rw [net.dense_capacity (size ▸ hi) (size ▸ hj)]
    exact cancellationCapacity_positive net side u v amount i j live
  have exactSearch : query = ref.search sink source := by
    change searchWithCapacity net.size reader sink source session.neighbors.vertices = _
    rw [← size]
    calc
      searchWithCapacity ref.size reader sink source session.neighbors.vertices =
        searchWithCapacity ref.size ref.capacity sink source session.neighbors.vertices :=
          searchWithCapacity_congr _ _ _ _ fun i j hi hj => (capacity i j hi hj).symm
      _ = ref.search sink source := by
        apply Network.searchWith_supported session.neighbors
          (size.trans (session.residualSize.trans (Network.size_ofArcs ..).symm))
        intro i j _ _ live
        have prior := (allowed i j live).2.2
        have pair := session.conserved.pairs i j
        change net.dense.capacity i j + net.dense.capacity j i = _ at pair
        omega
  if hit : query.reached source = true then
    have spec : (ref.search sink source).reached source = true := exactSearch ▸ hit
    have ht : sink < ref.size := (size.trans session.residualSize).symm ▸ session.sinkBound
    have hs : source < ref.size := (size.trans session.residualSize).symm ▸ session.sourceBound
    have witness := ref.search_augmenting_path ht hs (Ne.symm session.distinct) spec
    let raw := query.path sink source
    have returns : raw.isSome = true := by
      obtain ⟨path,found,_⟩ := witness
      simp [raw,exactSearch,found]
    let path := raw.get returns
    have read : (ref.search sink source).path sink source = some path := by simp [path,raw,exactSearch]
    have picked : AugmentingPath ref path := by
      obtain ⟨xs,found,good⟩ := witness
      rw [read] at found
      exact (Option.some.inj found).symm ▸ good
    have support (p : Arc) (used : p ∈ path) := allowed p.1 p.2 (picked.positive p used)
    have good : AugmentingPath net.dense path :=
      ⟨picked.nonempty,fun p used => (support p used).2.2,picked.distinct,picked.noReverse⟩
    have fits (p : Arc) (used : p ∈ path) := (support p used).2.1
    have selectedPair : (v,u) ∈ path := by
      obtain ⟨xs,found,walk⟩ := ref.search_path_witness ht hs spec
      rw [read] at found
      have maps : path = xs.map rawArc := Option.some.inj found
      obtain ⟨p,used,first,last⟩ := walk.crosses (fun x => side x.val) plan.loss.legal.2 plan.loss.legal.1
      have edge : rawArc p ∈ path := maps.symm ▸ List.mem_map.mpr ⟨p,used,rfl⟩
      rcases (support (rawArc p) edge).1 with together | ⟨tail,head⟩
      · simp [rawArc,first,last] at together
      · exact (Prod.ext (x := rawArc p) (y := (v,u)) tail head) ▸ edge
    have rows (i : Nat) : ((net.dense.augment amount path).rowTotal i : Int) =
        (net.dense.rowTotal i : Int) + (if i = source then (amount : Int) else 0) -
          (if i = sink then (amount : Int) else 0) := by
      obtain ⟨xs,found,walk⟩ := ref.search_path_witness ht hs spec
      rw [read] at found
      have maps : path = xs.map rawArc := Option.some.inj found
      rw [maps]
      exact Network.augment_row walk (by simp [size]) net.dense_square amount
        (fun p used => fits (rawArc p) (maps.symm ▸ List.mem_map.mpr ⟨p,used,rfl⟩)) i
    let reversed := net.augment amount path
    let final := reversed.reduce edit.removed
    have finalSize : final.size = n := by simp [final,reversed,net,session.residualSize]
    have revSize : reversed.size = n := by simp [reversed,net,session.residualSize]
    have reversedDense : reversed.dense = net.dense.augment amount path :=
      net.dense_augment amount session.symmetric good
    have step : Conserved net.dense reversed.dense source sink := by
      refine ⟨by simp [reversed],?_,?_⟩
      · rw [reversedDense]
        exact Network.augment_pair net.dense_square amount good fits
      · intro i hs ht
        have delta := rows i
        rw [reversedDense]
        simp [hs,ht] at delta
        omega
    have updated (i j : Nat) : reversed.dense.capacity i j =
        if (i,j) ∈ path then net.dense.capacity i j-amount
        else if (j,i) ∈ path then net.dense.capacity i j+amount else net.dense.capacity i j := by
      rw [reversedDense,Network.augment_capacity net.dense_square amount
        (fun a used => Network.capacity_bounds net.dense_square (good.positive a used))
        good.distinct good.noReverse (i,j)]
      rfl
    have uv : reversed.capacity u v = edit.removed.capacity := by
      rw [← reversed.dense_capacity (revSize.symm ▸ edit.bounded.1) (revSize.symm ▸ edit.bounded.2),
        updated,if_neg (good.noReverse (v,u) selectedPair),if_pos selectedPair,
        net.dense_capacity (session.residualSize.symm ▸ edit.bounded.1) (session.residualSize.symm ▸ edit.bounded.2)]
      exact plan.amount_eq
    have conserve := edit.conserved_reduce reversed revSize (Nat.le_of_eq uv.symm) (session.conserved.trans step)
    have closed : final.dense.cutCost side = 0 := by
      apply Network.cutCost_zero
      intro i j left right
      have reverseHit : (j,i) ∈ path → j = v ∧ i = u := by
        intro used
        exact ((support (j,i) used).1).resolve_left (by simp [left,right])
      by_cases matchPair : i = u ∧ j = v
      · obtain ⟨rfl,rfl⟩ := matchPair
        rw [final.dense_capacity (finalSize.symm ▸ edit.bounded.1) (finalSize.symm ▸ edit.bounded.2)]
        change (reversed.reduce edit.removed).capacity u v = 0
        rw [reversed.reduce_capacity,uv,if_pos ⟨rfl,rfl⟩,Nat.sub_self]
      · have gone : net.dense.capacity i j = 0 := Nat.eq_zero_of_not_pos (fun h => matchPair (plan.sole i j left right h))
        have forwardOff : (i,j) ∉ path := fun h => by
          have live := good.positive (i,j) h
          change 0 < net.dense.capacity i j at live
          omega
        have backOff : (j,i) ∉ path := fun h => matchPair (reverseHit h).symm
        have after := updated i j
        rw [if_neg forwardOff,if_neg backOff,gone] at after
        have zero := cancel_slot reversed edit.removed (revSize.symm ▸ edit.bounded) (Nat.le_of_eq uv.symm) i j
        change reversed.dense.capacity i j = final.dense.capacity i j + _ at zero
        omega
    refine some ⟨edit.reducedBounded,session.sourceBound,session.sinkBound,session.distinct,
      decreaseNeighbors session edit final finalSize conserve,⟨final,plan.loss.cut,1⟩,conserve,
      reversed.reduce_symmetric edit.removed (net.augment_symmetric amount path session.symmetric),
      plan.loss.legal,closed,?_,session.minimum-amount,?_⟩
    · simpa [final,reversed,net,edit.sameLength] using session.slots_le
    · rw [← plan.loss.cost,Network.cutCost_ofArcs _ _ edit.reducedBounded]
  else
    exact none

/-- Result of trying to retain the old optimum after one capacity decrease. -/
inductive DecreaseOutcome {n source sink : Nat} {base reduced : List WeightedArc}
    (edit : DecreaseEdit n base reduced) (oldValue : Nat) where
  | kept (next : Session n reduced source sink) (same : next.minimum = oldValue) (rounds : Nat)
  | loses (seed : Session n base source sink) (same : seed.minimum = oldValue)
      (plan : DecreaseCancellation seed edit) (rounds : Nat)

def DecreaseOutcome.rounds : DecreaseOutcome (source := source) (sink := sink) (edit : DecreaseEdit n base reduced) oldValue → Nat
  | .kept _ _ rounds => rounds
  | .loses _ _ _ rounds => rounds

def DecreaseOutcome.keeps : DecreaseOutcome (source := source) (sink := sink) (edit : DecreaseEdit n base reduced) oldValue → Bool
  | .kept _ _ _ => true
  | .loses _ _ _ _ => false

private def repairDetours (session : Session n base source sink) (edit : DecreaseEdit n base reduced)
    (fuel spent : Nat) (sufficient : ¬ Exhausted edit.removed.tail edit.removed.head fuel
      (detourReference session.run.residual edit.removed.tail edit.removed.head 1)) :
    { outcome : DecreaseOutcome (source := source) (sink := sink) edit session.minimum //
      outcome.rounds ≤ fuel+spent } := by
  let u := edit.removed.tail
  let v := edit.removed.head
  let net := session.run.residual
  if fits : edit.removed.capacity ≤ net.capacity u v then
    exact ⟨.kept (session.decreaseCovered edit fits) rfl spent,Nat.le_add_left _ _⟩
  else
    cases fuel with
    | zero => exact (sufficient (.zero _)).elim
    | succ fuel =>
      have under : net.capacity u v < edit.removed.capacity := Nat.lt_of_not_ge fits
      let deficit := edit.removed.capacity-net.capacity u v
      have positive : 0 < deficit := Nat.sub_pos_iff_lt.mpr under
      have distinct := (detourRoom session edit under).1
      have room := (detourRoom session edit under).2
      let query := searchDetour session u v 1
      let route := findDetourFrom session (amount := 1) edit.bounded.1 edit.bounded.2 distinct query rfl
      match found : route with
      | none =>
        have missing := findDetourFrom_isSome session (amount := 1) edit.bounded.1 edit.bounded.2 distinct query rfl
        change route.isSome = _ at missing
        rw [found] at missing
        exact ⟨.loses session rfl (session.detourBlocked edit query rfl missing.symm under) spent,Nat.le_add_left _ _⟩
      | some path =>
        let best := net.bottleneck path.path
        let sent := min deficit best
        have bestPos : 0 < best := by
          rw [show best = (detourReference net u v 1).bottleneck path.path from path.bottleneck_ref]
          exact path.filtered.bottleneck_pos
        have sentPos : 0 < sent := Nat.lt_min.mpr ⟨positive,bestPos⟩
        have canSend (p : Arc) (used : p ∈ path.path) : sent ≤ net.dense.capacity p.1 p.2 := by
          have bottleneck : best = net.dense.bottleneck path.path := net.bottleneck_dense _ (fun a h => by
            simpa using Network.capacity_bounds net.dense_square (path.valid.positive a h))
          have bound : sent ≤ net.dense.bottleneck path.path := bottleneck ▸ Nat.min_le_right deficit best
          exact (net.dense.bottleneck_exact _ path.valid.nonempty sent).mp bound p used
        let cycle := path.close sent canSend (session.residualSize.symm ▸ edit.bounded.1)
          (session.residualSize.symm ▸ edit.bounded.2) distinct sentPos
          (Nat.le_trans (Nat.min_le_left _ _) room) session.symmetric
        let next := session.rerouted cycle.val
        if enough : deficit ≤ best then
          have covered : edit.removed.capacity ≤ next.run.residual.capacity u v := by
            change edit.removed.capacity ≤ cycle.val.next.capacity u v
            rw [cycle.val.added,show sent = deficit from Nat.min_eq_left enough]
            change edit.removed.capacity ≤ net.capacity u v + (edit.removed.capacity-net.capacity u v)
            omega
          exact ⟨.kept (next.decreaseCovered edit covered) rfl (spent+1),by simp [DecreaseOutcome.rounds]; omega⟩
        else
          have enoughFuel (longer : Exhausted u v fuel (detourReference cycle.val.next u v 1)) : False := by
            have shadow := path.shadowStep sent cycle.val cycle.property
            have full : sent = (detourReference net u v 1).bottleneck path.path :=
              (Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge enough))).trans path.bottleneck_ref
            have step := shadow.trans (congrArg (fun pushed => (detourReference net u v 1).augment pushed path.path) full)
            exact sufficient (.step path.hit path.found path.filtered
              (Eq.mp (congrArg (Exhausted u v fuel) step) longer))
          have count : fuel+(spent+1) = fuel+1+spent := by omega
          exact count ▸ repairDetours next edit fuel (spent+1) enoughFuel
termination_by fuel

/-- Try retaining the optimum with direct subtraction and successive shortest detours.
If a route falls short, later routes can undo its choices along reverse residual arcs. -/
def Session.repairDecrease (session : Session n base source sink) (edit : DecreaseEdit n base reduced) :
    { outcome : DecreaseOutcome (source := source) (sink := sink) edit session.minimum //
      outcome.rounds ≤ n^3+1 } := by
  have enough (trace : Exhausted edit.removed.tail edit.removed.head (n^3+1)
      (detourReference session.run.residual edit.removed.tail edit.removed.head 1)) : False := by
    let ref := detourReference session.run.residual edit.removed.tail edit.removed.head 1
    have size : ref.size = n := by simp [ref,session.residualSize]
    have count := trace.rounds_le (@Network.square_ofFn session.run.residual.size _)
      (size.symm ▸ edit.bounded.1) (size.symm ▸ edit.bounded.2)
    rw [size] at count
    omega
  exact repairDetours session edit (n^3+1) 0 enough

theorem Session.repairDecrease_keeps (session : Session n base source sink) (edit : DecreaseEdit n base reduced)
    (reference : Session n reduced source sink) :
    (session.repairDecrease edit).val.keeps = true ↔ reference.minimum = session.minimum := by
  generalize (session.repairDecrease edit).val = result
  cases result with
  | kept next same _ =>
    have lower := reference.optimal next.run.cut.reached next.terminal
    have upper := next.optimal reference.run.cut.reached reference.terminal
    rw [← next.minimum_exact] at lower
    rw [← reference.minimum_exact] at upper
    simp [DecreaseOutcome.keeps,(Nat.le_antisymm lower upper).trans same]
  | loses seed same plan _ =>
    have rank := plan.loss.exact reference
    have strict := plan.loss.positive
    have lower : 0 < seed.minimum := Nat.lt_of_lt_of_le strict plan.loss.amount_le
    have lossStrict : reference.minimum < session.minimum := by omega
    simp [DecreaseOutcome.keeps,Nat.ne_of_lt lossStrict]

/-- Read the exact value from the repair result without constructing a cancellation path or rebuilding. -/
def Session.minimumByRepair (session : Session n base source sink) (edit : DecreaseEdit n base reduced) : Nat :=
  match (session.repairDecrease edit).val with
  | .kept next _ _ => next.minimum
  | .loses seed _ plan _ => seed.minimum-plan.loss.amount

theorem Session.minimumByRepair_exact (session : Session n base source sink) (edit : DecreaseEdit n base reduced)
    (reference : Session n reduced source sink) : session.minimumByRepair edit = reference.minimum := by
  unfold minimumByRepair
  split
  · rename_i next _ _ _
    have first := next.optimal reference.run.cut.reached reference.terminal
    have second := reference.optimal next.run.cut.reached next.terminal
    rw [← reference.minimum_exact] at first
    rw [← next.minimum_exact] at second
    exact Nat.le_antisymm first second
  · exact (DecreaseLoss.exact _ reference).symm

/-- Reuse the repaired flow, including a one-path cancellation when available. -/
@[inline] def Session.decrease (session : Session n base source sink) (edit : DecreaseEdit n base reduced) :
    Session n reduced source sink :=
  match (session.repairDecrease edit).val with
  | .kept next _ _ => next
  | .loses _ _ plan _ =>
    match plan.tryReverse with
    | some next => next
    | none => start n reduced edit.reducedBounded session.sourceBound session.sinkBound session.distinct

theorem Session.decrease_value (session : Session n base source sink) (edit : DecreaseEdit n base reduced) :
    (session.decrease edit).minimum = session.minimumAfterDecrease edit.removed edit.bounded :=
  (session.minimumAfterDecrease_exact (session.decrease edit) edit.removed edit.bounded edit.cutCost).symm

end CVLab.FiniteCapacityFlow.CutReuse
