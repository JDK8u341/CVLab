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

private structure DetourPath (net : SparseNetwork) (u v amount : Nat) where
  path : List Arc
  valid : AugmentingPath net.dense path
  fits : ∀ p ∈ path, amount ≤ net.dense.capacity p.1 p.2
  noForward : (u,v) ∉ path
  noBack : (v,u) ∉ path
  rows : ∀ i, ((net.dense.augment amount path).rowTotal i : Int) =
    (net.dense.rowTotal i : Int) + (if i = v then (amount : Int) else 0) -
      (if i = u then (amount : Int) else 0)

private def searchDetour (session : Session n base source sink) (u v amount : Nat) : Search :=
  searchWithCapacity session.run.residual.size (detourCapacity session.run.residual u v amount)
    u v session.neighbors.vertices

private def findDetour (session : Session n base source sink) {u v amount : Nat}
    (hu : u < n) (hv : v < n) (distinct : u ≠ v) : Option (DetourPath session.run.residual u v amount) := by
  let net := session.run.residual
  let reader := detourCapacity net u v amount
  let ref := Network.ofFn net.size reader
  let query := searchDetour session u v amount
  have size : ref.size = net.size := Network.size_ofFn ..
  have cap (i j : Nat) (hi : i < ref.size) (hj : j < ref.size) :
      ref.capacity i j = reader i j := Network.capacity_ofFn _ _ (size ▸ hi) (size ▸ hj)
  have support (i j : Nat) (hi : i < ref.size) (hj : j < ref.size) (on : 0 < ref.capacity i j) :
      ¬((u = i ∧ v = j) ∨ (v = i ∧ u = j)) ∧ amount ≤ net.dense.capacity i j ∧ 0 < net.dense.capacity i j := by
    rw [cap i j hi hj] at on
    rw [net.dense_capacity (size ▸ hi) (size ▸ hj)]
    exact detourCapacity_positive net u v amount i j on
  have exactSearch : query = ref.search u v := by
    change searchWithCapacity net.size reader u v session.neighbors.vertices = _
    rw [← size]
    calc
      searchWithCapacity ref.size reader u v session.neighbors.vertices =
        searchWithCapacity ref.size ref.capacity u v session.neighbors.vertices :=
          searchWithCapacity_congr _ _ _ _ fun i j hi hj => (cap i j hi hj).symm
      _ = ref.search u v := by
        apply Network.searchWith_supported session.neighbors
          (size.trans (session.residualSize.trans (Network.size_ofArcs ..).symm))
        intro i j hi hj live
        have old := (support i j hi hj live).2.2
        have pairs := session.conserved.pairs i j
        change net.dense.capacity i j + net.dense.capacity j i = _ at pairs
        omega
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
      obtain ⟨hi,hj⟩ := Network.capacity_bounds (Network.square_ofFn _ _) live
      exact support p.1 p.2 hi hj live
    refine some ⟨path,⟨valid.nonempty,fun p h => (usable p h).2.2,valid.distinct,valid.noReverse⟩,
      fun p h => (usable p h).2.1,fun h => (usable (u,v) h).1 (.inl ⟨rfl,rfl⟩),
      fun h => (usable (v,u) h).1 (.inr ⟨rfl,rfl⟩),?_⟩
    intro i
    obtain ⟨xs,found,walk⟩ := ref.search_path_witness fromBound toBound reaches
    rw [read] at found
    have maps : path = xs.map rawArc := Option.some.inj found
    rw [maps]
    exact Network.augment_row walk (by simp [size]) net.dense_square amount
      (fun p used => (usable (rawArc p) (maps.symm ▸ List.mem_map.mpr ⟨p,used,rfl⟩)).2.1) i
  else
    exact none

private theorem findDetour_isSome (session : Session n base source sink) {u v amount : Nat}
    (hu : u < n) (hv : v < n) (distinct : u ≠ v) :
    (findDetour session (amount := amount) hu hv distinct).isSome = (searchDetour session u v amount).reached v := by
  unfold findDetour
  dsimp only
  split <;> simp_all

private structure Circulation (net : SparseNetwork) (u v amount : Nat) where
  next : SparseNetwork
  size : next.size = net.size
  slots : next.slotCount = net.slotCount
  symmetric : next.Symmetric
  added : next.capacity u v = net.capacity u v+amount
  pairs : ∀ i j, next.dense.capacity i j+next.dense.capacity j i =
    net.dense.capacity i j+net.dense.capacity j i
  rows : ∀ i, next.dense.rowTotal i = net.dense.rowTotal i

private def DetourPath.close (detour : DetourPath net u v amount)
    (hu : u < net.size) (hv : v < net.size) (different : u ≠ v) (positive : 0 < amount)
    (room : amount ≤ net.capacity v u) (symmetry : net.Symmetric) : Circulation net u v amount := by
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
  refine ⟨back,by simp [back,away],by simp [back,away],away.augment_symmetric _ _ awaySym,?_,?_,?_⟩
  · rw [← back.dense_capacity (by simpa [back,away] using hu) (by simpa [back,away] using hv),backDense,
      Network.augmentArc_capacity away.dense_square amount inside pairDiff (u,v)]
    simp [flipArc,Ne.symm different,forwardSame,net.dense_capacity hu hv]
  · intro i j
    rw [away.dense_augment amount awaySym single]
    rw [Network.augment_pair away.dense_square amount single
      (fun a used => by obtain rfl := List.mem_singleton.mp used; exact roomAfter)]
    rw [awayDense]
    exact Network.augment_pair net.dense_square amount detour.valid detour.fits i j
  · intro i
    have there := detour.rows i
    have returning := Network.row_augmentArc (arc := (v,u)) away.dense_square amount inside (Ne.symm different) roomAfter i
    rw [← awayDense] at there
    rw [← backDense] at returning
    simp only [Prod.fst,Prod.snd] at returning
    omega

private def Session.rerouted (session : Session n base source sink)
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
    have pair := session.conserved.pairs u v
    rw [net.dense_capacity hu hv,net.dense_capacity hv hu] at pair
    have old := edit.capacity u v
    have addition : (Network.ofArcs n [edit.removed]).capacity u v = edit.removed.capacity := by
      rw [Network.capacity_singleArc _ _ edit.bounded]
      exact if_pos ⟨rfl,rfl⟩
    rw [addition] at old
    have room : amount ≤ net.capacity v u := by dsimp only [amount]; omega
    have distinct : u ≠ v := by
      intro equal
      have under : net.capacity u v < edit.removed.capacity := by
        change 0 < edit.removed.capacity-net.capacity u v at positive
        omega
      rw [equal] at pair old under
      omega
    exact (findDetour session (u := u) (v := v) (amount := amount) edit.bounded.1 edit.bounded.2 distinct).map fun path =>
      let cycle := path.close hu hv distinct positive room session.symmetric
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
  · generalize findDetour session edit.bounded.1 edit.bounded.2 _ = path at result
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

/-- Try the direct update, then one detour. Rebuild only if both local methods fail. -/
@[inline] def Session.decrease (session : Session n base source sink) (edit : DecreaseEdit n base reduced) :
    Session n reduced source sink :=
  match session.tryDecreaseCovered edit with
  | some next => next
  | none =>
    match session.tryDecreaseDetour edit with
    | some next => next
    | none => start n reduced edit.reducedBounded session.sourceBound session.sinkBound session.distinct

theorem Session.decrease_value (session : Session n base source sink) (edit : DecreaseEdit n base reduced) :
    (session.decrease edit).minimum = session.minimumAfterDecrease edit.removed edit.bounded :=
  (session.minimumAfterDecrease_exact (session.decrease edit) edit.removed edit.bounded edit.cutCost).symm

end CVLab.FiniteCapacityFlow.CutReuse
