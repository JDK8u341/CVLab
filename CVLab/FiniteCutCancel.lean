import CVLab.FiniteCutRepair

namespace CVLab.FiniteCapacityFlow.CutReuse

variable {n source sink : Nat} {base reduced : List WeightedArc}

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

variable {session : Session n base source sink} {edit : DecreaseEdit n base reduced}
variable {plan : DecreaseCancellation session edit} {paid threshold : Nat}

/-- Before debiting the edited slot, the residual has already withdrawn `paid` units of flow. -/
private structure CancellationState (plan : DecreaseCancellation session edit) (paid : Nat) where
  net : SparseNetwork
  size : net.size = n
  symmetric : net.Symmetric
  keysBounded : net.KeysBounded
  slots : net.slotCount = session.run.residual.slotCount
  feasible : Conserved (Network.ofArcs n base) net.dense source sink
  paid_le : paid ≤ plan.loss.amount
  forward : net.capacity edit.removed.tail edit.removed.head =
    session.run.residual.capacity edit.removed.tail edit.removed.head+paid
  balance : (Network.ofArcs n base).rowTotal source = net.dense.rowTotal source+(session.minimum-paid)
  sole : ∀ i j, plan.loss.cut.reached i = true → plan.loss.cut.reached j = false →
    0 < net.dense.capacity i j → i = edit.removed.tail ∧ j = edit.removed.head

@[inline] private def CancellationState.initial (plan : DecreaseCancellation session edit) : CancellationState plan 0 := by
  have flow := session.conserved.cut_balance (by simpa [Network.size_ofArcs] using session.sourceBound)
    session.terminal.1 session.terminal.2
  rw [← session.minimum_exact,session.closed,Nat.zero_add,Nat.add_comm] at flow
  exact ⟨session.run.residual,session.residualSize,session.symmetric,session.keysBounded,rfl,session.conserved,Nat.zero_le _,
    by simp,by simpa using flow.symm,plan.sole⟩

/-- Keep the edited pair in both directions so residual updates commute with the restriction. -/
private def inCancellationGraph (side : Nat → Bool) (u v i j : Nat) : Prop :=
  side i = side j ∨ (i = v ∧ j = u) ∨ (i = u ∧ j = v)

private instance (side : Nat → Bool) (u v i j : Nat) : Decidable (inCancellationGraph side u v i j) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

private theorem inCancellationGraph_flip (side : Nat → Bool) (u v i j : Nat) :
    inCancellationGraph side u v i j ↔ inCancellationGraph side u v j i := by
  unfold inCancellationGraph
  constructor
  · rintro (same | ⟨left,right⟩ | ⟨left,right⟩)
    · exact .inl same.symm
    · exact .inr (.inr ⟨right,left⟩)
    · exact .inr (.inl ⟨right,left⟩)
  · rintro (same | ⟨left,right⟩ | ⟨left,right⟩)
    · exact .inl same.symm
    · exact .inr (.inr ⟨right,left⟩)
    · exact .inr (.inl ⟨right,left⟩)

private def cancellationCapacity (net : SparseNetwork) (side : Nat → Bool) (u v amount i j : Nat) : Nat :=
  if inCancellationGraph side u v i j ∧ amount ≤ net.capacity i j then net.capacity i j else 0

private theorem cancellationCapacity_positive (net : SparseNetwork) (side : Nat → Bool) (u v amount i j : Nat)
    (live : 0 < cancellationCapacity net side u v amount i j) :
    inCancellationGraph side u v i j ∧ amount ≤ net.capacity i j ∧ 0 < net.capacity i j := by
  unfold cancellationCapacity at live
  split at live
  · rename_i enabled
    exact ⟨enabled.1,enabled.2,live⟩
  · omega

private def CancellationState.reference (state : CancellationState plan paid) (threshold : Nat) : Network :=
  Network.ofFn state.net.size
    (cancellationCapacity state.net plan.loss.cut.reached edit.removed.tail edit.removed.head threshold)

@[simp] private theorem CancellationState.reference_size (state : CancellationState plan paid) (threshold : Nat) :
    (state.reference threshold).size = state.net.size := Network.size_ofFn ..

private theorem CancellationState.reference_square (state : CancellationState plan paid) (threshold : Nat) :
    (state.reference threshold).Square := @Network.square_ofFn _ _

private theorem CancellationState.enables (state : CancellationState plan paid) {threshold i j : Nat}
    (live : 0 < (state.reference threshold).capacity i j) :
    inCancellationGraph plan.loss.cut.reached edit.removed.tail edit.removed.head i j ∧
      threshold ≤ state.net.dense.capacity i j ∧ 0 < state.net.dense.capacity i j := by
  obtain ⟨hi,hj⟩ := Network.capacity_bounds (state.reference_square threshold) live
  rw [state.reference_size] at hi hj
  rw [show (state.reference threshold).capacity i j = _ from Network.capacity_ofFn _ _ hi hj] at live
  rw [state.net.dense_capacity hi hj]
  exact cancellationCapacity_positive _ _ _ _ _ _ _ live

private theorem CancellationState.maskCapacity (state : CancellationState plan paid) (i j : Nat) :
    (state.reference 1).capacity i j =
      if inCancellationGraph plan.loss.cut.reached edit.removed.tail edit.removed.head i j then
        state.net.dense.capacity i j else 0 := by
  by_cases inside : i < state.net.size ∧ j < state.net.size
  · rw [show (state.reference 1).capacity i j = _ from Network.capacity_ofFn _ _ inside.1 inside.2,
      state.net.dense_capacity inside.1 inside.2]
    unfold cancellationCapacity
    split
    · rename_i h
      rw [if_pos h.1]
    · rename_i h
      split
      · rename_i allows
        have no : ¬ 1 ≤ state.net.capacity i j := fun yes => h ⟨allows,yes⟩
        omega
      · rfl
  · have first : ¬(i < (state.reference 1).size ∧ j < (state.reference 1).size) := by simpa using inside
    have second : ¬(i < state.net.dense.size ∧ j < state.net.dense.size) := by simpa using inside
    rw [Network.capacity_outside (state.reference_square _) first,Network.capacity_outside state.net.dense_square second]
    split <;> rfl

@[inline] private def CancellationState.search (state : CancellationState plan paid) (threshold : Nat) : Search :=
  searchWithCapacity state.net.size
    (cancellationCapacity state.net plan.loss.cut.reached edit.removed.tail edit.removed.head threshold)
    sink source session.neighbors.vertices

private theorem CancellationState.search_exact (state : CancellationState plan paid) (threshold : Nat) :
    state.search threshold = (state.reference threshold).search sink source := by
  let ref := state.reference threshold
  let reader := cancellationCapacity state.net plan.loss.cut.reached edit.removed.tail edit.removed.head threshold
  have size : ref.size = state.net.size := state.reference_size threshold
  change searchWithCapacity state.net.size reader sink source session.neighbors.vertices = _
  rw [← size]
  calc
    searchWithCapacity ref.size reader sink source session.neighbors.vertices =
        searchWithCapacity ref.size ref.capacity sink source session.neighbors.vertices :=
      searchWithCapacity_congr _ _ _ _ fun i j hi hj =>
        (Network.capacity_ofFn _ reader (size ▸ hi) (size ▸ hj)).symm
    _ = ref.search sink source := by
      apply Network.searchWith_supported session.neighbors
        (size.trans (state.size.trans (Network.size_ofArcs ..).symm))
      intro i j _ _ live
      have prior := (state.enables live).2.2
      have pair := state.feasible.pairs i j
      omega

private structure CancellationPath (state : CancellationState plan paid) (threshold : Nat) where
  path : List Arc
  valid : AugmentingPath state.net.dense path
  masked : AugmentingPath (state.reference threshold) path
  found : ((state.reference threshold).search sink source).path sink source = some path
  enabled : ∀ p ∈ path, inCancellationGraph plan.loss.cut.reached edit.removed.tail edit.removed.head p.1 p.2
  fits : ∀ p ∈ path, threshold ≤ state.net.dense.capacity p.1 p.2
  central : (edit.removed.head,edit.removed.tail) ∈ path
  rows : ∀ amount, (∀ p ∈ path, amount ≤ state.net.dense.capacity p.1 p.2) → ∀ i,
    ((state.net.dense.augment amount path).rowTotal i : Int) = (state.net.dense.rowTotal i : Int) +
      (if i = source then (amount : Int) else 0) - (if i = sink then (amount : Int) else 0)

@[inline] private def CancellationState.route (state : CancellationState plan paid) (threshold : Nat) (query : Search)
    (searchEq : query = state.search threshold) (reached : query.reached source = true) : CancellationPath state threshold := by
  let ref := state.reference threshold
  let side := plan.loss.cut.reached
  have replay : query = ref.search sink source := searchEq.trans (state.search_exact threshold)
  have size : ref.size = n := (state.reference_size threshold).trans state.size
  have ht : sink < ref.size := size.symm ▸ session.sinkBound
  have hs : source < ref.size := size.symm ▸ session.sourceBound
  have hit : (ref.search sink source).reached source = true := replay ▸ reached
  have witness := ref.search_augmenting_path ht hs (Ne.symm session.distinct) hit
  let raw := query.path sink source
  have returns : raw.isSome = true := by
    obtain ⟨path,found,_⟩ := witness
    simp [raw,replay,found]
  let path := raw.get returns
  have read : (ref.search sink source).path sink source = some path := by simp [path,raw,replay]
  have picked : AugmentingPath ref path := by
    obtain ⟨xs,found,good⟩ := witness
    rw [read] at found
    exact (Option.some.inj found).symm ▸ good
  have support (p : Arc) (used : p ∈ path) := state.enables (picked.positive p used)
  refine ⟨path,⟨picked.nonempty,fun p used => (support p used).2.2,picked.distinct,picked.noReverse⟩,
    picked,read,fun p used => (support p used).1,fun p used => (support p used).2.1,?_,?_⟩
  · obtain ⟨xs,found,walk⟩ := ref.search_path_witness ht hs hit
    rw [read] at found
    have maps : path = xs.map rawArc := Option.some.inj found
    obtain ⟨p,used,first,last⟩ := walk.crosses (fun x => side x.val) plan.loss.legal.2 plan.loss.legal.1
    have edge : rawArc p ∈ path := maps.symm ▸ List.mem_map.mpr ⟨p,used,rfl⟩
    rcases (support (rawArc p) edge).1 with together | ⟨tail,head⟩ | ⟨tail,head⟩
    · change side p.1.val = side p.2.val at together
      simp [first,last] at together
    · exact (Prod.ext (x := rawArc p) (y := (edit.removed.head,edit.removed.tail)) tail head) ▸ edge
    · change p.1.val = edit.removed.tail at tail
      have impossible := congrArg side tail
      have port : side edit.removed.tail = true := plan.ports.1
      simp [first,port] at impossible
  · intro amount fits i
    obtain ⟨xs,found,walk⟩ := ref.search_path_witness ht hs hit
    rw [read] at found
    have maps : path = xs.map rawArc := Option.some.inj found
    rw [maps]
    exact Network.augment_row walk (by simp [size,state.size]) state.net.dense_square amount
      (fun p used => fits (rawArc p) (maps.symm ▸ List.mem_map.mpr ⟨p,used,rfl⟩)) i

variable {state : CancellationState plan paid}

private theorem CancellationPath.offPair (route : CancellationPath state threshold) {i j : Nat}
    (left : plan.loss.cut.reached i = true) (right : plan.loss.cut.reached j = false)
    (other : ¬(i = edit.removed.tail ∧ j = edit.removed.head)) : (i,j) ∉ route.path ∧ (j,i) ∉ route.path := by
  have absent (a b : Nat) (cross : plan.loss.cut.reached a ≠ plan.loss.cut.reached b)
      (none : ¬(a = edit.removed.head ∧ b = edit.removed.tail) ∧ ¬(a = edit.removed.tail ∧ b = edit.removed.head)) :
      (a,b) ∉ route.path := fun used => by
    rcases route.enabled (a,b) used with same | backwards | forwards
    · exact cross same
    · exact none.1 backwards
    · exact none.2 forwards
  have cross : plan.loss.cut.reached i ≠ plan.loss.cut.reached j := by simp [left,right]
  have opposite : ¬(i = edit.removed.head ∧ j = edit.removed.tail) := by
    rintro ⟨rfl,_⟩
    simp [plan.ports.2] at left
  exact ⟨absent i j cross ⟨opposite,other⟩,
    absent j i (Ne.symm cross) ⟨fun h => other h.symm,fun h => opposite h.symm⟩⟩

private theorem CancellationPath.updated (route : CancellationPath state threshold) (amount : Nat) (i j : Nat) :
    (state.net.augment amount route.path).dense.capacity i j =
      if (i,j) ∈ route.path then state.net.dense.capacity i j-amount
      else if (j,i) ∈ route.path then state.net.dense.capacity i j+amount else state.net.dense.capacity i j := by
  rw [state.net.dense_augment amount state.symmetric route.valid,
    Network.augment_capacity state.net.dense_square amount
      (fun a used => Network.capacity_bounds state.net.dense_square (route.valid.positive a used))
      route.valid.distinct route.valid.noReverse (i,j)]
  rfl

private def CancellationState.push (state : CancellationState plan paid) (route : CancellationPath state threshold)
    (amount : Nat) (fits : ∀ p ∈ route.path, amount ≤ state.net.dense.capacity p.1 p.2)
    (budget : paid+amount ≤ plan.loss.amount) : CancellationState plan (paid+amount) := by
  let next := state.net.augment amount route.path
  have size : next.size = n := by simp [next,state.size]
  have dense : next.dense = state.net.dense.augment amount route.path :=
    state.net.dense_augment amount state.symmetric route.valid
  have step : Conserved state.net.dense next.dense source sink := by
    refine ⟨by simp [next],?_,?_⟩
    · rw [dense]
      exact Network.augment_pair state.net.dense_square amount route.valid fits
    · intro i hs ht
      have delta := route.rows amount fits i
      rw [dense]
      simp [hs,ht] at delta
      omega
  refine ⟨next,size,state.net.augment_symmetric _ _ state.symmetric,state.net.augment_bounded _ _ state.keysBounded,
    by simpa [next] using state.slots,
    state.feasible.trans step,budget,?_,?_,?_⟩
  · let u := edit.removed.tail
    let v := edit.removed.head
    change next.capacity u v = _
    rw [← next.dense_capacity (size.symm ▸ edit.bounded.1) (size.symm ▸ edit.bounded.2),
      route.updated amount u v,if_neg (route.valid.noReverse (v,u) route.central),if_pos route.central,
      state.net.dense_capacity (state.size.symm ▸ edit.bounded.1) (state.size.symm ▸ edit.bounded.2),
      state.forward,Nat.add_assoc]
  · have row := route.rows amount fits source
    simp [session.distinct] at row
    rw [← dense] at row
    have orig := state.balance
    have total := plan.loss.amount_le
    change (Network.ofArcs n base).rowTotal source = next.dense.rowTotal source+(session.minimum-(paid+amount))
    omega
  · intro i j left right positive
    by_cases isPair : i = edit.removed.tail ∧ j = edit.removed.head
    · exact isPair
    · obtain ⟨first,second⟩ := route.offPair left right isPair
      change 0 < (state.net.augment amount route.path).dense.capacity i j at positive
      rw [route.updated,if_neg first,if_neg second] at positive
      exact state.sole i j left right positive

@[inline] private def CancellationState.finish (state : CancellationState plan plan.loss.amount) (rounds : Nat) :
    Session n reduced source sink := by
  let final := state.net.reduce edit.removed
  have size : final.size = n := by simp [final,state.size]
  have uv := state.forward.trans plan.amount_eq
  have conserved := edit.conserved_reduce state.net state.size (Nat.le_of_eq uv.symm) state.feasible
  have closed : final.dense.cutCost plan.loss.cut.reached = 0 := by
    apply Network.cutCost_zero
    intro i j left right
    apply Nat.eq_zero_of_not_pos
    intro live
    have point := cancel_slot state.net edit.removed (state.size.symm ▸ edit.bounded) (Nat.le_of_eq uv.symm) i j
    change state.net.dense.capacity i j = final.dense.capacity i j + _ at point
    obtain ⟨rfl,rfl⟩ := state.sole i j left right (by omega)
    rw [final.dense_capacity (size.symm ▸ edit.bounded.1) (size.symm ▸ edit.bounded.2)] at live
    change 0 < (state.net.reduce edit.removed).capacity edit.removed.tail edit.removed.head at live
    rw [state.net.reduce_capacity,uv,if_pos ⟨rfl,rfl⟩,Nat.sub_self] at live
    omega
  refine ⟨edit.reducedBounded,session.sourceBound,session.sinkBound,session.distinct,
    decreaseNeighbors session edit final size conserved,⟨final,.ofSearch plan.loss.cut,rounds⟩,conserved,
    state.net.reduce_symmetric edit.removed state.symmetric,state.net.reduce_bounded edit.removed state.keysBounded,
    plan.loss.legal,closed,?_,
    session.minimum-plan.loss.amount,?_⟩
  · simpa [final,state.slots,edit.sameLength] using session.slots_le
  · rw [← plan.loss.cost,Network.cutCost_ofArcs _ _ edit.reducedBounded]
    rfl

private theorem CancellationState.notClosedWithinSameSide (state : CancellationState plan paid)
    (short : paid < plan.loss.amount) {side : Nat → Bool}
    (same : side source = side sink) (ports : SourceSide edit.removed.tail edit.removed.head side)
    (sole : ∀ i j, side i = true → side j = false → 0 < state.net.dense.capacity i j →
      i = edit.removed.tail ∧ j = edit.removed.head) : False := by
  let u := edit.removed.tail
  let v := edit.removed.head
  let r := state.net.capacity u v
  let single : WeightedArc := ⟨u,v,r⟩
  have cap (a : WeightedArc) (used : a ∈ [single]) : a.bounded n :=
    (List.mem_singleton.mp used).symm ▸ edit.bounded
  have upper : state.net.dense.cutCost side ≤ r := by
    have le := Network.cutCost_mono (small := state.net.dense) (large := Network.ofArcs n [single])
      (by simp [state.size,Network.size_ofArcs]) side (fun i j left right => by
        by_cases on : 0 < state.net.dense.capacity i j
        · obtain ⟨rfl,rfl⟩ := sole i j left right on
          rw [Network.capacity_singleArc _ single (cap _ List.mem_cons_self),if_pos ⟨rfl,rfl⟩,
            state.net.dense_capacity (state.size.symm ▸ edit.bounded.1) (state.size.symm ▸ edit.bounded.2)]
          exact Nat.le_refl _
        · omega)
    rw [Network.cutCost_ofArcs _ _ cap] at le
    simpa [single,WeightedArc.crossing,show side u = true from ports.1,show side v = false from ports.2] using le
  have shift := state.feasible.cut_shift (by simpa [Network.size_ofArcs] using session.sourceBound)
    (by simpa [Network.size_ofArcs] using session.sinkBound) session.distinct state.balance side
  rw [same] at shift
  have cut := edit.cutCost side
  rw [show edit.removed.crossing side = edit.removed.capacity by simp [WeightedArc.crossing,ports.1,ports.2]] at cut
  have current := state.forward
  have goal := plan.amount_eq
  change r = _ at current
  omega

/-- A blocked return search would force the edited reverse slot across its reachable set. -/
private theorem CancellationState.canCancel (state : CancellationState plan paid) (short : paid < plan.loss.amount) :
    (state.search 1).reached source = true := by
  let ref := state.reference 1
  let X := plan.loss.cut.reached
  let Z := (ref.search sink source).reached
  let u := edit.removed.tail
  let v := edit.removed.head
  let net := state.net
  rw [state.search_exact]
  change Z source = true
  by_cases success : Z source = true
  · exact success
  exfalso
  have misses : Z source = false := Bool.eq_false_iff.mpr success
  have size : ref.size = n := (state.reference_size 1).trans state.size
  have ht : sink < ref.size := size.symm ▸ session.sinkBound
  have reached : Z sink = true := ref.search_source ht
  have xS : X source = true := plan.loss.legal.1
  have xT : X sink = false := plan.loss.legal.2
  have xU : X u = true := plan.ports.1
  have xV : X v = false := plan.ports.2
  have shut (i j : Nat) (fromOn : Z i = true) (toOff : Z j = false)
      (permitted : inCancellationGraph X u v i j) (live : 0 < net.dense.capacity i j) : False := by
    have positive : 0 < ref.capacity i j := by
      rw [state.maskCapacity,if_pos permitted]
      exact live
    obtain ⟨hi,hj⟩ := Network.capacity_bounds (state.reference_square 1) positive
    have seen := ref.search_closed ht misses fromOn hi hj positive
    change Z j = true at seen
    simp [toOff] at seen
  have noU : Z u = false := by
    apply Bool.eq_false_iff.mpr
    intro zU
    let inside : Nat → Bool := fun i => X i && Z i
    apply state.notClosedWithinSameSide short (side := inside)
    · simp [inside,xS,xT,misses]
    · exact ⟨by change (X u && Z u) = true; simp [xU,zU],by change (X v && Z v) = false; simp [xV]⟩
    · intro i j first last live
      have left : X i = true := (Bool.and_eq_true_iff.mp first).1
      have zI : Z i = true := (Bool.and_eq_true_iff.mp first).2
      cases right : X j with
      | false => exact state.sole i j left right live
      | true =>
        have zJ : Z j = false := by simpa [inside,right] using last
        exact (shut i j zI zJ (.inl (left.trans right.symm)) live).elim
  have yesV : Z v = true := by
    by_cases visited : Z v = true
    · exact visited
    exfalso
    have noV : Z v = false := Bool.eq_false_iff.mpr visited
    let inside : Nat → Bool := fun i => X i || Z i
    apply state.notClosedWithinSameSide short (side := inside)
    · simp [inside,xS,xT,reached]
    · exact ⟨by change (X u || Z u) = true; simp [xU],by change (X v || Z v) = false; simp [xV,noV]⟩
    · intro i j first last live
      have right : X j = false := (Bool.or_eq_false_iff.mp last).1
      have zJ : Z j = false := (Bool.or_eq_false_iff.mp last).2
      cases left : X i with
      | true => exact state.sole i j left right live
      | false =>
        have zI : Z i = true := by simpa [inside,left] using first
        exact (shut i j zI zJ (.inl (left.trans right.symm)) live).elim
  have hu : u < net.size := state.size.symm ▸ edit.bounded.1
  have hv : v < net.size := state.size.symm ▸ edit.bounded.2
  apply shut v u yesV noU (.inr (.inl ⟨rfl,rfl⟩))
  have pair := state.feasible.pairs u v
  rw [net.dense_capacity hu hv,net.dense_capacity hv hu] at pair
  have old := edit.capacity u v
  rw [Network.capacity_singleArc _ _ edit.bounded,if_pos ⟨rfl,rfl⟩] at old
  have current := state.forward
  change net.capacity u v = _ at current
  have amount := plan.amount_eq
  rw [net.dense_capacity hv hu]
  omega

private theorem CancellationPath.bottleneck (route : CancellationPath state 1) :
    state.net.bottleneck route.path = (state.reference 1).bottleneck route.path := by
  rw [state.net.bottleneck_dense route.path (fun p used => by
    simpa using Network.capacity_bounds state.net.dense_square (route.valid.positive p used))]
  have agrees (p : Arc) (used : p ∈ route.path) :
      (state.reference 1).capacity p.1 p.2 = state.net.dense.capacity p.1 p.2 := by
    rw [state.maskCapacity,if_pos (route.enabled p used)]
  apply Nat.le_antisymm
  · apply ((state.reference 1).bottleneck_exact _ route.valid.nonempty _).mpr
    intro p used
    rw [agrees p used]
    exact (state.net.dense.bottleneck_exact _ route.valid.nonempty _).mp (Nat.le_refl _) p used
  · apply (state.net.dense.bottleneck_exact _ route.valid.nonempty _).mpr
    intro p used
    rw [← agrees p used]
    exact ((state.reference 1).bottleneck_exact _ route.valid.nonempty _).mp (Nat.le_refl _) p used

private theorem CancellationPath.push_mask (route : CancellationPath state 1)
    (amount : Nat) (fits : ∀ p ∈ route.path, amount ≤ state.net.dense.capacity p.1 p.2)
    (budget : paid+amount ≤ plan.loss.amount) :
    (state.push route amount fits budget).reference 1 = (state.reference 1).augment amount route.path := by
  let next := state.push route amount fits budget
  let ref := state.reference 1
  have square : ref.Square := state.reference_square 1
  apply SparseNetwork.dense_ext (x := next.reference 1) (y := ref.augment amount route.path)
    (by simp [next.size,ref,state.size]) (next.reference_square 1) (Network.square_augment square amount route.path)
  intro i j _ _
  rw [next.maskCapacity,Network.augment_capacity square amount
    (fun a used => Network.capacity_bounds square (route.masked.positive a used))
    route.masked.distinct route.masked.noReverse (i,j)]
  change (if _ then _ else _) =
    (if (i,j) ∈ route.path then (state.reference 1).capacity i j-amount
     else if (j,i) ∈ route.path then (state.reference 1).capacity i j+amount else (state.reference 1).capacity i j)
  rw [state.maskCapacity]
  by_cases enabled : inCancellationGraph plan.loss.cut.reached edit.removed.tail edit.removed.head i j
  · simp only [if_pos enabled]
    change (state.net.augment amount route.path).dense.capacity i j = _
    exact route.updated amount i j
  · have first : (i,j) ∉ route.path := fun used => enabled (route.enabled (i,j) used)
    have second : (j,i) ∉ route.path := fun used =>
      enabled ((inCancellationGraph_flip _ _ _ _ _).mpr (route.enabled (j,i) used))
    simp only [if_neg enabled,if_neg first,if_neg second]

private theorem CancellationState.finish_spec (state : CancellationState plan plan.loss.amount) (rounds : Nat) :
    (state.finish rounds).minimum = session.minimum-plan.loss.amount ∧
      (state.finish rounds).run.augmentations = rounds ∧
      (state.finish rounds).run.residual.slotCount = session.run.residual.slotCount := by
  refine ⟨rfl,rfl,?_⟩
  change (state.net.reduce edit.removed).slotCount = session.run.residual.slotCount
  rw [SparseNetwork.reduce_slots,state.slots]

@[inline] private def CancellationState.finishBounded (state : CancellationState plan plan.loss.amount)
    (rounds limit : Nat) (work : rounds ≤ limit) :
    { next : Session n reduced source sink //
      next.minimum = session.minimum-plan.loss.amount ∧ next.run.augmentations ≤ limit ∧
        next.run.residual.slotCount = session.run.residual.slotCount } := by
  have spec := state.finish_spec rounds
  exact ⟨state.finish rounds,spec.1,spec.2.1.symm ▸ work,spec.2.2⟩

private def cancelLoop (before after : Thunk (List WeightedArc))
    {session : Session n before.get source sink} {edit : DecreaseEdit n before.get after.get}
    {plan : DecreaseCancellation session edit} (paid : Nat) (state : CancellationState plan paid) (fuel rounds : Nat)
    (sufficient : ¬ Exhausted sink source fuel (state.reference 1)) :
    { next : Session n after.get source sink //
      next.minimum = session.minimum-plan.loss.amount ∧ next.run.augmentations ≤ fuel+rounds ∧
        next.run.residual.slotCount = session.run.residual.slotCount } := by
  if done : paid = plan.loss.amount then
    exact (done ▸ state : CancellationState plan plan.loss.amount).finishBounded rounds _ (Nat.le_add_left _ _)
  else
    cases fuel with
    | zero => exact (sufficient (.zero _)).elim
    | succ fuel =>
      have short : paid < plan.loss.amount := Nat.lt_of_le_of_ne state.paid_le done
      let remaining := plan.loss.amount-paid
      let query := state.search 1
      have reached : query.reached source = true := state.canCancel short
      let route := state.route 1 query rfl reached
      let best := state.net.bottleneck route.path
      let sent := min remaining best
      have fits (p : Arc) (used : p ∈ route.path) : sent ≤ state.net.dense.capacity p.1 p.2 := by
        have bottleneck : best = state.net.dense.bottleneck route.path := state.net.bottleneck_dense _ (fun a h => by
          simpa using Network.capacity_bounds state.net.dense_square (route.valid.positive a h))
        have bound : sent ≤ state.net.dense.bottleneck route.path := bottleneck ▸ Nat.min_le_right remaining best
        exact (state.net.dense.bottleneck_exact _ route.valid.nonempty sent).mp bound p used
      have within : paid+sent ≤ plan.loss.amount := by
        have bound : sent ≤ plan.loss.amount-paid := Nat.min_le_left _ _
        omega
      let next := state.push route sent fits within
      if enough : remaining ≤ best then
        have exactPaid : paid+sent = plan.loss.amount := by
          rw [show sent = remaining from Nat.min_eq_left enough]
          change paid+(plan.loss.amount-paid) = plan.loss.amount
          omega
        exact (exactPaid ▸ next : CancellationState plan plan.loss.amount).finishBounded (rounds+1) _ (by omega)
      else
        have room (longer : Exhausted sink source fuel (next.reference 1)) : False := by
          have full : sent = (state.reference 1).bottleneck route.path :=
            (Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge enough))).trans route.bottleneck
          have step := (route.push_mask sent fits within).trans
            (congrArg (fun k => (state.reference 1).augment k route.path) full)
          have hit : ((state.reference 1).search sink source).reached source = true := state.search_exact 1 ▸ reached
          exact sufficient (.step hit route.found route.masked (Eq.mp (congrArg (Exhausted sink source fuel) step) longer))
        have same : fuel+(rounds+1) = fuel+1+rounds := by omega
        exact same ▸ cancelLoop before after (paid+sent) next fuel (rounds+1) room
termination_by fuel

/-- Withdraw the certified loss, preserving the rest of the rerouted flow.
The returned cut and residual are exact and the round bound is independent of capacity magnitudes. -/
def DecreaseCancellation.cancelDeferred (before after : Thunk (List WeightedArc))
    {session : Session n before.get source sink} {edit : DecreaseEdit n before.get after.get}
    (plan : DecreaseCancellation session edit) :
    { next : Session n after.get source sink //
      next.minimum = session.minimum-plan.loss.amount ∧ next.run.augmentations ≤ n^3+1 ∧
        next.run.residual.slotCount = session.run.residual.slotCount } := by
  let state := CancellationState.initial plan
  have enough (trace : Exhausted sink source (n^3+1) (state.reference 1)) : False := by
    have size : (state.reference 1).size = n := (state.reference_size 1).trans state.size
    have count := trace.rounds_le (state.reference_square 1)
      (size.symm ▸ session.sinkBound) (size.symm ▸ session.sourceBound)
    rw [size] at count
    omega
  exact cancelLoop before after 0 state (n^3+1) 0 enough

@[inline] def DecreaseCancellation.cancel (plan : DecreaseCancellation session edit) :
    { next : Session n reduced source sink //
      next.minimum = session.minimum-plan.loss.amount ∧ next.run.augmentations ≤ n^3+1 ∧
        next.run.residual.slotCount = session.run.residual.slotCount } :=
  DecreaseCancellation.cancelDeferred (Thunk.pure base) (Thunk.pure reduced) plan

/-- Test whether one reverse path can carry the entire certified loss. -/
def DecreaseCancellation.tryReverse (plan : DecreaseCancellation session edit) : Option (Session n reduced source sink) := by
  let state := CancellationState.initial plan
  let query := state.search plan.loss.amount
  if reached : query.reached source = true then
    let route := state.route plan.loss.amount query rfl reached
    let next := state.push route plan.loss.amount route.fits (by simp)
    have exactPaid : 0+plan.loss.amount = plan.loss.amount := Nat.zero_add _
    exact some ((exactPaid ▸ next : CancellationState plan plan.loss.amount).finish 1)
  else
    exact none

end CVLab.FiniteCapacityFlow.CutReuse
