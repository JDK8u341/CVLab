import CVLab.FiniteCapacityFlow

namespace CVLab.FiniteCapacityFlow

open FiniteReachability (Graph Walk distance distance_le_size distance_root distance_has_walk distance_edge)

variable {n : Nat}

private def graphOn (net : Network) : Graph n := fun i j => decide (0 < net.capacity i.val j.val)

private def steps (net : Network) (root : Fin n) (path : List Arc) : Prop :=
  ∀ i j : Fin n, (i.val,j.val) ∈ path →
    distance (graphOn net) root j = distance (graphOn net) root i+1

private theorem search_tight {net : Network} (size : net.size = n) (root target : Fin n)
    {path : List Arc} (seen : (net.search root.val target.val).reached target.val = true)
    (found : (net.search root.val target.val).path root.val target.val = some path) :
    steps net root path := by
  subst n
  obtain ⟨arcs,computed,walk⟩ := net.search_path_witness root.isLt target.isLt seen
  have same := Option.some.inj (found.symm.trans computed)
  have labelsEq : (net.search root.val target.val).labels =
      FiniteReachability.search net.positiveGraph root target.val := by
    simp [Network.search,root.isLt]
  rw [labelsEq] at walk
  have tree := (FiniteReachability.search_spec net.positiveGraph root target.val).1
  intro i j used
  rw [same] at used
  obtain ⟨arc,listed,matchArc⟩ := List.mem_map.mp used
  have first : arc.1 = i := Fin.ext (congrArg Prod.fst matchArc)
  have second : arc.2 = j := Fin.ext (congrArg Prod.snd matchArc)
  have onPath : (i,j) ∈ arcs := by
    have eq : arc = (i,j) := Prod.ext first second
    exact eq ▸ listed
  obtain ⟨seenI,seenJ⟩ := tree.step_seen walk onPath
  have near := (walk.edges (i,j) onPath).2
  change (FiniteReachability.search net.positiveGraph root target.val).level i + 1 =
    (FiniteReachability.search net.positiveGraph root target.val).level j at near
  rw [FiniteReachability.search_level_eq_distance _ _ _ seenI,
    FiniteReachability.search_level_eq_distance _ _ _ seenJ] at near
  exact near.symm

private theorem step_capacity {net : Network} (square : net.Square) {path : List Arc}
    (good : AugmentingPath net path) (amount : Nat) (i j : Nat) :
    (net.augment amount path).capacity i j =
      if (i,j) ∈ path then net.capacity i j - amount
      else if (j,i) ∈ path then net.capacity i j + amount else net.capacity i j :=
  Network.augment_capacity square amount
    (fun arc used => Network.capacity_bounds square (good.positive arc used)) good.distinct good.noReverse (i,j)

/-- A positive arc in the new network was present before, or was created by a reversed path arc. -/
private theorem after_edge {net : Network} (square : net.Square) {path : List Arc}
    (good : AugmentingPath net path) (amount i j : Nat) (new : 0 < (net.augment amount path).capacity i j) :
    0 < net.capacity i j ∨ (j,i) ∈ path := by
  by_cases live : 0 < net.capacity i j
  · exact .inl live
  · by_cases back : (j,i) ∈ path
    · exact .inr back
    · have zero : net.capacity i j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt live)
      by_cases first : (i,j) ∈ path
      · simp [step_capacity square good,zero,first] at new
      · simp [step_capacity square good,zero,first,back] at new

private theorem augment_distance_monotone (root : Fin n) {net : Network} (square : net.Square)
    {path : List Arc} (good : AugmentingPath net path) (amount : Nat) (tight : steps net root path) (j : Fin n) :
    distance (graphOn net) root j ≤ distance (graphOn (net.augment amount path)) root j := by
  let after := graphOn (n := n) (net.augment amount path)
  by_cases finite : distance after root j < n
  · obtain ⟨walk,valid,length⟩ := distance_has_walk after finite
    have increases (i j : Fin n) (step : after i j = true) :
        distance (graphOn net) root j ≤ distance (graphOn net) root i+1 := by
      rcases after_edge square good amount i.val j.val (of_decide_eq_true step) with old | reversed
      · exact distance_edge _ root (decide_eq_true old)
      · have equality := tight j i reversed
        omega
    have near := valid.score_le (distance (graphOn net) root) increases
    rwa [distance_root,Nat.zero_add,length] at near
  · exact Nat.le_trans (distance_le_size _ _ _) (Nat.le_of_not_lt finite)

/-- Reserve one unit of progress for a positive edge lying on a shortest path from the source.
The unit is released when the edge is saturated. -/
private def edgeRank (net : Network) (root i j : Fin n) : Nat :=
  let d := distance (graphOn net) root
  if 0 < net.capacity i.val j.val ∧ d j = d i+1 then d j-1 else d j

private theorem edgeRank_le (net : Network) (root i j : Fin n) : edgeRank net root i j ≤ n := by
  unfold edgeRank
  dsimp only
  split
  · exact Nat.le_trans (Nat.sub_le _ _) (distance_le_size _ _ _)
  · exact distance_le_size _ _ _

private theorem edgeRank_mono (root : Fin n) {net : Network} (square : net.Square) {path : List Arc}
    (good : AugmentingPath net path) (amount : Nat) (tight : steps net root path) (i j : Fin n) :
    edgeRank net root i j ≤ edgeRank (net.augment amount path) root i j := by
  let old := distance (graphOn net) root
  let new := distance (graphOn (net.augment amount path)) root
  have moreI : old i ≤ new i := augment_distance_monotone root square good amount tight i
  have moreJ : old j ≤ new j := augment_distance_monotone root square good amount tight j
  change (if _ ∧ old j = old i+1 then old j-1 else old j) ≤ (if _ ∧ new j = new i+1 then new j-1 else new j)
  split
  · split <;> omega
  · rename_i notTight
    split
    · rename_i becameTight
      obtain ⟨live,newEq⟩ := becameTight
      by_cases same : old j = new j
      · exfalso
        -- With fixed target distance, an old edge cannot become tight.
        -- An edge newly opened by reversing a tight edge points back towards the source.
        rcases after_edge square good amount i.val j.val live with previous | back
        · have near : old j ≤ old i+1 := distance_edge (graphOn net) root (decide_eq_true previous)
          exact notTight ⟨previous,by omega⟩
        · have backward : old i = old j+1 := tight j i back
          omega
      · omega
    · exact moreJ

private theorem edgeRank_saturated (root : Fin n) {net : Network} (square : net.Square) {path : List Arc}
    (good : AugmentingPath net path) (tight : steps net root path) (i j : Fin n)
    (used : (i.val,j.val) ∈ path) (minimal : net.bottleneck path = net.capacity i.val j.val) :
    edgeRank net root i j < edgeRank (net.augment (net.bottleneck path) path) root i j := by
  let amount := net.bottleneck path
  have before : 0 < net.capacity i.val j.val := good.positive (i.val,j.val) used
  have reaches := tight i j used
  have after : (net.augment amount path).capacity i.val j.val = 0 := by
    rw [step_capacity square good,if_pos used,show amount = net.capacity i.val j.val from minimal,Nat.sub_self]
  have monotone := augment_distance_monotone root square good amount tight j
  unfold edgeRank
  change distance (graphOn net) root j ≤ distance (graphOn (net.augment (net.bottleneck path) path)) root j at monotone
  change (if _ ∧ _ then _ else _) < (if 0 < (net.augment amount path).capacity i.val j.val ∧ _ then _ else _)
  rw [if_pos ⟨before,reaches⟩,if_neg (by simp [after])]
  change distance (graphOn net) root j = distance (graphOn net) root i+1 at reaches
  omega

private def sumRank (f : Fin n → Nat) : Nat := ((List.finRange n).map f).sum

private theorem sumList_le (f g : Fin n → Nat) (le : ∀ i, f i ≤ g i) (xs : List (Fin n)) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i rest ih => exact Nat.add_le_add (le i) ih

private theorem sumRank_le (f g : Fin n → Nat) (le : ∀ i, f i ≤ g i) : sumRank f ≤ sumRank g :=
  sumList_le f g le _

private theorem sumRank_lt (f g : Fin n → Nat) (le : ∀ i, f i ≤ g i) (i : Fin n) (lt : f i < g i) :
    sumRank f < sumRank g := by
  have included : i ∈ List.finRange n := by simp [List.finRange,List.mem_ofFn]
  have strict (xs : List (Fin n)) (used : i ∈ xs) : (xs.map f).sum < (xs.map g).sum := by
    induction xs with
    | nil => contradiction
    | cons a rest ih =>
      rcases List.mem_cons.mp used with rfl | inner
      · exact Nat.add_lt_add_of_lt_of_le lt (sumList_le f g le rest)
      · exact Nat.add_lt_add_of_le_of_lt (le a) (ih inner)
  exact strict _ included

private theorem sumRank_const (value : Nat) : sumRank (fun _ : Fin n => value) = n*value := by
  have counts (xs : List (Fin n)) : (xs.map (fun _ => value)).sum = xs.length*value := by
    induction xs with
    | nil => simp
    | cons i rest ih => simp [ih,Nat.add_mul,Nat.add_comm]
  simpa only [sumRank,List.length_finRange] using counts (List.finRange n)

private def potential (net : Network) (root : Fin n) : Nat :=
  sumRank (fun i => sumRank (edgeRank net root i))

private theorem potential_le (net : Network) (root : Fin n) : potential net root ≤ n^3 := by
  have row (i : Fin n) : sumRank (edgeRank net root i) ≤ n*n := by
    have localBound := sumRank_le _ _ (edgeRank_le net root i)
    rwa [sumRank_const] at localBound
  have all := sumRank_le _ _ row
  rw [sumRank_const] at all
  simpa [potential,Nat.pow_succ,Nat.mul_assoc] using all

private theorem potential_step (root : Fin n) {net : Network} (size : net.size = n) (square : net.Square)
    {path : List Arc} (good : AugmentingPath net path) (tight : steps net root path) :
    potential net root < potential (net.augment (net.bottleneck path) path) root := by
  obtain ⟨arc,used,least⟩ := net.bottleneck_attained path good.nonempty
  obtain ⟨first,second⟩ := Network.capacity_bounds square (good.positive arc used)
  let i : Fin n := ⟨arc.1,size ▸ first⟩
  let j : Fin n := ⟨arc.2,size ▸ second⟩
  let after := net.augment (net.bottleneck path) path
  have progress (a b : Fin n) : edgeRank net root a b ≤ edgeRank after root a b :=
    edgeRank_mono root square good (net.bottleneck path) tight a b
  have strict : edgeRank net root i j < edgeRank after root i j :=
    edgeRank_saturated root square good tight i j (by simpa [i,j]) least
  exact sumRank_lt _ _ (fun a => sumRank_le _ _ (progress a)) i (sumRank_lt _ _ (progress i) j strict)

private theorem exhausted_bound {source sink fuel : Nat} {net : Network}
    (rounds : Exhausted source sink fuel net) {n : Nat} (size : net.size = n)
    (square : net.Square) (root target : Fin n) (atSource : root.val = source) (atSink : target.val = sink) :
    potential net root + fuel ≤ n^3 := by
  induction rounds with
  | zero net => exact potential_le net root
  | @step fuel net path hit computed good longer ih =>
    have seen : (net.search root.val target.val).reached target.val = true := by simpa [atSource,atSink] using hit
    have found : (net.search root.val target.val).path root.val target.val = some path := by
      simpa [atSource,atSink] using computed
    let after := net.augment (net.bottleneck path) path
    have grows := potential_step root size square good (search_tight size root target seen found)
    have remaining := ih ((net.size_augment _ _).trans size) (Network.square_augment square _ _)
    change potential after root + fuel ≤ n^3 at remaining
    change potential net root < potential after root at grows
    omega

/-- Every series of the actual FIFO augmentations has a bound independent of capacity values. -/
theorem Exhausted.rounds_le {source sink fuel : Nat} {net : Network} (rounds : Exhausted source sink fuel net)
    (square : net.Square) (sourceBound : source < net.size) (sinkBound : sink < net.size) :
    fuel ≤ net.size^3 := by
  have bound := exhausted_bound rounds rfl square ⟨source,sourceBound⟩ ⟨sink,sinkBound⟩ rfl rfl
  omega

/-- The bound of the executable solver suffices for every square integer capacity network. -/
theorem Network.saturate_total {net : Network} (square : net.Square) {source sink : Nat}
    (sourceBound : source < net.size) (sinkBound : sink < net.size) (distinct : source ≠ sink) :
    ∃ result, net.saturate source sink = some result := by
  cases outcome : net.saturate source sink with
  | some result => exact ⟨result,rfl⟩
  | none =>
    have runs := (net.saturate_none sourceBound sinkBound distinct).mp outcome
    have impossible := runs.rounds_le square sourceBound sinkBound
    omega

end CVLab.FiniteCapacityFlow
