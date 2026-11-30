import CVLab.CollisionZones
import CVLab.ReachableFeedback

namespace CVLab.CollisionZones

variable {n : Nat}

/-- The vertices are whole tracks. Edges come from the geometry of the
    current layer, including possible mixed stencils with three tracks. -/
def contactGraph (frame : Fin n → List Point) : BoundaryMachine (Fin n) (Fin n) Unit :=
  ⟨fun target origin => if mayMix (frame origin) (frame target) then target else origin,fun _ => ()⟩

def Connected (frame : Fin n → List Point) (a b : Fin n) : Prop :=
  (contactGraph frame).ReachFrom [a] b

def component (frame : Fin n → List Point) (root : Fin n) : List (Fin n) :=
  (contactGraph frame).reachableStates [root]

theorem mem_component (frame : Fin n → List Point) (a b : Fin n) :
    b ∈ component frame a ↔ Connected frame a b :=
  (contactGraph frame).mem_reachableStates [a] b

theorem Connected.refl (frame : Fin n → List Point) (i : Fin n) : Connected frame i i :=
  ⟨i,by simp,[],rfl⟩

theorem Connected.trans {frame : Fin n → List Point} {a b c : Fin n}
    (first : Connected frame a b) (second : Connected frame b c) : Connected frame a c := by
  obtain ⟨start,here,path,ends⟩ := first
  obtain ⟨middle,there,finish,done⟩ := second
  have same : middle = b := List.mem_singleton.mp there
  refine ⟨start,here,path++finish,?_⟩
  rw [BoundaryMachine.run_append,ends,← same,done]

theorem Connected.of_edge {frame : Fin n → List Point} {a b : Fin n}
    (edge : mayMix (frame a) (frame b) = true) : Connected frame a b := by
  refine ⟨a,by simp,[b],?_⟩
  change (if mayMix (frame a) (frame b) then b else a) = b
  rw [if_pos edge]

theorem Connected.symm {frame : Fin n → List Point} {a b : Fin n}
    (path : Connected frame a b) : Connected frame b a := by
  apply (contactGraph frame).reachFrom_invariant [a] (fun i => Connected frame i a) _ _ path
  · intro i here
    rw [List.mem_singleton.mp here]
    exact Connected.refl frame a
  · intro i route j
    change Connected frame (if mayMix (frame i) (frame j) then j else i) a
    split
    · rename_i edge
      have reverse : mayMix (frame j) (frame i) = true := by rwa [mayMix_symm (frame j) (frame i)]
      exact (Connected.of_edge reverse).trans route
    · exact route

private def groupUnseen (frame : Fin n → List Point) (seen : List (Fin n)) :
    List (Fin n) → List (List (Fin n))
  | [] => []
  | v::tail =>
    if v ∈ seen then groupUnseen frame seen tail
    else
      let found := component frame v
      found :: groupUnseen frame (found++seen) tail

/-- Visit each connected component once. The least unvisited vertex
    becomes its root. -/
def components (frame : Fin n → List Point) : List (List (Fin n)) :=
  groupUnseen frame [] (List.finRange n)

private theorem group_root {frame : Fin n → List Point} (seen todo : List (Fin n)) {group : List (Fin n)}
    (listed : group ∈ groupUnseen frame seen todo) :
    ∃ root, root ∈ todo ∧ root ∉ seen ∧ group = component frame root := by
  induction todo generalizing seen with
  | nil => cases listed
  | cons v tail ih =>
    by_cases known : v ∈ seen
    · rw [groupUnseen,if_pos known] at listed
      obtain ⟨root,there,fresh,same⟩ := ih seen listed
      exact ⟨root,List.mem_cons_of_mem _ there,fresh,same⟩
    · rw [groupUnseen,if_neg known,List.mem_cons] at listed
      rcases listed with rfl | later
      · exact ⟨v,List.mem_cons_self,known,rfl⟩
      · obtain ⟨root,there,fresh,same⟩ := ih (component frame v++seen) later
        exact ⟨root,List.mem_cons_of_mem _ there,fun h => fresh (List.mem_append.mpr (Or.inr h)),same⟩

private theorem group_covers {frame : Fin n → List Point} (seen todo : List (Fin n)) (i : Fin n)
    (listed : i ∈ todo) (missing : i ∉ seen) : i ∈ (groupUnseen frame seen todo).flatten := by
  induction todo generalizing seen with
  | nil => cases listed
  | cons v tail ih =>
    by_cases known : v ∈ seen
    · rw [groupUnseen,if_pos known]
      rcases List.mem_cons.mp listed with rfl | later
      · exact (missing known).elim
      · exact ih seen later missing
    · rw [groupUnseen,if_neg known,List.flatten_cons,List.mem_append]
      by_cases own : i ∈ component frame v
      · exact Or.inl own
      · apply Or.inr
        apply ih (component frame v++seen)
        · rcases List.mem_cons.mp listed with rfl | later
          · exact (own ((mem_component _ _ _).mpr (Connected.refl frame _))).elim
          · exact later
        · exact fun present => (List.mem_append.mp present).elim own missing

theorem components_cover (frame : Fin n → List Point) (i : Fin n) :
    i ∈ (components frame).flatten :=
  group_covers [] _ i (mem_finRange i) (by simp)

theorem components_are_components (frame : Fin n → List Point) {group : List (Fin n)}
    (listed : group ∈ components frame) : ∃ root, group = component frame root := by
  obtain ⟨root,_,_,same⟩ := group_root [] (List.finRange n) listed
  exact ⟨root,same⟩

private theorem groups_disjoint (frame : Fin n → List Point) (seen todo : List (Fin n)) :
    (groupUnseen frame seen todo).Pairwise (fun a b => ∀ i ∈ a, i ∉ b) := by
  induction todo generalizing seen with
  | nil => exact .nil
  | cons v tail ih =>
    by_cases known : v ∈ seen
    · rw [groupUnseen,if_pos known]
      exact ih seen
    · rw [groupUnseen,if_neg known,List.pairwise_cons]
      refine ⟨?_,ih (component frame v++seen)⟩
      intro next member i inFirst inSecond
      obtain ⟨root,_,fresh,same⟩ := group_root (component frame v++seen) tail member
      rw [same] at inSecond
      have path := ((mem_component _ _ _).mp inFirst).trans ((mem_component _ _ _).mp inSecond).symm
      exact fresh (List.mem_append.mpr (Or.inl ((mem_component _ _ _).mpr path)))

theorem components_partition (frame : Fin n → List Point) :
    (components frame).flatten.Nodup ∧ ∀ i, i ∈ (components frame).flatten := by
  have distinct : (components frame).flatten.Nodup := by
    have disjoint := groups_disjoint frame [] (List.finRange n)
    change (components frame).Pairwise _ at disjoint
    have blocks : ∀ group ∈ components frame, group.Nodup := by
      intro group listed
      obtain ⟨root,rfl⟩ := components_are_components frame listed
      exact (contactGraph frame).reachableStates_distinct [root]
    generalize eq : components frame = groups at disjoint blocks ⊢
    clear eq
    induction groups with
    | nil => exact .nil
    | cons group tail ih =>
      obtain ⟨first,rest⟩ := List.pairwise_cons.mp disjoint
      rw [List.flatten_cons]
      change List.Pairwise (· ≠ ·) (group ++ tail.flatten)
      rw [List.pairwise_append]
      refine ⟨blocks _ List.mem_cons_self,ih rest (fun g h => blocks g (List.mem_cons_of_mem _ h)),?_⟩
      intro i inGroup j inTail equal
      subst j
      obtain ⟨other,there,hit⟩ := List.mem_flatten.mp inTail
      exact first other there i inGroup hit
  exact ⟨distinct,components_cover frame⟩

/-- The computed components are the finest possible partition satisfying
    the geometric cut condition. Any admissible labeling must be constant
    on each connected component, independently of the trace after the cut. -/
theorem grouping_iff {Label : Type} (frame : Fin n → List Point) (label : Fin n → Label) :
    (∀ a b, label a ≠ label b → mayMix (frame a) (frame b) = false) ↔
    (∀ a b, Connected frame a b → label a = label b) := by
  constructor
  · intro disjoint a b path
    apply (contactGraph frame).reachFrom_invariant [a] (fun i => label a = label i) _ _ path
    · intro i member
      rw [List.mem_singleton.mp member]
    · intro i labeled j
      change label a = label (if mayMix (frame i) (frame j) then j else i)
      split
      · rename_i hit
        apply labeled.trans
        exact Classical.byContradiction fun different => Bool.noConfusion (hit.symm.trans (disjoint i j different))
      · exact labeled
  · intro same a b different
    apply Bool.eq_false_iff.mpr
    intro hit
    exact different (same a b (Connected.of_edge hit))

def trackComponents (period clock : Nat) (tracks : List PlacedTrack) : List (List (Fin tracks.length)) :=
  components fun i => tracks[i.val].frame period clock

theorem components_isolated (frame : Fin n → List Point) :
    ((components frame).map fun group => finitePattern (group.flatMap frame)).Pairwise OppositeCorners := by
  rw [List.pairwise_map]
  have disjoint := groups_disjoint frame [] (List.finRange n)
  change (components frame).Pairwise _ at disjoint
  apply List.Pairwise.imp_of_mem _ disjoint
  intro a b groupA groupB separate
  apply (clear_iff _ _).mp
  apply Bool.eq_false_iff.mpr
  intro mixed
  obtain ⟨site,atA,target,atB,unsafePair⟩ := (mayMix_iff _ _).mp mixed
  obtain ⟨i,inA,present⟩ := List.mem_flatMap.mp atA
  obtain ⟨j,inB,hit⟩ := List.mem_flatMap.mp atB
  obtain ⟨rootA,sameA⟩ := components_are_components frame groupA
  obtain ⟨rootB,sameB⟩ := components_are_components frame groupB
  have parent : Connected frame rootA i := by rw [sameA] at inA; exact (mem_component _ _ _).mp inA
  have fromB : Connected frame rootB j := by rw [sameB] at inB; exact (mem_component _ _ _).mp inB
  have edge : Connected frame i j := Connected.of_edge ((mayMix_iff _ _).mpr ⟨site,present,target,hit,unsafePair⟩)
  have inBoth : i ∈ b := by rw [sameB]; exact (mem_component _ _ _).mpr (fromB.trans edge.symm)
  exact separate i inA inBoth

theorem components_view (frame : Fin n → List Point) :
    finitePattern ((List.finRange n).flatMap frame) =
      overlay ((components frame).map fun group => finitePattern (group.flatMap frame)) := by
  funext p
  apply Bool.eq_iff_iff.mpr
  rw [overlay_live]
  constructor
  · intro live
    obtain ⟨i,_,hasCell⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp live)
    obtain ⟨group,listed,inGroup⟩ := List.mem_flatten.mp (components_cover frame i)
    exact ⟨_,List.mem_map.mpr ⟨group,listed,rfl⟩,
      List.contains_iff_mem.mpr (List.mem_flatMap.mpr ⟨i,inGroup,hasCell⟩)⟩
  · rintro ⟨_,member,live⟩
    obtain ⟨group,_,rfl⟩ := List.mem_map.mp member
    obtain ⟨i,_,present⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp live)
    exact List.contains_iff_mem.mpr (List.mem_flatMap.mpr ⟨i,mem_finRange i,present⟩)

theorem computed_cut {high : Bool} {period clock : Nat} {tracks : List PlacedTrack}
    (valid : ∀ track ∈ tracks, track.checked high period = true) (positive : 0 < period)
    (event : contactClock period tracks = some clock) :
    evolve (PlanarRaster.rasterRule high) clock (placedSeed tracks) =
      overlay ((trackComponents period clock tracks).map fun group =>
        finitePattern (group.flatMap fun i => tracks[i.val].frame period clock)) := by
  rw [placed_cut valid positive (clock := clock) (fun limit hit => by
    rw [event,Option.some.injEq] at hit
    omega)]
  have same : finitePattern (tracks.flatMap (PlacedTrack.frame period clock)) =
      finitePattern ((List.finRange tracks.length).flatMap fun i => tracks[i.val].frame period clock) := by
    funext p
    apply Bool.eq_iff_iff.mpr
    simp only [finitePattern,List.contains_iff_mem,List.mem_flatMap]
    constructor
    · rintro ⟨track,member,present⟩
      obtain ⟨i,inside,rfl⟩ := List.mem_iff_getElem.mp member
      exact ⟨⟨i,inside⟩,mem_finRange _,present⟩
    · rintro ⟨i,_,present⟩
      exact ⟨tracks[i.val],List.getElem_mem i.isLt,present⟩
  rw [same,components_view]
  rfl

end CVLab.CollisionZones
