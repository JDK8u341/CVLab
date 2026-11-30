import CVLab.CollisionZones
import CVLab.SparsePlanarPerturbation

namespace CVLab.CollisionZones

open PeriodicContact

private def candidateSites (current next : PlanarPatch) : List Point :=
  (planarPatchHalo current).toList ++ next.toList

/-- Every potentially changed cell is within one step of a live cell
    or is explicitly claimed by the next frame. -/
theorem candidateSites_length (current next : PlanarPatch) :
    (candidateSites current next).length ≤ 9*current.size + next.size := by
  simpa [candidateSites,Std.TreeSet.length_toList] using
    Nat.add_le_add_right (planarPatchHalo_size current) next.size

/-- Compare a claimed successor with the actual local rule. The work
    touches a sparse neighborhood of the two finite supports. -/
def stepMismatch (r : Rule) (current next : PlanarPatch) : Option Point :=
  (candidateSites current next).find? fun site =>
    step r current.contains site != next.contains site

theorem stepMismatch_witness {r : Rule} {current next : PlanarPatch} {site : Point}
    (found : stepMismatch r current next = some site) :
    step r current.contains site ≠ next.contains site :=
  bne_iff_ne.mp (List.find?_eq_some_iff_append.mp found).1

theorem stepMismatch_none {r : Rule} (quiet : r false 0 = false) (current next : PlanarPatch) :
    stepMismatch r current next = none ↔ step r current.contains = next.contains := by
  rw [stepMismatch,List.find?_eq_none]
  constructor
  · intro passes
    funext site
    by_cases candidate : site ∈ candidateSites current next
    · exact Classical.byContradiction fun different => passes site candidate (bne_iff_ne.mpr different)
    · have absent : site ∉ planarPatchHalo current ∧ site ∉ next := by
        simpa only [candidateSites,List.mem_append,Std.TreeSet.mem_toList,not_or] using candidate
      have empty : agreeWithin 1 site current.contains emptyConfig := by
        intro p near
        change current.contains p = false
        apply Bool.eq_false_iff.mpr
        exact fun alive => absent.1 (mem_planarPatchHalo.mpr ⟨p,alive,by omega⟩)
      rw [step_local r empty,step_empty r quiet]
      exact (Bool.eq_false_iff.mpr absent.2).symm
  · intro same site _ differs
    exact bne_iff_ne.mp differs (congrFun same site)

private def indexedFrame (replays : List Replay) (age : Nat) : PlanarPatch :=
  Std.TreeSet.ofList (replays.flatMap (fun replay => replay.frame age))

private theorem indexedFrame_exact (replays : List Replay) (age : Nat) :
    (indexedFrame replays age).contains = replayView replays age := by
  rw [replayView_cells]
  funext p
  apply Bool.eq_iff_iff.mpr
  change p ∈ indexedFrame replays age ↔ _
  simp only [indexedFrame,Std.TreeSet.mem_ofList,finitePattern,List.contains_iff_mem]

/-- An actual semantic mismatch at one transition of a proposed replay. -/
def replayMismatch (r : Rule) (replays : List Replay) (age : Nat) : Option Point :=
  stepMismatch r (indexedFrame replays age) (indexedFrame replays (age+1))

theorem replayMismatch_none {r : Rule} (quiet : r false 0 = false) (replays : List Replay) (age : Nat) :
    replayMismatch r replays age = none ↔ step r (replayView replays age) = replayView replays (age+1) := by
  rw [replayMismatch,stepMismatch_none quiet,indexedFrame_exact,indexedFrame_exact]

theorem replayMismatch_witness {r : Rule} {replays : List Replay} {age : Nat} {site : Point}
    (found : replayMismatch r replays age = some site) :
    step r (replayView replays age) site ≠ replayView replays (age+1) site := by
  simpa only [indexedFrame_exact] using stepMismatch_witness found

def firstMismatch (r : Rule) (horizon : Nat) (replays : List Replay) : Option Nat :=
  (List.range horizon).find? fun age => (replayMismatch r replays age).isSome

theorem firstMismatch_spec {r : Rule} (quiet : r false 0 = false) (horizon : Nat) (replays : List Replay) :
    First (fun age => age < horizon ∧ step r (replayView replays age) ≠ replayView replays (age+1))
      (firstMismatch r horizon replays) := by
  have test (age : Nat) :
      (replayMismatch r replays age).isSome = true ↔
        step r (replayView replays age) ≠ replayView replays (age+1) := by
    apply Iff.trans _ (not_congr (replayMismatch_none quiet replays age))
    cases replayMismatch r replays age <;> simp
  cases found : firstMismatch r horizon replays with
  | none =>
    have clear := List.find?_eq_none.mp found
    exact fun age hit => clear age (List.mem_range.mpr hit.1) ((test age).mpr hit.2)
  | some age =>
    have first := List.find?_eq_some_iff_getElem.mp found
    obtain ⟨hit,idx,bound,atAge,earlier⟩ := first
    simp only [List.getElem_range] at atAge earlier
    subst idx
    have inside : age < horizon := by simpa using bound
    refine ⟨⟨inside,(test age).mp hit⟩,fun t early bad => ?_⟩
    have absent := earlier t early
    rw [(test t).mpr bad.2] at absent
    cases absent

private theorem replayThrough {r : Rule} {replays : List Replay} (age : Nat)
    (each : ∀ t < age, step r (replayView replays t) = replayView replays (t+1)) :
    evolve r age (replayView replays 0) = replayView replays age := by
  induction age with
  | zero => rfl
  | succ age ih =>
    rw [evolve,ih (fun t early => each t (by omega)),each age (by omega)]

/-- The first mismatching transition advances an exact prefix to a
    genuinely different state at the following clock. -/
theorem replay_first_difference {r : Rule} (quiet : r false 0 = false)
    {horizon cut : Nat} {replays : List Replay} (found : firstMismatch r horizon replays = some cut) :
    (∀ age ≤ cut, evolve r age (replayView replays 0) = replayView replays age) ∧
    evolve r (cut+1) (replayView replays 0) ≠ replayView replays (cut+1) := by
  have diag := firstMismatch_spec quiet horizon replays
  rw [found] at diag
  have untilCut (age : Nat) (before : age ≤ cut) :
      evolve r age (replayView replays 0) = replayView replays age :=
    replayThrough age fun t early => Classical.byContradiction fun differs =>
      diag.2 t (by omega) ⟨by have := diag.1.1; omega,differs⟩
  refine ⟨untilCut,?_⟩
  rw [evolve,untilCut cut (Nat.le_refl cut)]
  exact diag.1.2

/-- A finite sparse audit is complete for the semantic question of whether
    the proposed union is the actual trajectory at every recorded age. -/
theorem replay_exact_iff {r : Rule} (quiet : r false 0 = false) (horizon : Nat) (replays : List Replay) :
    firstMismatch r horizon replays = none ↔
      ∀ age ≤ horizon, evolve r age (replayView replays 0) = replayView replays age := by
  have diag := firstMismatch_spec quiet horizon replays
  constructor
  · intro done age inside
    rw [done] at diag
    exact replayThrough age fun t early =>
      Classical.byContradiction fun differs => diag t ⟨by omega,differs⟩
  · intro exactTrace
    cases found : firstMismatch r horizon replays with
    | none => rfl
    | some age =>
      rw [found] at diag
      exact ((replay_first_difference quiet found).2
        (exactTrace (age+1) (Nat.succ_le_of_lt diag.1.1))).elim

private def zoneHalo (cells : List Point) : PlanarPatch :=
  planarPatchHalo (Std.TreeSet.ofList cells)

private def footprints : List PlanarPatch → PlanarPatch × PlanarPatch
  | [] => (∅,∅)
  | halo::tail =>
    let rest := footprints tail
    (rest.1.insertMany halo.toList,
      rest.2.insertMany (halo.toList.filter rest.1.contains))

private theorem footprints_seen (halos : List PlanarPatch) (site : Point) :
    site ∈ (footprints halos).1 ↔ ∃ halo ∈ halos, site ∈ halo := by
  induction halos with
  | nil => simp [footprints]
  | cons head tail ih =>
    simp only [footprints,Std.TreeSet.mem_insertMany_list,List.contains_iff_mem,Std.TreeSet.mem_toList,
      ih,List.mem_cons]
    constructor
    · rintro (⟨halo,listed,hit⟩ | hit)
      · exact ⟨halo,Or.inr listed,hit⟩
      · exact ⟨head,Or.inl rfl,hit⟩
    · rintro ⟨halo,rfl | listed,hit⟩
      · exact Or.inr hit
      · exact Or.inl ⟨halo,listed,hit⟩

private theorem footprints_shared (head : PlanarPatch) (tail : List PlanarPatch) (site : Point) :
    site ∈ (footprints (head::tail)).2 ↔
      site ∈ (footprints tail).2 ∨ (site ∈ head ∧ site ∈ (footprints tail).1) := by
  simp only [footprints,Std.TreeSet.mem_insertMany_list,List.contains_iff_mem,List.mem_filter,Std.TreeSet.mem_toList]
  rfl

private theorem footprints_size (halos : List PlanarPatch) :
    (footprints halos).2.size ≤ (halos.map (·.size)).sum := by
  induction halos with
  | nil => simp [footprints]
  | cons head tail ih =>
    let rest := footprints tail
    have bound := Std.TreeSet.size_insertMany_list_le (t := rest.2)
      (l := head.toList.filter rest.1.contains)
    have fit : (head.toList.filter rest.1.contains).length ≤ head.size := by
      rw [← Std.TreeSet.length_toList]
      exact List.length_filter_le _ _
    simp only [List.map_cons,List.sum_cons]
    change (rest.2.insertMany (head.toList.filter rest.1.contains)).size ≤ _
    change rest.2.size ≤ (tail.map (·.size)).sum at ih
    omega

private theorem overlay_blank (frames : List (List Point)) (site : Point)
    (unseen : site ∉ (footprints (frames.map zoneHalo)).1) :
    agreeWithin 1 site (overlay (frames.map finitePattern)) emptyConfig := by
  intro target near
  change overlay (frames.map finitePattern) target = false
  apply Bool.eq_false_iff.mpr
  rintro live
  obtain ⟨_,member,on⟩ := overlay_live.mp live
  obtain ⟨cells,listed,rfl⟩ := List.mem_map.mp member
  apply unseen
  exact (footprints_seen _ _).mpr ⟨zoneHalo cells,List.mem_map.mpr ⟨cells,listed,rfl⟩,
    mem_planarPatchHalo.mpr ⟨target,Std.TreeSet.mem_ofList.mpr on,by omega⟩⟩

private theorem step_or_at_blank {r : Rule} (quiet : r false 0 = false) {left right : Config} {site : Point}
    (oneBlank : agreeWithin 1 site left emptyConfig ∨ agreeWithin 1 site right emptyConfig) :
    step r (configOr left right) site = configOr (step r left) (step r right) site := by
  rcases oneBlank with leftBlank | rightBlank
  · have same : agreeWithin 1 site (configOr left right) right := fun p near => by
      simp [configOr,leftBlank p near,emptyConfig]
    rw [step_local r same]
    simp [configOr,step_local r leftBlank,step_empty r quiet,emptyConfig]
  · have same : agreeWithin 1 site (configOr left right) left := fun p near => by
      simp [configOr,rightBlank p near,emptyConfig]
    rw [step_local r same]
    simp [configOr,step_local r rightBlank,step_empty r quiet,emptyConfig]

private theorem step_outside_shared {r : Rule} (quiet : r false 0 = false) (frames : List (List Point))
    (site : Point) (outside : site ∉ (footprints (frames.map zoneHalo)).2) :
    step r (overlay (frames.map finitePattern)) site =
      overlay (frames.map fun f => step r (finitePattern f)) site := by
  induction frames with
  | nil => exact congrFun (step_empty r quiet) site
  | cons frame tail ih =>
    have clear : site ∉ (footprints (tail.map zoneHalo)).2 ∧
        ¬ (site ∈ zoneHalo frame ∧ site ∈ (footprints (tail.map zoneHalo)).1) := by
      simpa only [List.map_cons,footprints_shared,not_or] using outside
    change step r (configOr (finitePattern frame) (overlay (tail.map finitePattern))) site =
      configOr (step r (finitePattern frame)) (overlay (tail.map fun f => step r (finitePattern f))) site
    suffices blank : agreeWithin 1 site (finitePattern frame) emptyConfig ∨
        agreeWithin 1 site (overlay (tail.map finitePattern)) emptyConfig by
      have next := step_or_at_blank quiet blank
      simpa only [configOr,ih clear.1] using next
    by_cases reads : site ∈ zoneHalo frame
    · exact Or.inr (overlay_blank tail site fun present => clear.2 ⟨reads,present⟩)
    · apply Or.inl
      intro p near
      apply Bool.eq_false_iff.mpr
      exact fun live => reads (mem_planarPatchHalo.mpr
        ⟨p,Std.TreeSet.mem_ofList.mpr live,by omega⟩)

/-- The shared read sites are the overlap of the independently constructed
    stencil halos. A zone is counted at most once at every site. -/
def contactSites (replays : List Replay) (age : Nat) : PlanarPatch :=
  (footprints (replays.map fun replay => zoneHalo (replay.frame age))).2

theorem contactSites_size (replays : List Replay) (age : Nat) :
    (contactSites replays age).size ≤ 9*(replays.map fun replay => (replay.frame age).length).sum := by
  apply Nat.le_trans (footprints_size _)
  induction replays with
  | nil => simp
  | cons head tail ih =>
    have halo := Nat.le_trans (planarPatchHalo_size (Std.TreeSet.ofList (head.frame age)))
      (Nat.mul_le_mul_left 9 Std.TreeSet.size_ofList_le)
    change (zoneHalo (head.frame age)).size ≤ 9*(head.frame age).length at halo
    simp only [List.map_cons,List.sum_cons]
    omega

/-- Once individual transitions have been certified, only shared reads can
    disagree with their combined write. -/
def contactMismatch (r : Rule) (replays : List Replay) (age : Nat) : Option Point :=
  let current := indexedFrame replays age
  let next := indexedFrame replays (age+1)
  (contactSites replays age).toList.find? fun site =>
    step r current.contains site != next.contains site

theorem contactMismatch_witness {r : Rule} {replays : List Replay} {age : Nat} {site : Point}
    (found : contactMismatch r replays age = some site) :
    site ∈ contactSites replays age ∧ step r (replayView replays age) site ≠ replayView replays (age+1) site := by
  refine ⟨Std.TreeSet.mem_toList.mp (List.mem_of_find?_eq_some found),?_⟩
  simpa only [indexedFrame_exact] using bne_iff_ne.mp (List.find?_eq_some_iff_append.mp found).1

theorem contactMismatch_none {r : Rule} (quiet : r false 0 = false) (replays : List Replay) (age : Nat)
    (localSteps : ∀ replay ∈ replays, step r (finitePattern (replay.frame age)) =
      finitePattern (replay.frame (age+1))) :
    contactMismatch r replays age = none ↔ step r (replayView replays age) = replayView replays (age+1) := by
  simp only [contactMismatch,List.find?_eq_none,Std.TreeSet.mem_toList,indexedFrame_exact,bne_iff_ne]
  constructor
  · intro passes
    funext site
    by_cases shared : site ∈ contactSites replays age
    · exact Classical.byContradiction (passes site shared)
    · have act := step_outside_shared quiet (replays.map fun replay => replay.frame age) site (by
        simpa only [contactSites,List.map_map,Function.comp_def] using shared)
      simp only [List.map_map,Function.comp_def] at act
      rw [List.map_congr_left localSteps] at act
      exact act
  · intro same site _ contradict
    exact contradict (congrFun same site)

theorem contactMismatch_eq_none_iff {high : Bool} {horizon : Nat} {replays : List Replay}
    (valid : replays.all (Replay.checked high horizon) = true) (age : Nat) (inside : age < horizon) :
    contactMismatch (PlanarRaster.rasterRule high) replays age = none ↔
      replayMismatch (PlanarRaster.rasterRule high) replays age = none := by
  have quiet : PlanarRaster.rasterRule high false 0 = false := by cases high <;> decide
  rw [replayMismatch_none quiet,contactMismatch_none quiet]
  intro replay mem
  have cert := List.all_eq_true.mp valid replay mem
  have later := Replay.exact cert (age+1) (by omega)
  rw [evolve,Replay.exact cert age (by omega)] at later
  exact later

/-- Check each local row of the transcript and only compare shared
    stencil reads across zones at every claimed transition. -/
def checkContactStage (high : Bool) (horizon : Nat) (replays : List Replay) : Bool :=
  replays.all (Replay.checked high horizon) &&
    (List.range horizon).all (fun age => (contactMismatch (PlanarRaster.rasterRule high) replays age).isNone)

theorem checkContactStage_iff (high : Bool) (horizon : Nat) (replays : List Replay) :
    checkContactStage high horizon replays = true ↔
      replays.all (Replay.checked high horizon) = true ∧
        (∀ age ≤ horizon, evolve (PlanarRaster.rasterRule high) age (replayView replays 0) =
          replayView replays age) := by
  rw [checkContactStage,Bool.and_eq_true_iff]
  refine and_congr_right fun valid => ?_
  have quiet : PlanarRaster.rasterRule high false 0 = false := by cases high <;> decide
  rw [← replay_exact_iff quiet,firstMismatch,List.find?_eq_none]
  simp only [List.all_eq_true,List.mem_range]
  apply forall_congr'
  intro age
  apply forall_congr'
  intro inside
  rw [Option.isNone_iff_eq_none,contactMismatch_eq_none_iff valid age inside]
  cases replayMismatch (PlanarRaster.rasterRule high) replays age <;> simp

theorem splice_contact_stages {high : Bool} {first after : List Replay} {firstHorizon afterHorizon : Nat}
    (early : checkContactStage high firstHorizon first = true)
    (late : checkContactStage high afterHorizon after = true)
    (handoff : checkHandoff first firstHorizon after = true)
    (age : Nat) (inside : age ≤ afterHorizon) :
    evolve (PlanarRaster.rasterRule high) (firstHorizon+age) (replayView first 0) = replayView after age := by
  rw [evolve_add,((checkContactStage_iff ..).mp early).2 firstHorizon (Nat.le_refl _),
    (checkHandoff_exact ..).mp handoff,((checkContactStage_iff ..).mp late).2 age inside]

end CVLab.CollisionZones
