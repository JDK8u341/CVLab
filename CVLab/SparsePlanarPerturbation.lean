import CVLab.PlanarTemporalCut
import CVLab.DiagonalEaterGrid

namespace CVLab

abbrev PlanarPatch := Std.TreeSet Point

/-- Toggle a finite set of physical cells of any, possibly infinite, background. -/
def applyPlanarPatch (background : Config) (patch : PlanarPatch) : Config :=
  fun site => Bool.xor (background site) (patch.contains site)

def planarPatchHalo (patch : PlanarPatch) : PlanarPatch :=
  Std.TreeSet.ofList (patch.toList.flatMap fun site => coneSquare site 1)

theorem mem_planarPatchHalo {patch : PlanarPatch} {site : Point} :
    site ∈ planarPatchHalo patch ↔ ∃ changed ∈ patch, within 1 changed site := by
  simp [planarPatchHalo,Std.TreeSet.mem_ofList,List.contains_iff_mem,List.mem_flatMap,
    Std.TreeSet.mem_toList,mem_coneSquare]

theorem planarPatchHalo_size (patch : PlanarPatch) : (planarPatchHalo patch).size ≤ 9*patch.size := by
  unfold planarPatchHalo
  refine Nat.le_trans Std.TreeSet.size_ofList_le ?_
  simp [List.length_flatMap,length_coneSquare,List.map_const',Std.TreeSet.length_toList,Nat.mul_comm]

/-- Compare against a supplied next background on the exact geometric halo
    of the finite perturbation. No other point needs a local update. -/
@[nospecialize] def advancePlanarPatch (rule : Rule) (background next : Config) (patch : PlanarPatch) : PlanarPatch :=
  Std.TreeSet.ofList ((planarPatchHalo patch).toList.filter fun site =>
    Bool.xor (step rule (applyPlanarPatch background patch) site) (next site))

theorem mem_advancePlanarPatch {rule : Rule} {background next : Config} {patch : PlanarPatch} {site : Point} :
    site ∈ advancePlanarPatch rule background next patch ↔
      site ∈ planarPatchHalo patch ∧ step rule (applyPlanarPatch background patch) site ≠ next site := by
  have differs : ∀ a b : Bool, Bool.xor a b = true ↔ a ≠ b := by decide
  simp [advancePlanarPatch,Std.TreeSet.mem_ofList,List.contains_iff_mem,List.mem_filter,Std.TreeSet.mem_toList,differs]

/-- The candidate halo has at most nine sites per input difference, and
    the actual difference is never larger. -/
theorem advancePlanarPatch_size (rule : Rule) (background next : Config) (patch : PlanarPatch) :
    (advancePlanarPatch rule background next patch).size ≤ (planarPatchHalo patch).size := by
  unfold advancePlanarPatch
  apply Nat.le_trans Std.TreeSet.size_ofList_le
  rw [← Std.TreeSet.length_toList]
  exact List.length_filter_le _ _

theorem advancePlanarPatch_outside (rule : Rule) (background : Config) (patch : PlanarPatch) (site : Point)
    (outside : site ∉ planarPatchHalo patch) :
    step rule (applyPlanarPatch background patch) site = step rule background site := by
  apply step_local rule
  intro point near
  have absent : point ∉ patch := fun active => outside (mem_planarPatchHalo.mpr ⟨point,active,by omega⟩)
  have no : patch.contains point = false := Bool.eq_false_iff.mpr (fun present => absent present)
  simp [applyPlanarPatch,no]

/-- The difference pass reconstructs the actual whole-plane successor. -/
theorem advancePlanarPatch_exact (rule : Rule) (background next : Config) (patch : PlanarPatch)
    (valid : next = step rule background) :
    applyPlanarPatch next (advancePlanarPatch rule background next patch) = step rule (applyPlanarPatch background patch) := by
  funext site
  apply Bool.eq_iff_iff.mpr
  have parity : ∀ a b c : Bool, (b = true ↔ c ≠ a) → (Bool.xor a b = true ↔ c = true) := by decide
  unfold applyPlanarPatch
  apply parity
  change site ∈ advancePlanarPatch rule background next patch ↔ _
  rw [mem_advancePlanarPatch]
  constructor
  · exact And.right
  · intro different
    refine ⟨?_,different⟩
    by_cases inside : site ∈ planarPatchHalo patch
    · exact inside
    · exact False.elim (different ((advancePlanarPatch_outside rule background patch site inside).trans (congrFun valid site).symm))

theorem applyPlanarPatch_empty (background : Config) (patch : PlanarPatch) (empty : patch.isEmpty = true) :
    applyPlanarPatch background patch = background := by
  funext site
  have no : patch.contains site = false := Bool.eq_false_iff.mpr
    (fun present => Std.TreeSet.isEmpty_iff_forall_not_mem.mp empty site present)
  simp [applyPlanarPatch,no]

/-- Run only the finite correction. An empty correction can skip the
    remaining time, since an exact background will not regenerate it. -/
@[nospecialize] def runPlanarPatch (rule : Rule) (background : Trace) : Nat → Nat → PlanarPatch → PlanarPatch
  | 0, _, patch => patch
  | steps+1, start, patch =>
    if patch.isEmpty then patch else
      runPlanarPatch rule background steps (start+1)
        (advancePlanarPatch rule (layer background start) (layer background (start+1)) patch)

theorem runPlanarPatch_empty (rule : Rule) (background : Trace) (steps start : Nat) (patch : PlanarPatch)
    (empty : patch.isEmpty = true) : runPlanarPatch rule background steps start patch = patch := by
  cases steps <;> simp [runPlanarPatch,empty]

theorem runPlanarPatch_add (rule : Rule) (background : Trace) (first next start : Nat) (patch : PlanarPatch) :
    runPlanarPatch rule background (first+next) start patch =
      runPlanarPatch rule background next (start+first)
        (runPlanarPatch rule background first start patch) := by
  induction first generalizing start patch with
  | zero => simp [runPlanarPatch]
  | succ first ih =>
    by_cases empty : patch.isEmpty = true
    · rw [runPlanarPatch_empty _ _ _ _ _ empty,runPlanarPatch_empty _ _ _ _ _ empty,
        runPlanarPatch_empty _ _ _ _ _ empty]
    · rw [Nat.succ_add,runPlanarPatch,runPlanarPatch]
      simp only [empty,Bool.false_eq_true,if_false]
      rw [ih]
      rw [show start+1+first = start+(first+1) by omega]

private theorem background_evolves (rule : Rule) (background : Trace)
    (valid : ∀ t, layer background (t+1) = step rule (layer background t)) (steps start : Nat) :
    evolve rule steps (layer background start) = layer background (start+steps) := by
  induction steps with
  | zero => rfl
  | succ time ih => rw [evolve,ih,← valid]; rfl

theorem runPlanarPatch_exact (rule : Rule) (background : Trace)
    (valid : ∀ t, layer background (t+1) = step rule (layer background t)) (steps start : Nat) (patch : PlanarPatch) :
    evolve rule steps (applyPlanarPatch (layer background start) patch) =
      applyPlanarPatch (layer background (start+steps)) (runPlanarPatch rule background steps start patch) := by
  induction steps generalizing start patch with
  | zero => rfl
  | succ steps ih =>
    rw [runPlanarPatch]
    split
    · rename_i empty
      rw [applyPlanarPatch_empty _ _ empty,applyPlanarPatch_empty _ _ empty,background_evolves rule background valid]
    · have slice : start+(steps+1) = (start+1)+steps := by omega
      have causal := evolve_add rule 1 steps (applyPlanarPatch (layer background start) patch)
      rw [show 1+steps = steps+1 by omega] at causal
      rw [causal,slice,← ih (start+1),advancePlanarPatch_exact rule _ _ _ (valid start)]
      rfl

/-- At any later time the exact correction remains inside the union of
    the initial disturbance's forward light cones. -/
theorem runPlanarPatch_support (rule : Rule) (background : Trace) (steps start : Nat) (patch : PlanarPatch)
    (site : Point) (changed : site ∈ runPlanarPatch rule background steps start patch) :
    ∃ source ∈ patch, within steps source site := by
  induction steps generalizing start patch site with
  | zero => exact ⟨site,changed,by omega⟩
  | succ steps ih =>
    rw [runPlanarPatch] at changed
    split at changed
    · rename_i none
      exact False.elim (Std.TreeSet.isEmpty_iff_forall_not_mem.mp none site changed)
    · obtain ⟨mid,active,near⟩ := ih _ _ _ changed
      obtain ⟨source,old,reach⟩ := mem_planarPatchHalo.mp (mem_advancePlanarPatch.mp active).1
      exact ⟨source,old,by omega⟩

theorem runPlanarPatch_size (rule : Rule) (background : Trace) (steps start : Nat) (patch : PlanarPatch) :
    (runPlanarPatch rule background steps start patch).size ≤ patch.size*(2*steps+1)^2 := by
  let reached := runPlanarPatch rule background steps start patch
  let potential := patch.toList.flatMap (fun site => coneSquare site steps)
  have bound : potential.length = patch.size*(2*steps+1)^2 := by
    simp [potential,List.length_flatMap,length_coneSquare,List.map_const',Std.TreeSet.length_toList]
  rw [← bound,← Std.TreeSet.length_toList]
  apply nodup_length_of_subset
  · exact (Std.TreeSet.distinct_toList (t := reached)).imp
      (fun different same => different (Std.compare_eq_iff_eq.mpr same))
  · intro site member
    obtain ⟨source,active,near⟩ := runPlanarPatch_support rule background steps start patch site
      (Std.TreeSet.mem_toList.mp member)
    exact List.mem_flatMap.mpr ⟨source,Std.TreeSet.mem_toList.mpr active,mem_coneSquare.mpr near⟩

/-- Supports more than twice the time horizon apart can be evaluated
    independently, even in an interacting background. -/
theorem evolvePlanarPatches_separated (rule : Rule) (steps : Nat) (initial : Config)
    (first second : PlanarPatch)
    (separated : ∀ left ∈ first, ∀ right ∈ second, ¬ within (2*steps) left right) :
    evolve rule steps (applyPlanarPatch (applyPlanarPatch initial first) second) =
      fieldXor (evolve rule steps initial)
        (fieldXor (evolve rule steps (applyPlanarPatch initial first)) (evolve rule steps (applyPlanarPatch initial second))) := by
  classical
  funext center
  unfold fieldXor
  have clear (patch : PlanarPatch) (absent : ¬ ∃ site ∈ patch, within steps center site) (state : Config) :
      evolve rule steps (applyPlanarPatch state patch) center = evolve rule steps state center := by
    apply evolve_local rule steps
    intro site visible
    have dead : patch.contains site = false := Bool.eq_false_iff.mpr (fun live => absent ⟨site,live,visible⟩)
    simp [applyPlanarPatch,dead]
  have combine : applyPlanarPatch (applyPlanarPatch initial first) second =
      applyPlanarPatch (applyPlanarPatch initial second) first := by
    funext site
    unfold applyPlanarPatch
    rw [Bool.xor_assoc, Bool.xor_comm (first.contains site), ← Bool.xor_assoc]
  by_cases seesFirst : ∃ p ∈ first, within steps center p
  · obtain ⟨one,firstCell,nearFirst⟩ := seesFirst
    have seesSecond : ¬ ∃ p ∈ second, within steps center p := by
      rintro ⟨two,secondCell,nearSecond⟩
      exact separated one firstCell two secondCell (by omega)
    rw [clear second seesSecond,clear second seesSecond]
    have law : ∀ a b : Bool, a = Bool.xor b (Bool.xor a b) := by decide
    exact law _ _
  · rw [combine,clear first seesFirst,clear first seesFirst]
    simp

theorem runPlanarPatches_separated (rule : Rule) (background : Trace)
    (valid : ∀ t, layer background (t+1) = step rule (layer background t)) (steps start : Nat)
    (first second : PlanarPatch)
    (separated : ∀ left ∈ first, ∀ right ∈ second, ¬ within (2*steps) left right) :
    evolve rule steps (applyPlanarPatch (applyPlanarPatch (layer background start) first) second) =
      applyPlanarPatch (applyPlanarPatch (layer background (start+steps))
        (runPlanarPatch rule background steps start first)) (runPlanarPatch rule background steps start second) := by
  rw [evolvePlanarPatches_separated rule steps _ first second separated,
    background_evolves rule background valid,runPlanarPatch_exact rule background valid _ _ first,
    runPlanarPatch_exact rule background valid _ _ second]
  funext site
  unfold fieldXor applyPlanarPatch
  exact (by decide : ∀ a b c : Bool, Bool.xor a (Bool.xor (Bool.xor a b) (Bool.xor a c)) =
    Bool.xor (Bool.xor a b) c) _ _ _

/-- A valid background needs only its time-layer cells within radius two
    of a changed site. The next baseline cells can be derived there. -/
def patchReadLayer (patch : PlanarPatch) : PlanarPatch :=
  Std.TreeSet.ofList (patch.toList.flatMap fun site => coneSquare site 2)

theorem mem_patchReadLayer {patch : PlanarPatch} {site : Point} :
    site ∈ patchReadLayer patch ↔ ∃ changed ∈ patch, within 2 changed site := by
  simp [patchReadLayer,Std.TreeSet.mem_ofList,List.contains_iff_mem,List.mem_flatMap,
    Std.TreeSet.mem_toList,mem_coneSquare]

theorem patchReadLayer_size (patch : PlanarPatch) : (patchReadLayer patch).size ≤ 25*patch.size := by
  unfold patchReadLayer
  refine Nat.le_trans Std.TreeSet.size_ofList_le ?_
  simp [List.length_flatMap,length_coneSquare,List.map_const',Std.TreeSet.length_toList,Nat.mul_comm]

theorem advancePlanarPatch_reuse (rule : Rule) (first second : Config) (patch : PlanarPatch)
    (agrees : ∀ site ∈ patchReadLayer patch, first site = second site) :
    advancePlanarPatch rule first (step rule first) patch =
      advancePlanarPatch rule second (step rule second) patch := by
  unfold advancePlanarPatch
  congr 1
  apply List.filter_congr
  intro site member
  obtain ⟨center,changed,near⟩ := mem_planarPatchHalo.mp (Std.TreeSet.mem_toList.mp member)
  have around : agreeWithin 1 site first second := by
    intro point close
    exact agrees point (mem_patchReadLayer.mpr ⟨center,changed,by omega⟩)
  have patched : agreeWithin 1 site (applyPlanarPatch first patch) (applyPlanarPatch second patch) := by
    intro point close
    simp only [applyPlanarPatch,around point close]
  rw [step_local rule around,step_local rule patched]

/-- The read interface of a checked execution. Each physical site is
    retained only once per layer, and a vanished correction stops reading. -/
@[nospecialize] def planarPatchReadTrace (rule : Rule) (background : Trace) :
    Nat → Nat → PlanarPatch → List SpacetimeSite
  | 0, _, _ => []
  | steps+1, start, patch =>
    if patch.isEmpty then [] else
      ((patchReadLayer patch).toList.map fun point => (start,point)) ++
        planarPatchReadTrace rule background steps (start+1)
          (advancePlanarPatch rule (layer background start) (layer background (start+1)) patch)

/-- The entire correction is reusable when two valid backgrounds agree
    on the finite interface of one checked execution. -/
theorem runPlanarPatch_reuse (rule : Rule) (first second : Trace)
    (firstValid : ∀ t, layer first (t+1) = step rule (layer first t))
    (secondValid : ∀ t, layer second (t+1) = step rule (layer second t))
    (steps start : Nat) (patch : PlanarPatch)
    (agrees : ∀ site ∈ planarPatchReadTrace rule first steps start patch, first site = second site) :
    runPlanarPatch rule first steps start patch = runPlanarPatch rule second steps start patch := by
  induction steps generalizing start patch with
  | zero => rfl
  | succ steps ih =>
    rw [runPlanarPatch,runPlanarPatch]
    cases vacant : patch.isEmpty with
    | true => simp [vacant]
    | false =>
      rw [planarPatchReadTrace] at agrees
      simp only [vacant,Bool.false_eq_true,if_false] at agrees ⊢
      let advance := advancePlanarPatch rule (layer first start) (layer first (start+1)) patch
      have input : ∀ point ∈ patchReadLayer patch, layer first start point = layer second start point := by
        intro point needed
        exact agrees (start,point) (List.mem_append_left _
          (List.mem_map.mpr ⟨point,Std.TreeSet.mem_toList.mpr needed,rfl⟩))
      have sameAdvance : advance = advancePlanarPatch rule (layer second start) (layer second (start+1)) patch := by
        dsimp only [advance]
        rw [firstValid start,secondValid start]
        exact advancePlanarPatch_reuse rule _ _ patch input
      rw [← sameAdvance]
      exact ih (start+1) advance (fun site needed => agrees site (List.mem_append_right _ needed))

namespace DiagonalEaterGrid

/-- The previously certified algebraic background, queried without replay. -/
def fastTrace (grid : DiagonalEaterGrid) : Trace :=
  fun site => grid.decode (site.1/4) ⟨site.1%4,Nat.mod_lt _ (by decide)⟩ site.2

theorem fastTrace_layer (rule : Rule) (supported : rule = life ∨ rule = highLife) (grid : DiagonalEaterGrid) (time : Nat) :
    layer grid.fastTrace time = evolve rule time (grid.decode 0 0) :=
  (grid.atTime rule supported time).symm

theorem fastTrace_valid (rule : Rule) (supported : rule = life ∨ rule = highLife) (grid : DiagonalEaterGrid) (time : Nat) :
    layer grid.fastTrace (time+1) = step rule (layer grid.fastTrace time) := by
  exact (grid.fastTrace_layer rule supported (time+1)).trans
    (congrArg (step rule) (grid.fastTrace_layer rule supported time).symm)

/-- Exact evolution of any finite perturbation of the absorbing array. -/
theorem evolvePerturbed (rule : Rule) (supported : rule = life ∨ rule = highLife) (grid : DiagonalEaterGrid)
    (steps : Nat) (patch : PlanarPatch) :
    evolve rule steps (applyPlanarPatch (grid.decode 0 0) patch) =
      applyPlanarPatch (layer grid.fastTrace steps) (runPlanarPatch rule grid.fastTrace steps 0 patch) := by
  have exactness := runPlanarPatch_exact rule grid.fastTrace (grid.fastTrace_valid rule supported) steps 0 patch
  simpa only [Nat.zero_add,grid.fastTrace_layer rule supported 0] using exactness

end DiagonalEaterGrid

end CVLab
