import CVLab.PlanarTemporalCut

namespace CVLab

private def west : Point := (0,0)
private def east : Point := (1,0)

/-- The two input cells can vary independently; every other cell is fixed
    by the chosen background. -/
def adjacentInputs (guards : Config) (a b : Bool) : Config :=
  fun point => if point = west then a else if point = east then b else guards point

private theorem west_count (guards : Config) (a b : Bool) :
    neighborCount (adjacentInputs guards a b) west =
      neighborCount (adjacentInputs guards false false) west + b.toNat := by
  simp only [neighborCount,← List.countP_eq_length_filter,moore,List.countP_cons,List.countP_nil]
  simp [adjacentInputs,west,east,add]
  cases b <;> simp <;> omega

private def threeSwapGuards : Config := fun p =>
  [(0,-1),(1,-1),(0,1)].contains p

/-- Adjacent cells can exchange signals in one tick, with both polarities
    reversed. The same three fixed live neighbors work for both rules. -/
theorem adjacentSignedSwap (rule : Rule) (supported : rule = life ∨ rule = highLife) (a b : Bool) :
    step rule (adjacentInputs threeSwapGuards a b) (0,0) = !b ∧
      step rule (adjacentInputs threeSwapGuards a b) (1,0) = !a := by
  rcases supported with rfl | rfl <;> cases a <;> cases b <;> decide +kernel

private theorem noCopyAcrossCenter (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (count : Nat) (bound : count < 8) :
    ¬ ∀ center incoming : Bool, rule center (count + incoming.toNat) = incoming := by
  have finite : ∀ count : Fin 8, ¬ ∀ center incoming : Bool, rule center (count.val + incoming.toNat) = incoming := by
    rcases supported with rfl | rfl <;> decide +kernel
  exact finite ⟨count,bound⟩

/-- At an adjacent occupied input location, no fixed guards can copy the
    other input in one tick while ignoring the current input. -/
theorem adjacentPositiveSwapImpossible (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (guards : Config) : ¬ ∀ a b, step rule (adjacentInputs guards a b) (0,0) = b := by
  intro copies
  have cap := neighborCount_bound (adjacentInputs guards false true) west
  rw [west_count] at cap
  have bound : neighborCount (adjacentInputs guards false false) west < 8 := by
    change neighborCount (adjacentInputs guards false false) west + 1 < 9 at cap
    omega
  apply noCopyAcrossCenter rule supported _ bound
  intro a b
  have atWest := copies a b
  change rule (adjacentInputs guards a b west) (neighborCount (adjacentInputs guards a b) west) = b at atWest
  rw [west_count] at atWest
  simpa [adjacentInputs] using atWest

/-- Ten initial live guards. Only the adjacent input bits vary. -/
def guardedSwapSeed (a b : Bool) : Config := adjacentInputs (fun p =>
  [(-3,-2),(-2,0),(-1,-2),(0,-1),(0,1),(1,-1),(2,-2),(3,-1),(3,0),(4,-1)].contains p) a b

/-- The exchange at the two occupied locations is the signed relay in
    the middle of the two-step gadget. -/
theorem guardedSwap_midpoint (rule : Rule) (supported : rule = life ∨ rule = highLife) (a b : Bool) :
    step rule (guardedSwapSeed a b) (0,0) = !b ∧ step rule (guardedSwapSeed a b) (1,0) = !a := by
  rcases supported with rfl | rfl <;> cases a <;> cases b <;> decide +kernel

/-- Once the first update fixes the other cells, both exits negate the
    corresponding relay cell even if the two relay values are changed
    independently. The exits read the actual intermediate cells. -/
theorem guardedSwap_relay (rule : Rule) (supported : rule = life ∨ rule = highLife) (a b left right : Bool) :
    let edited := adjacentInputs (step rule (guardedSwapSeed a b)) left right
    step rule edited (-1,0) = !left ∧ step rule edited (2,0) = !right := by
  rcases supported with rfl | rfl <;> cases a <;> cases b <;> cases left <;> cases right <;> decide +kernel

private theorem adjacentInputs_unchanged (seed : Config) : adjacentInputs seed (seed west) (seed east) = seed := by
  funext point
  unfold adjacentInputs
  split
  · rename_i atWest
    rw [atWest]
  · split
    · rename_i atEast
      rw [atEast]
    · rfl

/-- The whole plane evolves for both ticks. No intermediate guard is
    imposed as an extra constraint. -/
theorem guardedSwap_twoTicks (rule : Rule) (supported : rule = life ∨ rule = highLife) (a b : Bool) :
    evolve rule 2 (guardedSwapSeed a b) (-1,0) = b ∧ evolve rule 2 (guardedSwapSeed a b) (2,0) = a := by
  let first := step rule (guardedSwapSeed a b)
  have routed := guardedSwap_relay rule supported a b (first west) (first east)
  change step rule (adjacentInputs first (first west) (first east)) (-1,0) = !(first west) ∧
    step rule (adjacentInputs first (first west) (first east)) (2,0) = !(first east) at routed
  rw [adjacentInputs_unchanged] at routed
  have middle := guardedSwap_midpoint rule supported a b
  change first west = !b ∧ first east = !a at middle
  simpa only [middle.1,middle.2,Bool.not_not] using routed

/-- The only spatial restrictions on the initial configuration are the
    union of the two radius-two exit cones. The input pair is independent
    of the exterior, and each input pair admits a completion. -/
theorem guardedSwap_boundary_iff (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b westOut eastOut : Bool) :
    (∃ input : Config, agreeWithin 2 (-1,0) input (guardedSwapSeed a b) ∧
      agreeWithin 2 (2,0) input (guardedSwapSeed a b) ∧
      evolve rule 2 input (-1,0) = westOut ∧ evolve rule 2 input (2,0) = eastOut) ↔
      westOut = b ∧ eastOut = a := by
  have swaps := guardedSwap_twoTicks rule supported a b
  constructor
  · rintro ⟨input,onWest,onEast,readsWest,readsEast⟩
    exact ⟨readsWest.symm.trans ((evolve_local rule 2 onWest).trans swaps.1),
      readsEast.symm.trans ((evolve_local rule 2 onEast).trans swaps.2)⟩
  · rintro ⟨left,right⟩
    exact ⟨guardedSwapSeed a b,fun _ _ => rfl,fun _ _ => rfl,
      swaps.1.trans left.symm,swaps.2.trans right.symm⟩

private def addedGuard (seed : Config) : Config :=
  fun point => (point == (-4,-2)) || seed point

/-- One extra live cell outside the original footprint produces the same
    two exit bits at time two but a different left readout at time three. -/
theorem guardedSwap_twoBitCutInsufficient (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    ∃ initial altered : Config,
      agreeWithin 2 (-1,0) initial (guardedSwapSeed false false) ∧
      agreeWithin 2 (2,0) initial (guardedSwapSeed false false) ∧
      agreeWithin 2 (-1,0) altered (guardedSwapSeed false false) ∧
      agreeWithin 2 (2,0) altered (guardedSwapSeed false false) ∧
      evolve rule 2 initial (-1,0) = evolve rule 2 altered (-1,0) ∧
      evolve rule 2 initial (2,0) = evolve rule 2 altered (2,0) ∧
      evolve rule 3 initial (-1,0) ≠ evolve rule 3 altered (-1,0) := by
  let seed := guardedSwapSeed false false
  have agreesWest : agreeWithin 2 (-1,0) (addedGuard seed) seed := by
    intro point near
    have different : point ≠ (-4,-2) := by rintro rfl; omega
    simp [addedGuard,different]
  have agreesEast : agreeWithin 2 (2,0) (addedGuard seed) seed := by
    intro point near
    have different : point ≠ (-4,-2) := by rintro rfl; omega
    simp [addedGuard,different]
  refine ⟨seed,addedGuard seed,fun _ _ => rfl,fun _ _ => rfl,agreesWest,agreesEast,
    (evolve_local rule 2 agreesWest).symm,(evolve_local rule 2 agreesEast).symm,?_⟩
  change (evolve rule 3 seed (-1,0)) ≠ evolve rule 3 (addedGuard seed) (-1,0)
  rcases supported with rfl | rfl <;> decide +kernel

theorem guardedSwap_noUniversalTwoBitCut (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    ¬ SufficientCut rule [(1,(-1,0))] (fun point => point = (-1,0) ∨ point = (2,0)) := by
  rintro sufficient
  obtain ⟨initial,altered,_,_,_,_,sameWest,sameEast,different⟩ := guardedSwap_twoBitCutInsufficient rule supported
  have agrees : ∀ point, point = ((-1,0) : Point) ∨ point = (2,0) →
      evolve rule 2 initial point = evolve rule 2 altered point := by
    rintro _ (rfl | rfl)
    · exact sameWest
    · exact sameEast
  have suffix := sufficient (evolve rule 2 initial) (evolve rule 2 altered) agrees (1,(-1,0)) List.mem_cons_self
  simpa only [← evolve_add] using different suffix

structure GuardedSwapSlot where
  origin : Point
  leftInput : Bool
  rightInput : Bool

namespace GuardedSwapSlot

def leftExit (slot : GuardedSwapSlot) : Point := add slot.origin (-1,0)

def rightExit (slot : GuardedSwapSlot) : Point := add slot.origin (2,0)

def Footprint (slot : GuardedSwapSlot) (site : Point) : Prop :=
  within 2 slot.leftExit site ∨ within 2 slot.rightExit site

theorem footprint_iff (slot : GuardedSwapSlot) (site : Point) :
    slot.Footprint site ↔ slot.origin.1-3 ≤ site.1 ∧ site.1 ≤ slot.origin.1+4 ∧
      slot.origin.2-2 ≤ site.2 ∧ site.2 ≤ slot.origin.2+2 := by
  unfold Footprint leftExit rightExit
  simp only [add,Prod.fst,Prod.snd]
  omega

def initialValue (slot : GuardedSwapSlot) : Config :=
  shift slot.origin (guardedSwapSeed slot.leftInput slot.rightInput)

def Fits (slot : GuardedSwapSlot) (input : Config) : Prop :=
  ∀ site, slot.Footprint site → input site = slot.initialValue site

theorem readExits (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (slot : GuardedSwapSlot) (input : Config) (fits : slot.Fits input) :
    evolve rule 2 input slot.leftExit = slot.rightInput ∧ evolve rule 2 input slot.rightExit = slot.leftInput := by
  have outcome := guardedSwap_twoTicks rule supported slot.leftInput slot.rightInput
  have calcLeft := evolve_local rule 2 (p := slot.leftExit) (fun site near => fits site (Or.inl near))
  have calcRight := evolve_local rule 2 (p := slot.rightExit) (fun site near => fits site (Or.inr near))
  have translated (site : Point) :
      evolve rule 2 slot.initialValue (add slot.origin site) =
        evolve rule 2 (guardedSwapSeed slot.leftInput slot.rightInput) site := by
    have restore : sub (add slot.origin site) slot.origin = site := by
      cases site
      simp [sub,add]
      omega
    simp only [initialValue,evolve_shift,shift,restore]
  exact ⟨calcLeft.trans ((translated _).trans outcome.1),calcRight.trans ((translated _).trans outcome.2)⟩

def Compatible {Slot : Type} (spec : Slot → GuardedSwapSlot) : Prop :=
  ∀ left right : Slot, ∀ site, (spec left).Footprint site → (spec right).Footprint site →
    (spec left).initialValue site = (spec right).initialValue site

/-- Simultaneous translated copies require exactly the overlap equations
    on the initial local footprints. The time-two outputs then follow
    from whole-plane dynamics for every common completion. -/
theorem parallel_iff (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {Slot : Type} (spec : Slot → GuardedSwapSlot) (out : Slot → Bool × Bool) :
    (∃ input : Config, ∀ i, (spec i).Fits input ∧
      evolve rule 2 input (spec i).leftExit = (out i).1 ∧
      evolve rule 2 input (spec i).rightExit = (out i).2) ↔
      Compatible spec ∧ ∀ i, out i = ((spec i).rightInput,(spec i).leftInput) := by
  classical
  constructor
  · rintro ⟨input,all⟩
    refine ⟨?_,?_⟩
    · intro i j site first second
      exact ((all i).1 site first).symm.trans ((all j).1 site second)
    · intro i
      have exits := readExits rule supported (spec i) input (all i).1
      exact Prod.ext ((all i).2.1.symm.trans exits.1) ((all i).2.2.symm.trans exits.2)
  · rintro ⟨agree,wanted⟩
    let input : Config := fun site =>
      if accessed : ∃ i, (spec i).Footprint site then
        (spec (Classical.choose accessed)).initialValue site else false
    refine ⟨input,?_⟩
    intro i
    have fits : (spec i).Fits input := by
      intro site inSlot
      have visited : ∃ j, (spec j).Footprint site := ⟨i,inSlot⟩
      simp only [input,dif_pos visited]
      exact agree _ i site (Classical.choose_spec visited) inSlot
    exact ⟨fits,wanted i ▸ readExits rule supported (spec i) input fits⟩

end GuardedSwapSlot

def staggeredSwap (inputs : Int → Bool × Bool) (i : Int) : GuardedSwapSlot :=
  ⟨(7*i,i),(inputs i).1,(inputs i).2⟩

private theorem crossingOverlap (a b c d : Bool) (row : Fin 4) :
    guardedSwapSeed a b (4,(row.val : Int)-1) = guardedSwapSeed c d (-3,(row.val : Int)-2) := by
  have finite : ∀ (a b c d : Bool) (row : Fin 4),
      guardedSwapSeed a b (4,(row.val : Int)-1) = guardedSwapSeed c d (-3,(row.val : Int)-2) := by
    decide +kernel
  exact finite a b c d row

/-- Neighboring slots overlap in one column of four prescribed cells.
    The column agrees for every pair of inputs, even though one cell
    in it is live. All other slot pairs have disjoint footprints. -/
theorem staggeredSwap_compatible (inputs : Int → Bool × Bool) :
    GuardedSwapSlot.Compatible (staggeredSwap inputs) := by
  have increasing (i j : Int) (site : Point) (order : i < j)
      (fromI : (staggeredSwap inputs i).Footprint site) (fromJ : (staggeredSwap inputs j).Footprint site) :
      (staggeredSwap inputs i).initialValue site = (staggeredSwap inputs j).initialValue site := by
    have nearI := ((staggeredSwap inputs i).footprint_iff site).mp fromI
    have nearJ := ((staggeredSwap inputs j).footprint_iff site).mp fromJ
    simp only [staggeredSwap,Prod.fst,Prod.snd] at nearI nearJ
    have next : j = i+1 := by omega
    have x : site.1 = 7*i+4 := by omega
    have low : 0 ≤ site.2-i+1 := by omega
    let row : Fin 4 := ⟨(site.2-i+1).toNat,by omega⟩
    have height : (row.val : Int) = site.2-i+1 := by
      change ((site.2-i+1).toNat : Int) = _
      omega
    have before : sub site (7*i,i) = (4,(row.val : Int)-1) := by
      apply Prod.ext <;> simp only [sub,Prod.fst,Prod.snd] <;> omega
    have after : sub site (7*j,j) = (-3,(row.val : Int)-2) := by
      apply Prod.ext <;> simp only [sub,Prod.fst,Prod.snd] <;> omega
    change guardedSwapSeed (inputs i).1 (inputs i).2 (sub site (7*i,i)) =
      guardedSwapSeed (inputs j).1 (inputs j).2 (sub site (7*j,j))
    rw [before,after]
    exact crossingOverlap _ _ _ _ row
  intro i j site fromI fromJ
  rcases Int.lt_trichotomy i j with left | same | right
  · exact increasing i j site left fromI fromJ
  · rw [same]
  · exact (increasing j i site right fromJ fromI).symm

theorem staggeredSwap_exists (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (inputs : Int → Bool × Bool) :
    ∃ input : Config, ∀ i, (staggeredSwap inputs i).Fits input ∧
      evolve rule 2 input (staggeredSwap inputs i).leftExit = (inputs i).2 ∧
      evolve rule 2 input (staggeredSwap inputs i).rightExit = (inputs i).1 :=
  (GuardedSwapSlot.parallel_iff rule supported (staggeredSwap inputs)
    (fun i => ((inputs i).2,(inputs i).1))).mpr ⟨staggeredSwap_compatible inputs,fun _ => rfl⟩

end CVLab
