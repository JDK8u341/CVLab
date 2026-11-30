import CVLab.StencilPolynomial

namespace CVLab.StencilCompletion

def quietSquare : List TimedRequest := [(0,((-1,-1),0))]
def afterBirth : List TimedRequest := [(1,((0,0),1))]

private def seedCells : List Point := [(-2,-2),(0,-2),(-2,0)]

private theorem sharedCorner (site : Point) :
    site ∈ SharedCut quietSquare afterBirth ↔ within 1 ((-1,-1) : Point) site := by
  simp only [mem_sharedCut,initialSites_spec,quietSquare,afterBirth,List.mem_singleton]
  constructor
  · rintro ⟨⟨_,rfl,h⟩,_⟩
    exact h
  · intro near
    refine ⟨⟨_,rfl,near⟩,⟨_,rfl,?_⟩⟩
    change within 1 ((-1,-1) : Point) site at near
    change within 2 ((0,0) : Point) site
    omega

theorem sharedCorner_size : (SharedCut quietSquare afterBirth).length = 9 := by decide +kernel

private theorem readsZero (high : Bool) (state : Config) (center : Point)
    (zero : representative high (readMask center state) = 0) (i : Fin 9) :
    state (add center offsets[i]) = false := by
  have fit : Fits high [(center,0)] state := fun r mem => by
    rw [List.mem_singleton.mp mem]
    exact zero
  apply fit.forced_at (center,0) (by simp) i false
  exact (by decide +kernel : ∀ (high : Bool) (i : Fin 9), requiredBit high 0 i = some false) high i

private theorem afterChoice (high : Bool) {state : Config} (fits : FitsTimed high afterBirth state) :
    step (rule high) state (-1,-1) = true := by
  have holds := fits (1,((0,0),1)) (by simp [afterBirth])
  change representative high (readMask (0,0) (step (rule high) state)) = 1 at holds
  have lit : Fits high [((0,0),1)] (step (rule high) state) := fun r mem => by
    rw [List.mem_singleton.mp mem]
    exact holds
  exact lit.forced_at ((0,0),1) (by simp) 0 true (by cases high <;> decide)

private theorem quietChoice (high : Bool) {state : Config} (fits : FitsTimed high quietSquare state) :
    ∀ i : Fin 9, state (add (-1,-1) offsets[i]) = false := by
  have holds := fits (0,((-1,-1),0)) (by simp [quietSquare])
  exact readsZero high state (-1,-1) holds

private theorem quietNeighborhood (state : Config)
    (dead : ∀ i : Fin 9, state (add (-1,-1) offsets[i]) = false) :
    readMask (-1,-1) state = 0 := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases bound : i < 9
  · rw [readMask_bit _ _ ⟨i,bound⟩,dead]
    exact (Nat.zero_testBit i).symm
  · rw [mask_bit_outside _ (by omega : 9 ≤ i),mask_bit_outside _ (by omega : 9 ≤ i)]

/-- Each time slice can be realized separately, yet the demanded birth
    reads a neighborhood at the initial time that the first slice clears. -/
theorem slices_incompatible (high : Bool) :
    (∃ a, FitsTimed high quietSquare a) ∧
    (∃ b, FitsTimed high afterBirth b) ∧
    ¬ (∃ seed, FitsTimed high (quietSquare++afterBirth) seed) := by
  refine ⟨⟨finitePattern [],?_⟩,⟨finitePattern seedCells,?_⟩,?_⟩
  · intro query mem
    rw [List.mem_singleton.mp mem]
    cases high <;> decide +kernel
  · intro query mem
    rw [List.mem_singleton.mp mem]
    cases high <;> decide +kernel
  · rintro ⟨s,agree⟩
    have quiet := quietChoice high (fun r mem => agree r (List.mem_append_left _ mem))
    have wanted := afterChoice high (fun r mem => agree r (List.mem_append_right _ mem))
    have next := update_readMask high (-1,-1) s
    rw [quietNeighborhood s quiet] at next
    change update high 0 = step (rule high) s (-1,-1) at next
    have updateDead : update high 0 = false := by cases high <;> decide
    rw [updateDead,wanted] at next
    cases next

def testSquare (index : Fin 25) : Point :=
  ((index.val % 5 : Nat) - (2 : Int),(index.val / 5 : Nat) - (2 : Int))

private theorem testSquare_covers (p : Point) (near : within 2 (0,0) p) :
    ∃ i : Fin 25, testSquare i = p := by
  let x := (p.1+2).toNat
  let y := (p.2+2).toNat
  have xValue : (x : Int) = p.1+2 := Int.toNat_of_nonneg (by omega)
  have yValue : (y : Int) = p.2+2 := Int.toNat_of_nonneg (by omega)
  have width : x < 5 := by omega
  have height : y < 5 := by omega
  refine ⟨⟨5*y+x,by omega⟩,?_⟩
  apply Prod.ext <;> simp only [testSquare,Prod.fst,Prod.snd] <;> omega

/-- One seed per input coordinate. The corresponding bit is then
    toggled, so all the other input coordinates are held fixed. -/
def sensitivityWitness (index : Fin 25) : Nat :=
  (#v[6,5,3,7,133,7,7,7,7,133,7,7,7,7,133,97,97,97,193,4225,3073,3073,3073,6145,20483] :
    Vector Nat 25)[index]

private def witnessState (index : Fin 25) : Config :=
  finitePattern (((List.finRange 25).filter fun i => (sensitivityWitness index).testBit i.val).map testSquare)

private def editedState (index : Fin 25) : Config :=
  fun site => if site = testSquare index then !(witnessState index site) else witnessState index site

private def targetCode (high : Bool) (seed : Config) : Mask :=
  representative high (readMask (0,0) (step (rule high) seed))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
private theorem witness_checked (high : Bool) (index : Fin 25) :
    (targetCode high (witnessState index) = 1) ≠ (targetCode high (editedState index) = 1) :=
  (by decide +kernel : ∀ (high : Bool) (index : Fin 25),
    (targetCode high (witnessState index) = 1) ≠ (targetCode high (editedState index) = 1)) high index

private theorem target_iff (high : Bool) (seed : Config) :
    FitsTimed high afterBirth seed ↔ targetCode high seed = 1 := by
  constructor
  · intro fits
    exact fits (1,((0,0),1)) (by simp [afterBirth])
  · intro matchesTarget q mem
    rw [List.mem_singleton.mp mem]
    exact matchesTarget

def ExactProjection (high : Bool) (requests : List TimedRequest) (retained : Point → Prop) : Prop :=
  ∀ a b : Config, (∀ site, retained site → a site = b site) →
    (FitsTimed high requests a ↔ FitsTimed high requests b)

/-- For this label after one real update, the full 5-by-5 preimage
    square is the minimal coordinate projection, for both rules. -/
theorem birthProjection_exact (high : Bool) (retained : Point → Prop) :
    ExactProjection high afterBirth retained ↔ ∀ site, within 2 (0,0) site → retained site := by
  constructor
  · intro exactCut site near
    obtain ⟨i,atSite⟩ := testSquare_covers site near
    rw [← atSite]
    apply Classical.byContradiction
    intro omitted
    have agree (p : Point) (kept : retained p) : witnessState i p = editedState i p := by
      have different : p ≠ testSquare i := fun same => omitted (same ▸ kept)
      simp [editedState,different]
    have eq := exactCut _ _ agree
    rw [target_iff,target_iff] at eq
    exact witness_checked high i (propext eq)
  · intro all a b agree
    apply fitsTimed_congr
    intro site mem
    apply agree site
    apply all
    obtain ⟨q,listed,near⟩ := (initialSites_spec afterBirth site).mp mem
    rwa [List.mem_singleton.mp listed] at near

theorem birthProjection_size : (initialSites afterBirth).size = 25 := by decide +kernel

theorem birth_sparse_checker (high : Bool) :
    evaluateTimedSparse high afterBirth (finitePattern seedCells) = true := by
  apply (evaluateTimedSparse_exact ..).mpr
  intro q mem
  rw [List.mem_singleton.mp mem]
  cases high <;> decide +kernel

end CVLab.StencilCompletion
