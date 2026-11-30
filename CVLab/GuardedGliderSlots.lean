import CVLab.GuardedGliderOutput

namespace CVLab.GuardedGliderOutput

def transverseCoord (p : Point) : Int := p.1-p.2

def InBand (bound : Int) (input : Config) : Prop :=
  ∀ p, input p = true → -bound ≤ transverseCoord p ∧ transverseCoord p ≤ bound

private theorem band_local (rule : Rule) (quiet : rule false 0 = false) (input : Config)
    (bound : Int) (inside : InBand bound input) (time : Nat) : InBand (bound+2*(time : Int)) (evolve rule time input) := by
  intro site alive
  have zero : ∀ t, evolve rule t emptyConfig = emptyConfig := by
    intro t
    induction t with
    | zero => rfl
    | succ _ prev => rw [evolve,prev,step_empty rule quiet]
  apply Classical.byContradiction
  intro out
  have halo : agreeWithin time site input emptyConfig := by
    intro p near
    apply Bool.eq_false_iff.mpr
    intro present
    have h := inside p present
    change -bound ≤ transverseCoord p ∧ transverseCoord p ≤ bound at h
    unfold transverseCoord at out h
    apply out
    constructor <;> omega
  have impossible := evolve_local rule time halo
  rw [zero,alive] at impossible
  contradiction

private def checkedBand (sixBirth : Bool) (input : Fin 8) : Bool :=
  let plan := certificate sixBirth input
  (plan.cut ≤ 41) &&
    (indexedSeed input).all (fun p => decide (-16 ≤ transverseCoord p ∧ transverseCoord p ≤ 16)) &&
    plan.pieces.all (fun item => (item.piece.drift.1 == item.piece.drift.2) &&
      (List.range 4).all (fun phase => (item.phaseCells phase).all fun p =>
        decide (-100 ≤ transverseCoord p ∧ transverseCoord p ≤ 100)))

private theorem band_data (sixBirth : Bool) (input : Fin 8) : checkedBand sixBirth input = true := by
  have report : ∀ (flag : Bool) (mask : Fin 8), checkedBand flag mask = true := by decide +kernel
  exact report sixBirth input

private theorem band_indexed (sixBirth : Bool) (input : Fin 8) (time : Nat) :
    InBand 100 (evolve (PlanarRaster.rasterRule sixBirth) time (finitePattern (indexedSeed input))) := by
  let plan := certificate sixBirth input
  have h := band_data sixBirth input
  simp only [checkedBand,Bool.and_eq_true_iff,List.all_eq_true,decide_eq_true_eq,beq_iff_eq,List.mem_range] at h
  intro site active
  by_cases early : time < plan.cut
  · have initial : InBand 16 (finitePattern (indexedSeed input)) := fun p live =>
      h.1.2 p (List.contains_iff_mem.mp live)
    have quiet : PlanarRaster.rasterRule sixBirth false 0 = false := by cases sixBirth <;> decide
    have inside := band_local (PlanarRaster.rasterRule sixBirth) quiet _ 16 initial time site active
    have beforeCut : plan.cut ≤ 41 := h.1.1
    exact ⟨by omega,by omega⟩
  · let cycles := (time-plan.cut)/4
    let phase := (time-plan.cut)%4
    have duration : time = plan.cut+(plan.period*cycles+phase) := by
      change time = plan.cut+ (4*((time-plan.cut)/4)+(time-plan.cut)%4)
      omega
    have phaseBound : phase < plan.period := by change (time-plan.cut)%4 < 4; omega
    rw [duration,MovingCutCertificate.evolve_checked_cells (checkedCertificate sixBirth input) cycles phase phaseBound] at active
    obtain ⟨item,member,here⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp active)
    obtain ⟨p,fromPart,rfl⟩ := List.mem_map.mp here
    have ⟨same,limited⟩ := h.2 item member
    have bound := limited phase phaseBound p fromPart
    simp only [transverseCoord,PeriodicPiece.view,PeriodicPiece.displacement,add,Prod.fst,Prod.snd,same] at bound ⊢
    omega

/-- The whole evolution stays in a fixed transverse strip, including the
    transient and every stray carrier on every input branch. -/
theorem guardedBand (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b c : Bool) (time : Nat) : InBand 100 (evolve rule time (guardedInitial a b c)) := by
  have lifeBand := band_indexed false (inputIndex a b c) time
  have highBand := band_indexed true (inputIndex a b c) time
  rw [inputIndex_seed] at lifeBand highBand
  rcases supported with rfl | rfl
  · exact lifeBand
  · exact highBand

structure ParallelSlot where
  anchor : Int
  first : Bool
  second : Bool
  third : Bool

namespace ParallelSlot

def initial (slot : ParallelSlot) : Config :=
  shift (slot.anchor,0) (guardedInitial slot.first slot.second slot.third)

def markAt (slot : ParallelSlot) (cycle : Nat) : Point := add (slot.anchor,0) (marker cycle)

def payload (slot : ParallelSlot) : Bool := slot.first && slot.second && slot.third

def readout (slot : ParallelSlot) (cycle : Nat) : Config :=
  fun site => slot.payload && shift (slot.anchor+(cycle : Int),cycle) (finitePattern expectedExit) site

private theorem ownBand (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (slot : ParallelSlot) (time : Nat) (site : Point) (active : evolve rule time slot.initial site = true) :
    slot.anchor-100 ≤ transverseCoord site ∧ transverseCoord site ≤ slot.anchor+100 := by
  simp only [initial,evolve_shift,shift] at active
  have limit := guardedBand rule supported slot.first slot.second slot.third time _ active
  simp only [transverseCoord,sub,Prod.fst,Prod.snd,Int.sub_zero] at limit ⊢
  omega

private theorem shiftedWindow (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (slot : ParallelSlot) (cycle : Nat) (late : 2 ≤ cycle) :
    agreeWithin 1 (slot.markAt cycle) (evolve rule (9+4*cycle) slot.initial) (slot.readout cycle) := by
  intro site near
  have shifted : within 1 (marker cycle) (sub site (slot.anchor,0)) := by
    simp only [markAt,add,sub,Prod.fst,Prod.snd] at near ⊢
    omega
  simp only [initial,evolve_shift,shift,readout,payload]
  have fill := window_forever rule supported slot.first slot.second slot.third cycle late _ shifted
  have origin : sub (sub site (slot.anchor,0)) ((cycle : Int),cycle) = sub site (slot.anchor+(cycle : Int),cycle) := by
    apply Prod.ext <;> simp [sub] <;> omega
  simpa only [shift,origin] using fill

end ParallelSlot

variable {slots : Nat}

def PlacedApart (placed : Fin slots → ParallelSlot) : Prop :=
  ∀ a b, a ≠ b → (placed a).anchor+204 < (placed b).anchor ∨ (placed b).anchor+204 < (placed a).anchor

def parallelInitial (placed : Fin slots → ParallelSlot) : Config := overlay (List.ofFn fun slot => (placed slot).initial)

private theorem superposition (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (placed : Fin slots → ParallelSlot) (spacing : PlacedApart placed) (time : Nat) :
    evolve rule time (parallelInitial placed) =
      overlay (List.ofFn fun slot => evolve rule time (placed slot).initial) := by
  have quiet : rule false 0 = false := by rcases supported with rfl | rfl <;> decide
  induction time with
  | zero => rfl
  | succ time prev =>
    rw [evolve,prev,step_overlay quiet]
    · apply congrArg overlay
      apply List.ext_getElem (by simp)
      intro i hi hj
      simp [evolve]
    · apply List.pairwise_iff_getElem.mpr
      intro i j hi hj ordered first second activeFirst activeSecond close
      let a : Fin slots := ⟨i,by simpa only [List.length_ofFn] using hi⟩
      let b : Fin slots := ⟨j,by simpa only [List.length_ofFn] using hj⟩
      have distinct : a ≠ b := fun eq => Nat.ne_of_lt ordered (congrArg Fin.val eq)
      have distances := spacing a b distinct
      rw [List.getElem_ofFn] at activeFirst activeSecond
      have geomA := (placed a).ownBand rule supported time first activeFirst
      have geomB := (placed b).ownBand rule supported time second activeSecond
      unfold transverseCoord at geomA geomB
      omega

/-- Arbitrarily many placed typed copies can run forever. Every moving
    cut agrees with that slot's own independently chosen optional output. -/
theorem parallelWindow (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (placed : Fin slots → ParallelSlot) (spacing : PlacedApart placed) (cycle : Nat) (late : 2 ≤ cycle) :
    ∀ slot, agreeWithin 1 ((placed slot).markAt cycle)
      (evolve rule (9+4*cycle) (parallelInitial placed)) ((placed slot).readout cycle) := by
  intro slot site close
  rw [superposition rule supported placed spacing]
  have exclusive : overlay (List.ofFn fun i => evolve rule (9+4*cycle) (placed i).initial) site =
      evolve rule (9+4*cycle) (placed slot).initial site := by
    apply Bool.eq_iff_iff.mpr
    rw [overlay_live]
    constructor
    · rintro ⟨_,listed,alive⟩
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp listed
      by_cases same : i = slot
      · simpa only [same] using alive
      · have bounds := (placed i).ownBand rule supported _ site alive
        have apart := spacing i slot same
        simp only [ParallelSlot.markAt,marker,PeriodicPiece.view,PeriodicPiece.displacement,add,Prod.fst,Prod.snd,
          Int.mul_one] at close
        unfold transverseCoord at bounds
        omega
    · intro own
      exact ⟨_,List.mem_ofFn.mpr ⟨slot,rfl⟩,own⟩
  exact exclusive.trans ((placed slot).shiftedWindow rule supported cycle late site close)

theorem parallelRead (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (placed : Fin slots → ParallelSlot) (spacing : PlacedApart placed) (cycle : Nat) (late : 2 ≤ cycle)
    (slot : Fin slots) :
    evolve rule (9+4*cycle) (parallelInitial placed) ((placed slot).markAt cycle) = (placed slot).payload := by
  let point := (placed slot).markAt cycle
  have nearby : within 1 ((placed slot).markAt cycle) point := by dsimp [point]; omega
  have actual := parallelWindow rule supported placed spacing cycle late slot point nearby
  have shiftBack : sub point ((placed slot).anchor+(cycle : Int),cycle) = (1,1) := by
    apply Prod.ext <;>
      simp [point,ParallelSlot.markAt,marker,PeriodicPiece.view,PeriodicPiece.displacement,sub,add] <;> omega
  have shape : finitePattern expectedExit (1,1) = true := by decide +kernel
  simpa only [ParallelSlot.readout,shift,shiftBack,shape,Bool.and_true] using actual

/-- Exact synthesis for independent typed input constraints on a placed
    family. It reduces to one three-bit relation per slot. -/
theorem parallelSynthesis (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (anchors : Fin slots → Int)
    (spaced : ∀ a b, a ≠ b → anchors a+204 < anchors b ∨ anchors b+204 < anchors a)
    (allowed : Fin slots → Bool → Bool → Bool → Prop) (wants : Fin slots → Bool)
    (cycle : Nat) (late : 2 ≤ cycle) :
    (∃ placed : Fin slots → ParallelSlot,
      (∀ i, (placed i).anchor = anchors i) ∧
      (∀ i, allowed i (placed i).first (placed i).second (placed i).third) ∧
      ∀ i, evolve rule (9+4*cycle) (parallelInitial placed) ((placed i).markAt cycle) = wants i) ↔
      ∀ i, ∃ a b c, allowed i a b c ∧ (a && b && c) = wants i := by
  constructor
  · rintro ⟨placed,atAnchor,valid,observes⟩ i
    have spacing : PlacedApart placed := fun a b unequal => by
      rw [atAnchor a,atAnchor b]
      exact spaced a b unequal
    exact ⟨(placed i).first,(placed i).second,(placed i).third,valid i,
      (parallelRead rule supported placed spacing cycle late i).symm.trans (observes i)⟩
  · intro checks
    classical
    have localChoice (i : Fin slots) :
        ∃ entry : ParallelSlot, entry.anchor = anchors i ∧
          allowed i entry.first entry.second entry.third ∧ entry.payload = wants i := by
      obtain ⟨a,b,c,valid,desired⟩ := checks i
      exact ⟨⟨anchors i,a,b,c⟩,rfl,valid,desired⟩
    let placed (i : Fin slots) := Classical.choose (localChoice i)
    have identified (i : Fin slots) := Classical.choose_spec (localChoice i)
    have spacing : PlacedApart placed := fun a b unequal => by
      rw [(identified a).1,(identified b).1]
      exact spaced a b unequal
    exact ⟨placed,fun i => (identified i).1,fun i => (identified i).2.1,
      fun i => (parallelRead rule supported placed spacing cycle late i).trans (identified i).2.2⟩

end CVLab.GuardedGliderOutput
