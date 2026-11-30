import CVLab.GuardedGliderOutput
import CVLab.PlanarCutLowerBounds

namespace CVLab.GuardedGliderOutput

def transverseCoord (p : Point) : Int := p.1-p.2

def bandLower (time : Nat) : Int := if time < 4 then -15 else -17

def bandUpper (time : Nat) : Int := bandLower time+20

def InBand (time : Nat) (input : Config) : Prop :=
  ∀ p, input p = true → bandLower time ≤ transverseCoord p ∧ transverseCoord p ≤ bandUpper time

private def withinBand (time : Nat) (p : Point) : Bool :=
  decide (bandLower time ≤ transverseCoord p ∧ transverseCoord p ≤ bandUpper time)

private def checkedBand (sixBirth : Bool) (input : Fin 8) : Bool :=
  let plan := certificate sixBirth input
  certRaster.checksContained sixBirth 3 (indexedSeed input) (withinBand 0) &&
    certRaster.checksContainedFrom sixBirth 4 (plan.cut-4) (indexedSeed input) (withinBand 4) &&
    plan.pieces.all (fun item => (item.piece.drift.1 == item.piece.drift.2) &&
      (List.range 4).all (fun phase => (item.phaseCells phase).all (withinBand 4)))

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem band_data (sixBirth : Bool) (input : Fin 8) : checkedBand sixBirth input = true := by
  have report : ∀ (flag : Bool) (mask : Fin 8), checkedBand flag mask = true := by decide +kernel
  exact report sixBirth input

private theorem band_indexed (sixBirth : Bool) (input : Fin 8) (time : Nat) :
    InBand time (evolve (PlanarRaster.rasterRule sixBirth) time (finitePattern (indexedSeed input))) := by
  let plan := certificate sixBirth input
  have ⟨⟨first,through⟩,tail⟩ := Bool.and_eq_true_iff.mp (band_data sixBirth input) |>.imp Bool.and_eq_true_iff.mp id
  have cutAfter : 4 ≤ plan.cut := by
    change 4 ≤ 9+4*(compiled sixBirth input).1
    omega
  intro site active
  by_cases early : time < 4
  · have inside := PlanarRaster.checksContained_sound first time (by omega) site active
    simpa [withinBand,bandUpper,bandLower,early] using inside
  · have late : 4 ≤ time := by omega
    have sameLo : bandLower time = bandLower 4 := by simp [bandLower,early]
    have sameHi : bandUpper time = bandUpper 4 := by simp [bandUpper,sameLo]
    by_cases before : time < plan.cut
    · have total : time = 4+(time-4) := by omega
      have known : evolve (PlanarRaster.rasterRule sixBirth) (4+(time-4)) (finitePattern (indexedSeed input)) site = true :=
        total ▸ active
      have inPrefix : time-4 ≤ (certificate sixBirth input).cut-4 := by
        change time-4 ≤ plan.cut-4
        omega
      have inside := PlanarRaster.checksContainedFrom_sound through (time-4) inPrefix site known
      simpa only [withinBand,decide_eq_true_eq,sameLo,sameHi] using inside
    · let cycles := (time-plan.cut)/4
      let phase := (time-plan.cut)%4
      have duration : time = plan.cut+(plan.period*cycles+phase) := by
        change time = plan.cut+(4*((time-plan.cut)/4)+(time-plan.cut)%4)
        omega
      have phaseBound : phase < plan.period := by change (time-plan.cut)%4 < 4; omega
      rw [duration,MovingCutCertificate.evolve_checked_cells (checkedCertificate sixBirth input) cycles phase phaseBound] at active
      obtain ⟨item,member,here⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp active)
      obtain ⟨p,fromPart,rfl⟩ := List.mem_map.mp here
      have ⟨same,limited⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp tail item member)
      have directions : item.piece.drift.1 = item.piece.drift.2 := beq_iff_eq.mp same
      have inPhase := List.all_eq_true.mp limited phase (List.mem_range.mpr phaseBound)
      have bound : bandLower 4 ≤ transverseCoord p ∧ transverseCoord p ≤ bandUpper 4 :=
        of_decide_eq_true (List.all_eq_true.mp inPhase p fromPart)
      simp only [transverseCoord,PeriodicPiece.view,PeriodicPiece.displacement,add,Prod.fst,Prod.snd,directions,sameLo,sameHi]
      unfold transverseCoord at bound
      omega

/-- At every time both rules fit a transverse band of width twenty.
    The band shifts once, after the first four generations. -/
theorem guardedBand (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b c : Bool) (time : Nat) : InBand time (evolve rule time (guardedInitial a b c)) := by
  have lifeBand := band_indexed false (inputIndex a b c) time
  have highBand := band_indexed true (inputIndex a b c) time
  rw [inputIndex_seed] at lifeBand highBand
  rcases supported with rfl | rfl
  · exact lifeBand
  · exact highBand

private def reflectY (site : Point) : Point := (site.1,-site.2)

/-- A transverse gap of four is enough for exact superposition. -/
theorem step_transverse (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (left right : Config) (a b : Int) (gap : a+4 ≤ b)
    (boundsLeft : ∀ p, left p = true → transverseCoord p ≤ a)
    (boundsRight : ∀ p, right p = true → b ≤ transverseCoord p) :
    step rule (configOr left right) = configOr (step rule left) (step rule right) := by
  have mirror (input : Config) : step rule (input ∘ reflectY) = step rule input ∘ reflectY :=
    evolve_reindex rule reflectY (fun p d => by simp [reflectY,add,Int.neg_add]) (by decide +kernel) 1 input
  have reflected := step_configOr_longitudinal rule supported gap (left ∘ reflectY) (right ∘ reflectY)
    (fun p h => by simpa [reflectY,transverseCoord,longitudinal,Function.comp_def] using boundsLeft (reflectY p) h)
    (fun p h => by simpa [reflectY,transverseCoord,longitudinal,Function.comp_def] using boundsRight (reflectY p) h)
  change step rule ((configOr left right) ∘ reflectY) = _ at reflected
  simp only [mirror] at reflected
  funext point
  simpa [reflectY,configOr,Function.comp_def] using congrFun reflected (reflectY point)

private theorem step_bands {Index : Type} (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (parts : List Index) (center : Index → Int) (views : Index → Config) (lo : Int)
    (spacing : parts.Pairwise (fun i j => center i+24 ≤ center j))
    (bounds : ∀ i ∈ parts, ∀ p, views i p = true → center i+lo ≤ transverseCoord p ∧ transverseCoord p ≤ center i+lo+20) :
    step rule (overlay (parts.map views)) = overlay (parts.map (fun i => step rule (views i))) := by
  induction parts with
  | nil =>
    have quiet : rule false 0 = false := by rcases supported with rfl | rfl <;> decide
    exact step_empty rule quiet
  | cons i rest recur =>
    obtain ⟨above,nextSpacing⟩ := List.pairwise_cons.mp spacing
    have upper (p : Point) (live : views i p = true) := (bounds i List.mem_cons_self p live).2
    have lower (p : Point) (live : overlay (rest.map views) p = true) : center i+lo+24 ≤ transverseCoord p := by
      obtain ⟨part,listed,lives⟩ := overlay_live.mp live
      obtain ⟨j,member,rfl⟩ := List.mem_map.mp listed
      have ofJ := (bounds j (List.mem_cons_of_mem _ member) p lives).1
      have other := above j member
      omega
    change step rule (configOr (views i) (overlay (rest.map views))) = _
    rw [step_transverse rule supported _ _ _ _ (by omega) upper lower,
      recur nextSpacing (fun j member => bounds j (List.mem_cons_of_mem _ member))]
    rfl

structure ParallelSlot where
  anchor : Point
  first : Bool
  second : Bool
  third : Bool

namespace ParallelSlot

def initial (slot : ParallelSlot) : Config :=
  shift slot.anchor (guardedInitial slot.first slot.second slot.third)

def markAt (slot : ParallelSlot) (cycle : Nat) : Point := add slot.anchor (marker cycle)

def payload (slot : ParallelSlot) : Bool := slot.first && slot.second && slot.third

def readout (slot : ParallelSlot) (cycle : Nat) : Config :=
  fun site => slot.payload && shift (add slot.anchor ((cycle : Int),cycle)) (finitePattern expectedExit) site

private theorem ownBand (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (slot : ParallelSlot) (time : Nat) (site : Point) (active : evolve rule time slot.initial site = true) :
    transverseCoord slot.anchor+bandLower time ≤ transverseCoord site ∧
      transverseCoord site ≤ transverseCoord slot.anchor+bandUpper time := by
  simp only [initial,evolve_shift,shift] at active
  have limit := guardedBand rule supported slot.first slot.second slot.third time _ active
  simp only [transverseCoord,sub,Prod.fst,Prod.snd,Int.sub_zero] at limit ⊢
  omega

private theorem shiftedWindow (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (slot : ParallelSlot) (cycle : Nat) (late : 2 ≤ cycle) :
    agreeWithin 1 (slot.markAt cycle) (evolve rule (9+4*cycle) slot.initial) (slot.readout cycle) := by
  intro site near
  have shifted : within 1 (marker cycle) (sub site slot.anchor) := by
    simp only [markAt,add,sub,Prod.fst,Prod.snd] at near ⊢
    omega
  simp only [initial,evolve_shift,shift,readout,payload]
  have fill := window_forever rule supported slot.first slot.second slot.third cycle late _ shifted
  have origin : sub (sub site slot.anchor) ((cycle : Int),cycle) = sub site (add slot.anchor ((cycle : Int),cycle)) := by
    apply Prod.ext <;> simp [sub,add] <;> omega
  simpa only [shift,origin] using fill

end ParallelSlot

variable {slots : Nat}

def PlacedApart (placed : Fin slots → ParallelSlot) : Prop :=
  ∀ a b, a < b → transverseCoord (placed a).anchor+24 ≤ transverseCoord (placed b).anchor

def parallelInitial (placed : Fin slots → ParallelSlot) : Config := overlay (List.ofFn fun slot => (placed slot).initial)

private theorem ofFn_as_map {Value : Type} (render : Fin slots → Value) :
    List.ofFn render = (List.finRange slots).map render := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp [List.finRange]

/-- A transverse gap of twenty-four is sufficient for exact superposition,
    including the transient and arbitrary independent slot values. -/
theorem parallelEvolution (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (placed : Fin slots → ParallelSlot) (spacing : PlacedApart placed) (time : Nat) :
    evolve rule time (parallelInitial placed) =
      overlay (List.ofFn fun slot => evolve rule time (placed slot).initial) := by
  have ordered : (List.finRange slots).Pairwise
      (fun i j => transverseCoord (placed i).anchor+24 ≤ transverseCoord (placed j).anchor) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj order
    simp only [List.finRange,List.getElem_ofFn]
    exact spacing _ _ order
  induction time with
  | zero => rfl
  | succ time prev =>
    rw [evolve,prev,ofFn_as_map,ofFn_as_map]
    exact step_bands rule supported _ (fun i => transverseCoord (placed i).anchor)
      (fun i => evolve rule time (placed i).initial) (bandLower time) ordered
      (fun i _ point active => by
        simpa only [bandUpper,Int.add_assoc] using (placed i).ownBand rule supported time point active)

/-- Arbitrarily many placed typed copies can run forever. Every moving
    cut agrees with that slot's own independently chosen optional output. -/
theorem parallelWindow (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (placed : Fin slots → ParallelSlot) (spacing : PlacedApart placed) (cycle : Nat) (late : 2 ≤ cycle) :
    ∀ slot, agreeWithin 1 ((placed slot).markAt cycle)
      (evolve rule (9+4*cycle) (parallelInitial placed)) ((placed slot).readout cycle) := by
  intro slot site close
  rw [parallelEvolution rule supported placed spacing]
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
        have apart : transverseCoord (placed i).anchor+24 ≤ transverseCoord (placed slot).anchor ∨
            transverseCoord (placed slot).anchor+24 ≤ transverseCoord (placed i).anchor := by
          have diff : i.val ≠ slot.val := fun eq => same (Fin.ext eq)
          by_cases low : i.val < slot.val
          · exact Or.inl (spacing i slot low)
          · exact Or.inr (spacing slot i (by change slot.val < i.val; omega))
        have profLo : bandLower (9+4*cycle) = -17 := by simp [bandLower]; omega
        have profHi : bandUpper (9+4*cycle) = 3 := by simp [bandUpper,profLo]
        rw [profLo,profHi] at bounds
        unfold transverseCoord at apart bounds
        simp only [ParallelSlot.markAt,marker,PeriodicPiece.view,PeriodicPiece.displacement,add,Prod.fst,Prod.snd,
          Int.mul_one] at close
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
  have shiftBack : sub point (add (placed slot).anchor ((cycle : Int),cycle)) = (1,1) := by
    apply Prod.ext <;>
      simp [point,ParallelSlot.markAt,marker,PeriodicPiece.view,PeriodicPiece.displacement,sub,add] <;> omega
  have shape : finitePattern expectedExit (1,1) = true := by decide +kernel
  simpa only [ParallelSlot.readout,shift,shiftBack,shape,Bool.and_true] using actual

/-- Exact synthesis for independent typed input constraints on a placed
    family. It reduces to one three-bit relation per slot. -/
theorem parallelSynthesis (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (anchors : Fin slots → Point)
    (spaced : ∀ a b, a < b → transverseCoord (anchors a)+24 ≤ transverseCoord (anchors b))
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

/-- The all-placement gap is sharp. At transverse spacing twenty-three,
    this relative placement creates a mixed birth on the first step. -/
theorem spacingTwentyThree_fails (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    let one : ParallelSlot := ⟨(0,0),false,true,false⟩
    let two : ParallelSlot := ⟨(11,-12),false,false,false⟩
    transverseCoord two.anchor-transverseCoord one.anchor = 23 ∧
      step rule (configOr one.initial two.initial) (6,-1) = true ∧
      step rule one.initial (6,-1) = false ∧ step rule two.initial (6,-1) = false := by
  rcases supported with rfl | rfl <;> decide +kernel

end CVLab.GuardedGliderOutput
