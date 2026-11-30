import CVLab.FiveInputGliderChain
import CVLab.Certificates.FiveInputRetreatData

namespace CVLab.GuardedGliderOutput.FiveInput

private def retreatBox : PlanarRaster := ⟨(-44,-23),81,59⟩

private abbrev rule := PlanarRaster.rasterRule

set_option maxRecDepth 40000 in
set_option maxHeartbeats 380000000 in
private theorem checkedRetreat : ∀ (high : Bool) (input : Fin 8) (fifth : Bool),
    let cert := retreatResult high input fifth
    let seed := normalizedRetreat high input fifth
    cert.checked retreatBox high seed = true ∧ cert.period = 4 ∧
      retreatBox.checksContained high cert.cut seed (fun p => decide (-40 ≤ p.1 ∧ longitudinal p ≤ 59)) = true ∧
      cert.pieces.all (fun part => decide (-1 ≤ part.piece.drift.1 ∧ longitudinal part.piece.drift ≤ 0) &&
        (List.range 4).all (fun phase => (part.phaseCells phase).all
          (fun p => decide (-40 ≤ p.1 ∧ longitudinal p ≤ 59)))) = true := by
  decide +kernel

/-- The normalized collision with the stationary part of the original
    source has uniform westward speed and longitudinal support bounds. -/
theorem normalizedRetreat_bounds (high : Bool) (input : Fin 8) (fifth : Bool) (time : Nat) (p : Point)
    (live : evolve (rule high) time (finitePattern (normalizedRetreat high input fifth)) p = true) :
    -40-(time/4 : Nat) ≤ p.1 ∧ longitudinal p ≤ 59 := by
  let cert := retreatResult high input fifth
  have ⟨steps,period,contained,shape⟩ := checkedRetreat high input fifth
  change cert.period = 4 at period
  by_cases early : time ≤ cert.cut
  · have capped := of_decide_eq_true (PlanarRaster.checksContained_sound contained time early p live)
    omega
  · let cycles := (time-cert.cut)/4
    let phase := (time-cert.cut)%4
    have clock : time = cert.cut+(cert.period*cycles+phase) := by rw [period]; dsimp [cycles,phase]; omega
    have phaseBound : phase < cert.period := by rw [period]; dsimp [phase]; omega
    rw [clock,MovingCutCertificate.evolve_checked_cells steps cycles phase phaseBound] at live
    obtain ⟨part,kept,contains⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp live)
    obtain ⟨q,used,rfl⟩ := List.mem_map.mp contains
    have ⟨speed,frames⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp shape part kept)
    have before := of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp frames phase (List.mem_range.mpr (by omega))) q used)
    have drift := of_decide_eq_true speed
    have xShift := Int.mul_le_mul_of_nonneg_left drift.1 (by omega : 0 ≤ (cycles : Int))
    have lShift := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ (cycles : Int)) drift.2
    unfold longitudinal at before lShift ⊢
    rw [Int.mul_add] at lShift
    simp only [Int.mul_neg,Int.mul_one] at xShift
    simp only [PeriodicPiece.view,PeriodicPiece.displacement,add,Prod.fst,Prod.snd]
    dsimp [cycles] at xShift lShift ⊢
    omega

/-- Evaluate the normalized return collision with a replay only before
    the certified periodic cut. -/
def normalizedRetreatFrame (high : Bool) (input : Fin 8) (fifth : Bool) (time : Nat) : Config :=
  (retreatResult high input fifth).frame retreatBox high (normalizedRetreat high input fifth) time

theorem normalizedRetreatFrame_exact (high : Bool) (input : Fin 8) (fifth : Bool) (time : Nat) :
    evolve (rule high) time (finitePattern (normalizedRetreat high input fifth)) =
      normalizedRetreatFrame high input fifth time := by
  have ⟨passed,period,_,_⟩ := checkedRetreat high input fifth
  exact MovingCutCertificate.frame_exact passed (by omega) time

theorem retreat_cut_bound : ∀ (high : Bool) (input : Fin 8) (fifth : Bool),
    (retreatResult high input fifth).cut ≤ 642 := by decide +kernel

theorem life011Retreat_cut : (retreatResult false 3 true).cut = 642 := rfl

/-- Beyond the normalized cut, the old westbound tracks and the local
    collision have disjoint Moore stencils for their entire evolution. -/
theorem RetreatHandoff.after_normalize {high : Bool} {distance : Nat} {input : Fin 8} {fifth : Bool}
    (cut : RetreatHandoff high distance (normalizedRetreat high input fifth))
    (far : 128 ≤ distance) (age : Nat) :
    evolve (rule high) (retreatDelay distance+age) (configOr cut.rear cut.retreat) =
      configOr (evolve (rule high) age (finitePattern (normalizedRetreat high input fifth)))
        (evolve (rule high) age cut.west) := by
  have quiet : rule high false 0 = false := by cases high <;> decide
  rw [evolve_add,cut.normalize]
  apply evolve_configOr_until quiet
  intro t _ p q liveP liveQ near
  have east := (normalizedRetreat_bounds high input fifth t p liveP).1
  have west := (cut.westBounds t q liveQ).1
  omega

/-- The detached returning payload never reaches the forward read window.
    The same envelope holds before and after the local collision. -/
theorem RetreatHandoff.source_bound {high : Bool} {distance : Nat} {input : Fin 8} {fifth : Bool}
    (cut : RetreatHandoff high distance (normalizedRetreat high input fifth))
    (far : 128 ≤ distance) (time : Nat) :
    DiagonalBound (2*(distance : Int)-20) (evolve (rule high) time (configOr cut.rear cut.retreat)) := by
  intro p live
  by_cases early : time ≤ retreatDelay distance
  · rw [cut.before_normalize far time early] at live
    rcases Bool.or_eq_true_iff.mp live with old | back
    · have h := cut.rearBound time p old
      omega
    · have h := (cut.retreatBounds time p back).2.1
      omega
  · let age := time-retreatDelay distance
    have elapsed : time = retreatDelay distance+age := by dsimp [age]; omega
    rw [elapsed,cut.after_normalize far age] at live
    rcases Bool.or_eq_true_iff.mp live with collision | old
    · have h := (normalizedRetreat_bounds high input fifth age p collision).2
      omega
    · have h := (cut.westBounds age p old).2
      omega

/-- A common transverse support bound for all isolated sources on each
    global clock phase. These bounds apply from generation zero. -/
def sourcePhaseBand (high : Bool) (phase : Fin 8) : TransverseBand :=
  if high then ⟨-17,6⟩ else
    ([⟨-50,35⟩,⟨-51,35⟩,⟨-51,35⟩,⟨-52,33⟩,⟨-52,33⟩,⟨-52,33⟩,⟨-49,34⟩,⟨-50,34⟩] :
      List TransverseBand)[phase.val]'(by change phase.val < 8; exact phase.isLt)

def sourceBand (high : Bool) (clock : Nat) : TransverseBand :=
  sourcePhaseBand high ⟨clock%8,by omega⟩

/-- The least universal transverse stride for isolated sources. -/
def sourceStride (high : Bool) : Nat := if high then 27 else 90

private theorem phaseWidth : ∀ (high : Bool) (phase : Fin 8),
    (sourcePhaseBand high phase).hi-(sourcePhaseBand high phase).lo+4 ≤ (sourceStride high : Int) := by
  decide +kernel

theorem sourceBand_width (high : Bool) (time : Nat) :
    (sourceBand high time).hi-(sourceBand high time).lo+4 ≤ (sourceStride high : Int) :=
  phaseWidth high _

private theorem coreInside : ∀ (high : Bool) (phase : Fin 8),
    (sourcePhaseBand high phase).lo ≤ (sourceCoreBand high).lo ∧
      (sourceCoreBand high).hi ≤ (sourcePhaseBand high phase).hi := by
  decide +kernel

theorem sourceBand.core_bounds (high : Bool) (time : Nat) :
    (sourceBand high time).lo ≤ (sourceCoreBand high).lo ∧
      (sourceCoreBand high).hi ≤ (sourceBand high time).hi :=
  coreInside high _

theorem sourceBand.of_core {high : Bool} {p : Point} (time : Nat) (inside : (sourceCoreBand high).contains p) :
    (sourceBand high time).contains p :=
  TransverseBand.weaken (coreInside high _).1 (coreInside high _).2 inside

theorem sourceBand.clock_eq (high : Bool) {a b : Nat} (same : a%8 = b%8) :
    sourceBand high a = sourceBand high b := by
  unfold sourceBand
  congr 1
  exact Fin.ext same

set_option maxRecDepth 40000 in
set_option maxHeartbeats 420000000 in
private theorem retreatBand_check : ∀ (high : Bool) (input : Fin 8) (fifth : Bool),
    let cert := retreatResult high input fifth
    let seed := normalizedRetreat high input fifth
    retreatBox.checksPhaseContained high cert.cut seed (by decide : 0 < 8)
      (fun age p => decide ((sourceBand high (1+age.val)).contains p)) = true ∧
      cert.pieces.all (fun part => (part.piece.drift.1 == part.piece.drift.2) &&
        (List.range 4).all (fun phase => (part.phaseCells phase).all (fun p =>
          decide ((sourceBand high (1+cert.cut+phase)).contains p ∧
            (sourceBand high (1+cert.cut+phase+4)).contains p)))) = true := by
  decide +kernel

theorem normalizedRetreat_band (high : Bool) (input : Fin 8) (fifth : Bool) (age : Nat) :
    (sourceBand high (1+age)).Bounded (evolve (rule high) age (finitePattern (normalizedRetreat high input fifth))) := by
  let cert := retreatResult high input fifth
  have ⟨checked,period,_,_⟩ := checkedRetreat high input fifth
  have ⟨bounded,shapes⟩ := retreatBand_check high input fifth
  intro p live
  by_cases early : age ≤ cert.cut
  · have here := of_decide_eq_true (PlanarRaster.checksPhaseContained_sound bounded age early p live)
    rw [sourceBand.clock_eq high (show (1+age)%8 = (1+age%8)%8 by omega)]
    exact here
  · let cycles := (age-cert.cut)/4
    let phase := (age-cert.cut)%4
    have every : cert.period = 4 := period
    have elapsed : age = cert.cut+(cert.period*cycles+phase) := by rw [every]; dsimp [cycles,phase]; omega
    have inFour : phase < 4 := by dsimp [phase]; omega
    rw [elapsed,MovingCutCertificate.evolve_checked_cells checked cycles phase
      (by rw [every]; exact inFour)] at live
    obtain ⟨part,kept,cells⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp live)
    obtain ⟨base,present,rfl⟩ := List.mem_map.mp cells
    obtain ⟨diagonal,rows⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp shapes part kept)
    have measured := of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp rows phase (List.mem_range.mpr inFour)) base present)
    have same : transverse (PeriodicPiece.view part.piece.drift cycles base) = transverse base := by
      simp only [transverse,PeriodicPiece.view,PeriodicPiece.displacement,add,Prod.fst,Prod.snd,beq_iff_eq.mp diagonal]
      omega
    rw [every] at elapsed
    by_cases even : cycles%2 = 0
    · rw [sourceBand.clock_eq high (show (1+age)%8 = (1+cert.cut+phase)%8 by omega)]
      simpa only [TransverseBand.contains,same] using measured.1
    · rw [sourceBand.clock_eq high (show (1+age)%8 = (1+cert.cut+phase+4)%8 by omega)]
      simpa only [TransverseBand.contains,same] using measured.2

theorem source_band (high : Bool) (distance : Nat) (fourth fifth a b c : Bool) (far : 128 ≤ distance) (time : Nat) :
    (sourceBand high time).Bounded (evolve (rule high) time (initial distance fourth fifth a b c)) := by
  let seam := 49+4*distance
  let input := inputIndex a b c
  intro p live
  by_cases early : time ≤ seam
  · exact sourceBand.of_core time (sourcePrefix_band high distance fourth fifth a b c far time early p live)
  · let age := time-seam
    have elapsed : time = seam+age := by dsimp [age]; omega
    cases back : hasRetreat fourth fifth a b c with
    | false =>
      rw [elapsed,sourceClear_exact high distance fourth fifth a b c far back age] at live
      exact sourceBand.of_core time
        ((rearFrame_band high input fifth distance age).union (frontFrame_band high input fifth fourth distance age) p live)
    | true =>
      obtain ⟨_,cut,rear,retreat,west,decoded⟩ := retreatHandoff high distance fourth fifth a b c far back
      rw [elapsed,evolve_add,decoded] at live
      by_cases outgoing : age ≤ retreatDelay distance
      · rw [cut.before_normalize far age outgoing,rear,retreat] at live
        exact sourceBand.of_core time
          ((rearFrame_band high input fifth distance age).union (frontFrame_band high input fifth fourth distance age) p live)
      · let localAge := age-retreatDelay distance
        have spent : age = retreatDelay distance+localAge := by dsimp [localAge]; omega
        rw [spent,cut.after_normalize far localAge,west] at live
        rcases Bool.or_eq_true_iff.mp live with collision | old
        · have aligned : time%8 = (1+localAge)%8 := by
            unfold seam at elapsed
            unfold retreatDelay at spent
            omega
          rw [sourceBand.clock_eq high aligned]
          exact normalizedRetreat_band high input fifth localAge p collision
        · exact sourceBand.of_core time (westFrame_band high input fifth distance localAge p old)

private def inset : Point := (56,-33)
private def witness : Point := (18,-18)
private def witnessSeed (distance : Nat) : Config := initial distance true true false true true
private def leftSlice : List Point := [(17,-17),(18,-17)]
private def rightSlice : List Point := [(19,-19)]

private def collisionSlice (age : Nat) : Config :=
  evolve life age (finitePattern (normalizedRetreat false 3 true))

private theorem sourceSlice (distance age : Nat) (far : 128 ≤ distance) (p : Point)
    (clear : 60-2*(distance : Int)-(age/4 : Nat) < p.1) :
    evolve life (49+4*distance+(retreatDelay distance+age)) (witnessSeed distance) p =
      collisionSlice age p := by
  have back : hasRetreat true true false true true = true := by decide +kernel
  obtain ⟨_,cut,_,_,_,decoded⟩ := retreatHandoff false distance true true false true true far back
  change evolve (PlanarRaster.rasterRule false) _ (initial distance true true false true true) p = _
  rw [evolve_add,decoded,cut.after_normalize far age]
  have absent : evolve (PlanarRaster.rasterRule false) age cut.west p = false := by
    apply Bool.eq_false_iff.mpr
    intro live
    have bound := (cut.westBounds age p live).1
    omega
  change configOr (collisionSlice age) (evolve life age cut.west) p = collisionSlice age p
  change evolve life age cut.west p = false at absent
  simp [configOr,absent]

/-- The late Life return on branch 011 is read in normalized coordinates
    once it has permanently separated from its older westbound tracks. -/
theorem return011Frame (distance age : Nat) (far : 128 ≤ distance) (p : Point)
    (clear : 60-2*(distance : Int)-(age/4 : Nat) < p.1) :
    evolve life (49+4*distance+(retreatDelay distance+age)) (initial distance true true false true true) p =
      normalizedRetreatFrame false 3 true age p := by
  have same := sourceSlice distance age far p clear
  rw [← normalizedRetreatFrame_exact]
  exact same

private def around : List Point :=
  [(17,-19),(17,-18),(17,-17),(18,-19),(18,-18),(18,-17),(19,-19),(19,-18),(19,-17)]

private theorem in_around (p : Point) (near : within 1 witness p) : p ∈ around := by
  rcases p with ⟨x,y⟩
  have hx : x = 17 ∨ x = 18 ∨ x = 19 := by unfold witness at near; omega
  have hy : y = -19 ∨ y = -18 ∨ y = -17 := by unfold witness at near; omega
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> decide

private def leftDemand : List (Point × Bool) :=
  around.map fun p => (p,finitePattern leftSlice p)

private def rightDemand : List (Point × Bool) :=
  around.map fun p => (sub p inset,finitePattern rightSlice p)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 120000000 in
private theorem slices :
    retreatBox.checksSlice false 240 (normalizedRetreat false 3 true) leftDemand = true ∧
      retreatBox.checksSlice false 520 (normalizedRetreat false 3 true) rightDemand = true ∧
      retreatBox.checksSlice false 241 (normalizedRetreat false 3 true) [(witness,false)] = true ∧
      retreatBox.checksSlice false 521 (normalizedRetreat false 3 true) [(sub witness inset,false)] = true := by
  decide +kernel

/-- If the two Life sources are still independent at generation 1433,
    their next step has a mixed birth in the recorded stencil. -/
theorem stride89_mixed_birth_life :
    let first := initial 163 true true false true true
    let second := shift (56,-33) (initial 128 true true false true true)
    evolve life 1433 (configOr first second) = configOr (evolve life 1433 first) (evolve life 1433 second) →
      evolve life 1434 (configOr first second) (18,-18) = true ∧
      evolve life 1434 first (18,-18) = false ∧ evolve life 1434 second (18,-18) = false := by
  dsimp only
  intro seam
  change evolve life 1433 (configOr (witnessSeed 163) (shift inset (witnessSeed 128))) =
    configOr (evolve life 1433 (witnessSeed 163)) (evolve life 1433 (shift inset (witnessSeed 128))) at seam
  have before :
      agreeWithin 1 witness
        (configOr (evolve life 1433 (witnessSeed 163)) (evolve life 1433 (shift inset (witnessSeed 128))))
        (configOr (finitePattern leftSlice) (finitePattern rightSlice)) := by
    intro p near
    change within 1 witness p at near
    have leftClear : (60-2*(163 : Int)-(240/4 : Nat)) < p.1 := by unfold witness at near; omega
    have rightClear : (60-2*(128 : Int)-(520/4 : Nat)) < (sub p inset).1 := by
      unfold witness at near
      simp [sub,inset]
      omega
    have left := sourceSlice 163 240 (by decide) p leftClear
    have right := sourceSlice 128 520 (by decide) (sub p inset) rightClear
    change evolve life 1433 (witnessSeed 163) p = _ at left
    change evolve life 1433 (witnessSeed 128) (sub p inset) = _ at right
    have first := PlanarRaster.checksSlice_sound slices.1 (p,finitePattern leftSlice p)
      (List.mem_map.mpr ⟨p,in_around p near,rfl⟩)
    have second := PlanarRaster.checksSlice_sound slices.2.1 (sub p inset,finitePattern rightSlice p)
      (List.mem_map.mpr ⟨p,in_around p near,rfl⟩)
    rw [evolve_shift]
    change ((evolve life 1433 (witnessSeed 163) p) || (evolve life 1433 (witnessSeed 128) (sub p inset))) =
      (finitePattern leftSlice p || finitePattern rightSlice p)
    rw [left,right]
    change collisionSlice 240 p = finitePattern leftSlice p at first
    change collisionSlice 520 (sub p inset) = finitePattern rightSlice p at second
    rw [first,second]
  have new : step life (configOr (finitePattern leftSlice) (finitePattern rightSlice)) witness = true := by decide +kernel
  refine ⟨?_,?_,?_⟩
  · change step life (evolve life 1433 (configOr (witnessSeed 163) (shift inset (witnessSeed 128)))) witness = true
    rw [seam,step_local life before,new]
  · have left := sourceSlice 163 241 (by decide) witness (by decide)
    have checked := PlanarRaster.checksSlice_sound slices.2.2.1 (witness,false) (by simp)
    exact left.trans checked
  · rw [evolve_shift]
    have right := sourceSlice 128 521 (by decide) (sub witness inset) (by decide)
    have checked := PlanarRaster.checksSlice_sound slices.2.2.2 (sub witness inset,false) (by simp)
    exact right.trans checked

/-- A transverse stride of 89 cannot ensure independent evolution of
    Life sources at arbitrary launch distances. -/
theorem stride89_mixes_life :
    let first := initial 163 true true false true true
    let second := shift (56,-33) (initial 128 true true false true true)
    ¬ ∀ time, evolve life time (configOr first second) = configOr (evolve life time first) (evolve life time second) := by
  dsimp only
  intro independent
  have ⟨new,absentLeft,absentRight⟩ := stride89_mixed_birth_life (independent 1433)
  have same := congrFun (independent 1434) (18,-18)
  rw [new] at same
  simp [configOr,absentLeft,absentRight] at same

end CVLab.GuardedGliderOutput.FiveInput
