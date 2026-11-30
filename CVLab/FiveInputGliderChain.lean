import CVLab.Certificates.FiveInputGliderData
import CVLab.DiagonalFront
import CVLab.ReturnGliderRelay
import CVLab.StoppedRelayNetwork
import CVLab.TransverseBands

namespace CVLab.GuardedGliderOutput.FiveInput

private abbrev rule (high : Bool) : Rule := PlanarRaster.rasterRule high

private theorem supported (high : Bool) : rule high = life ∨ rule high = highLife := by
  cases high
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem quiet (high : Bool) : rule high false 0 = false := by
  cases high <;> decide

private def diagonal (offset : Int) : Point := (offset,offset)
private def forward : Point := (1,1)

private def nearSeed (input : Fin 8) (fifth : Bool) : List Point :=
  indexedSeed input ++ if fifth then fifthSeed else []

/-- The fifth input starts behind the guarded source. The fourth input
    travels back from the distant relay. All five presence bits are independent. -/
def initial (distance : Nat) (fourth fifth a b c : Bool) : Config :=
  configOr (finitePattern (guardedSeed a b c ++ if fifth then fifthSeed else []))
    (ReturnRelay.incomingReceiver distance fourth)

private def nearRaster : PlanarRaster := ⟨(-29,-27),61,60⟩

private def nearPlan (high : Bool) (input : Fin 8) (fifth : Bool) : MovingCutCertificate :=
  if fifth then ⟨105,4,nearPieces high input⟩ else certificate high input

private def start (high : Bool) (input : Fin 8) (fifth : Bool) : Nat :=
  if fifth then 24 else (compiled high input).1

private theorem localClock (high : Bool) (input : Fin 8) (fifth : Bool) :
    (nearPlan high input fifth).cut = 9+4*start high input fifth ∧
    (nearPlan high input fifth).period = 4 ∧ start high input fifth ≤ 24 := by
  cases fifth
  · exact ⟨rfl,rfl,Nat.le_trans (outline_bounds high input).1 (by decide)⟩
  · exact ⟨rfl,rfl,Nat.le_refl 24⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 90000000 in
private theorem earlyKernel : ∀ (high : Bool) (input : Fin 8),
    (nearPlan high input true).checked nearRaster high (nearSeed input true) = true := by
  decide +kernel

private def nearBox (fifth : Bool) : PlanarRaster := if fifth then nearRaster else certRaster

private theorem near_checked (high : Bool) (input : Fin 8) (fifth : Bool) :
    (nearPlan high input fifth).checked (nearBox fifth) high (nearSeed input fifth) = true := by
  cases fifth
  · simpa [nearPlan,nearBox,nearSeed] using checkedCertificate high input
  · exact earlyKernel high input

private def layer (tracks : List PeriodicPieceCertificate) (cycles phase : Nat) : List Point :=
  tracks.flatMap fun item => (item.phaseCells phase).map (PeriodicPiece.view item.piece.drift cycles)

private def forwards (cert : MovingCutCertificate) : List PeriodicPieceCertificate :=
  cert.pieces.filter fun item => item.piece.drift == forward

private def backwards (cert : MovingCutCertificate) : List PeriodicPieceCertificate :=
  cert.pieces.filter fun item => !(item.piece.drift == forward)

private theorem partition_layer (cert : MovingCutCertificate) (cycles phase : Nat) :
    finitePattern (cert.translatedLayer cycles phase) =
      configOr (finitePattern (layer (backwards cert) cycles phase))
        (finitePattern (layer (forwards cert) cycles phase)) := by
  funext site
  apply Bool.eq_iff_iff.mpr
  simp only [finitePattern,List.contains_iff_mem,MovingCutCertificate.translatedLayer,layer,configOr,
    Bool.or_eq_true_iff,List.mem_flatMap,forwards,backwards,List.mem_filter,beq_iff_eq,Bool.not_eq_true']
  constructor
  · rintro ⟨item,present,active⟩
    by_cases goes : item.piece.drift = forward
    · exact Or.inr ⟨item,⟨present,goes⟩,active⟩
    · exact Or.inl ⟨item,⟨present,by simp [goes]⟩,active⟩
  · rintro (⟨item,⟨present,_⟩,active⟩ | ⟨item,⟨present,_⟩,active⟩)
    all_goals exact ⟨item,present,active⟩

private def cyclesAt (high : Bool) (input : Fin 8) (fifth : Bool) (distance : Nat) : Nat :=
  distance-8-start high input fifth

private def backAt (high : Bool) (input : Fin 8) (fifth : Bool) (distance : Nat) : Config :=
  let pieces := backwards (nearPlan high input fifth)
  evolve (rule high) (4*cyclesAt high input fifth distance)
    (overlay (pieces.map fun item => finitePattern item.piece.cells))

private theorem back_trace (high : Bool) (input : Fin 8) (fifth : Bool) (distance time : Nat) :
    evolve (rule high) time (backAt high input fifth distance) =
      finitePattern (layer (backwards (nearPlan high input fifth)) (cyclesAt high input fifth distance+time/4) (time%4)) := by
  rw [backAt,← evolve_add]
  have period := (localClock high input fifth).2.1
  have elapsed : 4*cyclesAt high input fifth distance+time =
      (nearPlan high input fifth).period*(cyclesAt high input fifth distance+time/4)+time%4 := by rw [period]; omega
  rw [elapsed]
  exact MovingCutCertificate.evolve_subtracks_cells (near_checked high input fifth) List.filter_sublist _ _
    (by rw [period]; omega)

private theorem back_bounds (high : Bool) (input : Fin 8) (fifth : Bool) (distance time : Nat) :
    DiagonalBound 13 (evolve (rule high) time (backAt high input fifth distance)) := by
  have test : ∀ (high : Bool) (input : Fin 8) (fifth : Bool),
      (backwards (nearPlan high input fifth)).all (fun item =>
        decide (longitudinal item.piece.drift ≤ 0) &&
        (List.range 4).all (fun phase => (item.phaseCells phase).all (fun p => decide (longitudinal p ≤ 13)))) = true := by
    decide +kernel
  intro site live
  rw [back_trace] at live
  obtain ⟨item,kept,point⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp live)
  obtain ⟨base,present,rfl⟩ := List.mem_map.mp point
  obtain ⟨speed,frame⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (test high input fifth) item kept)
  have nonpos := of_decide_eq_true speed
  have height := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp frame _ (List.mem_range.mpr (by omega : time%4 < 4))) base present)
  let cycles := cyclesAt high input fifth distance+time/4
  have product := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ (cycles : Int)) nonpos
  unfold longitudinal at product height ⊢
  rw [Int.mul_add] at product
  simp only [PeriodicPiece.view,PeriodicPiece.displacement,add,Prod.fst,Prod.snd]
  dsimp [cycles] at product
  omega

private def carrierKind (input : Fin 8) : Fin 3 :=
  if flag input then 2 else if input = 4 ∨ input = 5 then 1 else 0

/-- Source branches 011 and 110 consume the fifth carrier before the relay. -/
def fifthReaches (input : Fin 8) (fifth : Bool) : Bool :=
  fifth && decide (input ≠ 3 ∧ input ≠ 6)

private def carrier : Fin 3 → List Point
  | 0 => []
  | 1 => ReturnRelay.bypassAtCut
  | _ => ReturnRelay.mainAtCut

private def normalized (cert : MovingCutCertificate) (offset : Int) : List Point :=
  (forwards cert).flatMap fun item => (item.phaseCells 0).map (fun p => sub p (diagonal offset))

private theorem reachedData (high : Bool) (input : Fin 8) (fifth : Bool) :
    normalized (nearPlan high input fifth) (start high input fifth+8) =
      (if fifthReaches input fifth then fifthArrival else []) ++ carrier (carrierKind input) := by
  have test : ∀ (high : Bool) (input : Fin 8) (fifth : Bool),
      normalized (nearPlan high input fifth) (start high input fifth+8) =
        (if fifthReaches input fifth then fifthArrival else []) ++ carrier (carrierKind input) := by decide +kernel
  exact test high input fifth

private theorem forward_shift (cert : MovingCutCertificate) (cycles : Nat) (distance offset : Int)
    (position : (cycles : Int) = distance-offset) :
    finitePattern (layer (forwards cert) cycles 0) = shift (diagonal distance) (finitePattern (normalized cert offset)) := by
  rw [← translate_finitePattern]
  apply congrArg finitePattern
  unfold layer normalized
  rw [List.map_flatMap]
  have equal (item : PeriodicPieceCertificate) (kept : item ∈ forwards cert) :
      (item.phaseCells 0).map (PeriodicPiece.view item.piece.drift cycles) =
        ((item.phaseCells 0).map (fun p => sub p (diagonal offset))).map (fun p => add p (diagonal distance)) := by
    have drift := beq_iff_eq.mp (List.mem_filter.mp kept).2
    rw [List.map_map]
    apply List.map_congr_left
    intro p _
    rw [drift]
    apply Prod.ext <;> simp [PeriodicPiece.view,PeriodicPiece.displacement,forward,diagonal,add,sub,Function.comp_def] <;> omega
  generalize chosen : forwards cert = tracks at equal ⊢
  clear chosen
  induction tracks with
  | nil => rfl
  | cons head rest ih =>
    rw [List.flatMap_cons,List.flatMap_cons,equal head List.mem_cons_self]
    rw [ih (fun item mem => equal item (List.mem_cons_of_mem _ mem))]

private theorem source_handoff (high : Bool) (input : Fin 8) (fifth : Bool) (distance : Nat) (far : 128 ≤ distance) :
    evolve (rule high) (cutTime distance) (finitePattern (nearSeed input fifth)) =
      configOr (backAt high input fifth distance)
        (shift (diagonal distance)
          (finitePattern ((if fifthReaches input fifth then fifthArrival else []) ++ carrier (carrierKind input)))) := by
  obtain ⟨clock,period,short⟩ := localClock high input fifth
  let cycles := cyclesAt high input fifth distance
  have time : cutTime distance = (nearPlan high input fifth).cut+((nearPlan high input fifth).period*cycles+0) := by
    rw [clock,period]
    unfold cutTime cycles cyclesAt
    omega
  have formula := MovingCutCertificate.evolve_checked_cells (near_checked high input fifth) cycles 0 (by rw [period]; decide)
  have old := back_trace high input fifth distance 0
  change backAt high input fifth distance = _ at old
  rw [time,formula,partition_layer,old]
  simp only [Nat.zero_div,Nat.zero_mod,Nat.add_zero]
  rw [forward_shift _ _ distance (start high input fifth+8) (by unfold cycles cyclesAt; omega),reachedData]

private theorem initial_right (input : Fin 8) (fifth : Bool) :
    (nearSeed input fifth).all (fun p => decide (p.1 ≤ 5)) = true := by
  have test : ∀ (input : Fin 8) (fifth : Bool), (nearSeed input fifth).all (fun p => decide (p.1 ≤ 5)) = true := by
    decide +kernel
  exact test input fifth

private theorem source_before_remote (high : Bool) (input : Fin 8) (fifth : Bool) (distance time : Nat)
    (far : 128 ≤ distance) (early : time ≤ cutTime distance) (site : Point)
    (active : evolve (rule high) time (finitePattern (nearSeed input fifth)) site = true) : site.1 ≤ distance := by
  obtain ⟨clock,period,short⟩ := localClock high input fifth
  let cert := nearPlan high input fifth
  by_cases initialTime : time < cert.cut
  · by_cases beyond : (distance : Int) < site.1
    · have cut : agreeWithin time site (finitePattern (nearSeed input fifth)) emptyConfig := by
        intro p near
        apply Bool.eq_false_iff.mpr
        intro live
        have bound := of_decide_eq_true
          (List.all_eq_true.mp (initial_right input fifth) p (List.contains_iff_mem.mp live))
        change time < (nearPlan high input fifth).cut at initialTime
        rw [clock] at initialTime
        omega
      have vacuum (ticks : Nat) : evolve (rule high) ticks emptyConfig = emptyConfig := by
        induction ticks with
        | zero => rfl
        | succ n prior => rw [evolve,prior,step_empty _ (quiet high)]
      have dead := evolve_local (rule high) time cut
      rw [vacuum time,active] at dead
      contradiction
    · omega
  · have maxShape : ∀ (high : Bool) (input : Fin 8) (fifth : Bool),
        (nearPlan high input fifth).pieces.all (fun item => decide (item.piece.drift.1 ≤ 1) &&
          (List.range 4).all (fun p => (item.phaseCells p).all (fun q => decide (q.1 ≤ (start high input fifth : Int)+6)))) = true := by
      decide +kernel
    let cycles := (time-cert.cut)/4
    let phase := (time-cert.cut)%4
    have elapsed : time = cert.cut+(cert.period*cycles+phase) := by
      change cert.period = 4 at period
      rw [period]
      unfold cycles phase
      omega
    have inPeriod : phase < cert.period := by change cert.period = 4 at period; rw [period]; unfold phase; omega
    rw [elapsed,MovingCutCertificate.evolve_checked_cells (near_checked high input fifth) cycles phase inPeriod] at active
    obtain ⟨item,listed,here⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp active)
    obtain ⟨base,present,rfl⟩ := List.mem_map.mp here
    obtain ⟨speed,frame⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (maxShape high input fifth) item listed)
    have p4 : phase < 4 := by unfold phase; omega
    have height := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp frame phase (List.mem_range.mpr p4)) base present)
    have product := Int.mul_le_mul_of_nonneg_left (of_decide_eq_true speed) (by omega : 0 ≤ (cycles : Int))
    change cert.cut = _ at clock
    change cert.period = 4 at period
    rw [clock,period] at elapsed
    unfold cutTime at early
    simp only [PeriodicPiece.view,PeriodicPiece.displacement,add,Prod.fst,Int.mul_one] at product ⊢
    omega

private def contact (kind : Fin 3) (fifth fourth : Bool) : List Point :=
  (if fifth then fifthArrival else []) ++ carrier kind ++ (if fourth then ReturnRelay.receiverAtCut else [])

private theorem before_handoff (high : Bool) (input : Fin 8) (fifth fourth : Bool) (distance : Nat) (far : 128 ≤ distance)
    (time : Nat) (before : time ≤ cutTime distance) :
    evolve (rule high) time
        (configOr (finitePattern (nearSeed input fifth)) (ReturnRelay.incomingReceiver distance fourth)) =
      configOr (evolve (rule high) time (finitePattern (nearSeed input fifth)))
        (evolve (rule high) time (ReturnRelay.incomingReceiver distance fourth)) := by
  apply evolve_configOr_until (quiet high)
  intro tick early p q liveP liveQ near
  have left := source_before_remote high input fifth distance tick far (by omega) p liveP
  have right := ReturnRelay.receiver_ahead high distance fourth tick (by omega) (by omega) q liveQ
  omega

private theorem handoff (high : Bool) (input : Fin 8) (fifth fourth : Bool) (distance : Nat) (far : 128 ≤ distance) :
    evolve (rule high) (cutTime distance)
        (configOr (finitePattern (nearSeed input fifth)) (ReturnRelay.incomingReceiver distance fourth)) =
      configOr (backAt high input fifth distance)
        (shift (diagonal distance) (finitePattern (contact (carrierKind input) (fifthReaches input fifth) fourth))) := by
  rw [before_handoff high input fifth fourth distance far _ (Nat.le_refl _),
    source_handoff high input fifth distance far,ReturnRelay.receiver_handoff high distance fourth (by omega)]
  funext site
  apply Bool.eq_iff_iff.mpr
  simp only [configOr,Bool.or_eq_true_iff,shift,diagonal,contact,finitePattern,List.contains_iff_mem,List.mem_append,or_assoc]

private def farRaster : PlanarRaster := ⟨(-29,-33),48,53⟩

private def farPlan (kind : Fin 3) (fifth fourth : Bool) : MovingCutCertificate :=
  ⟨72,4,farPieces kind fifth fourth⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 90000000 in
private theorem remoteKernel : ∀ (high : Bool) (stream : Fin 3) (fifth fourth : Bool),
    (farPlan stream fifth fourth).checked farRaster high (contact stream fifth fourth) = true ∧
      farRaster.checksContained high 72 (contact stream fifth fourth)
        (fun p => decide (-55 ≤ longitudinal p ∧ p.1 ≤ 16)) = true := by
  decide +kernel

private theorem relay_prefix (high : Bool) (input : Fin 8) (fifth fourth : Bool) (distance : Nat) (far : 128 ≤ distance)
    (time : Nat) (inside : time ≤ 72) :
    evolve (rule high) (cutTime distance+time)
        (configOr (finitePattern (nearSeed input fifth)) (ReturnRelay.incomingReceiver distance fourth)) =
      configOr (evolve (rule high) time (backAt high input fifth distance))
        (shift (diagonal distance) (evolve (rule high) time (finitePattern (contact (carrierKind input) (fifthReaches input fifth) fourth)))) := by
  let stream := carrierKind input
  let arrives := fifthReaches input fifth
  rw [evolve_add,handoff high input fifth fourth distance far]
  have old : DiagonalBound 13 (backAt high input fifth distance) := back_bounds high input fifth distance 0
  rw [evolve_configOr_diagonalFront (rule high) (supported high) old time (fun tick early site live => by
    rw [evolve_shift] at live
    have same : evolve (PlanarRaster.rasterRule high) tick (finitePattern (contact stream arrives fourth))
        (sub site (diagonal distance)) = true := live
    have inFrame := (of_decide_eq_true (PlanarRaster.checksContained_sound (remoteKernel high stream arrives fourth).2
      tick (by omega) _ same)).1
    simp only [longitudinal,sub,diagonal,Prod.fst,Prod.snd] at inFrame ⊢
    omega),evolve_shift]

private theorem relay_exact (high : Bool) (input : Fin 8) (fifth fourth : Bool) (distance : Nat) (far : 128 ≤ distance) :
    evolve (rule high) (49+4*distance)
        (configOr (finitePattern (nearSeed input fifth)) (ReturnRelay.incomingReceiver distance fourth)) =
      configOr (evolve (rule high) 72 (backAt high input fifth distance))
        (shift (diagonal distance) (finitePattern ((farPlan (carrierKind input) (fifthReaches input fifth) fourth).support))) := by
  let stream := carrierKind input
  let arrives := fifthReaches input fifth
  have time : 49+4*distance = cutTime distance+72 := by unfold cutTime; omega
  rw [time,relay_prefix high input fifth fourth distance far 72 (Nat.le_refl _)]
  have stop := PlanarRaster.checksEvolution_sound (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (remoteKernel high stream arrives fourth).1).1).1
  rw [show evolve (rule high) 72 (finitePattern (contact stream arrives fourth)) = _ from stop]

private theorem indexed_east (high : Bool) (input : Fin 8) (fifth fourth : Bool) (distance : Nat) (far : 128 ≤ distance)
    (time : Nat) (early : time ≤ 49+4*distance) (site : Point)
    (live : evolve (rule high) time
      (configOr (finitePattern (nearSeed input fifth)) (ReturnRelay.incomingReceiver distance fourth)) site = true) :
    site.1 ≤ (distance : Int)+16 ∨ site.1 ≤ 2*(distance : Int)+6-(time/4 : Nat) := by
  by_cases before : time ≤ cutTime distance
  · rw [before_handoff high input fifth fourth distance far time before] at live
    rcases Bool.or_eq_true_iff.mp live with left | right
    · have x := source_before_remote high input fifth distance time far before site left
      exact Or.inl (by omega)
    · exact Or.inr (ReturnRelay.receiver_east high distance fourth time site right)
  · let age := time-cutTime distance
    have elapsed : time = cutTime distance+age := by dsimp [age]; omega
    have inside : age ≤ 72 := by unfold age cutTime; omega
    rw [elapsed,relay_prefix high input fifth fourth distance far age inside] at live
    apply Or.inl
    rcases Bool.or_eq_true_iff.mp live with left | right
    · have test : ∀ (high : Bool) (input : Fin 8) (fifth : Bool),
          (backwards (nearPlan high input fifth)).all (fun item => decide (item.piece.drift.1 ≤ 0) &&
            (List.range 4).all (fun phase => (item.phaseCells phase).all (fun p => decide (p.1 ≤ 6)))) = true := by
        decide +kernel
      rw [back_trace] at left
      obtain ⟨item,used,move⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp left)
      obtain ⟨p,base,rfl⟩ := List.mem_map.mp move
      obtain ⟨speed,frames⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (test high input fifth) item used)
      have shape := of_decide_eq_true (List.all_eq_true.mp
        (List.all_eq_true.mp frames (age%4) (List.mem_range.mpr (by omega))) p base)
      have moves := Int.mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ ((cyclesAt high input fifth distance+age/4 : Nat) : Int) by omega) (of_decide_eq_true speed)
      simp only [PeriodicPiece.view,PeriodicPiece.displacement,add,Prod.fst,Prod.snd]
      omega
    · have bound := (of_decide_eq_true (PlanarRaster.checksContained_sound
        (remoteKernel high (carrierKind input) (fifthReaches input fifth) fourth).2 age inside (sub site (diagonal distance)) right)).2
      simp only [sub,diagonal,Prod.fst,Prod.snd] at bound
      omega

/-- The five-input prefix stays west of the later launchers. -/
theorem beforeOutputEast (high : Bool) (distance : Nat) (fourth fifth a b c : Bool) (far : 128 ≤ distance)
    (time : Nat) (early : time ≤ 49+4*distance) (site : Point)
    (live : evolve (rule high) time (initial distance fourth fifth a b c) site = true) :
    site.1 ≤ (distance : Int)+16 ∨ site.1 ≤ 2*(distance : Int)+6-(time/4 : Nat) := by
  apply indexed_east high (inputIndex a b c) fifth fourth distance far time early site
  simpa only [nearSeed,inputIndex_seed] using live

private theorem near_eater_envelope (high : Bool) (input : Fin 8) (fifth : Bool) (time : Nat) (p : Point)
    (live : evolve (rule high) time (finitePattern (nearSeed input fifth)) p = true) :
    longitudinal p ≤ 66 ∨ -3 ≤ transverse p := by
  let cert := nearPlan high input fifth
  have ⟨clock,period,short⟩ := localClock high input fifth
  by_cases nearby : time < cert.cut
  · have checked : ∀ (input : Fin 8) (fifth : Bool),
        (nearSeed input fifth).all (fun q => decide (longitudinal q ≤ 13)) = true := by decide +kernel
    have base : DiagonalBound 13 (finitePattern (nearSeed input fifth)) := fun q here =>
      of_decide_eq_true (List.all_eq_true.mp (checked input fifth) q (List.contains_iff_mem.mp here))
    have front := base.evolve (supported high) time p live
    change cert.cut = _ at clock
    exact Or.inl (by omega)
  · have checked : ∀ (high : Bool) (input : Fin 8) (fifth : Bool), (nearPlan high input fifth).pieces.all (fun item =>
        if item.piece.drift == forward then
          (List.range 4).all (fun phase => (item.phaseCells phase).all (fun q => decide (-3 ≤ transverse q)))
        else decide (longitudinal item.piece.drift ≤ 0) &&
          (List.range 4).all (fun phase => (item.phaseCells phase).all (fun q => decide (longitudinal q ≤ 13)))) = true := by
      decide +kernel
    let cycles := (time-cert.cut)/4
    let phase := (time-cert.cut)%4
    change cert.period = 4 at period
    have inPeriod : phase < cert.period := by rw [period]; dsimp [phase]; omega
    have elapsed : time = cert.cut+(cert.period*cycles+phase) := by rw [period]; dsimp [cycles,phase]; omega
    rw [elapsed,MovingCutCertificate.evolve_checked_cells (near_checked high input fifth) cycles phase inPeriod] at live
    obtain ⟨item,member,here⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp live)
    obtain ⟨base,inside,rfl⟩ := List.mem_map.mp here
    have inFour : phase ∈ List.range 4 := List.mem_range.mpr (by omega)
    have shape := List.all_eq_true.mp (checked high input fifth) item member
    by_cases moves : item.piece.drift == forward
    · simp only [moves,if_true] at shape
      have bound := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp shape phase inFour) base inside)
      apply Or.inr
      rw [beq_iff_eq.mp moves]
      simp [PeriodicPiece.view,PeriodicPiece.displacement,transverse,add,forward] at bound ⊢
      omega
    · simp only [moves,Bool.false_eq_true,if_false,Bool.and_eq_true_iff] at shape
      have bound := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp shape.2 phase inFour) base inside)
      have moment := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ (cycles : Int)) (of_decide_eq_true shape.1)
      unfold longitudinal at moment bound ⊢
      rw [Int.mul_add] at moment
      simp only [PeriodicPiece.view,PeriodicPiece.displacement,add,Prod.fst,Prod.snd]
      exact Or.inl (by omega)

private def stoppedContact (kind : Fin 3) (fifth fourth withStop : Bool) : List Point :=
  contact kind fifth fourth ++ if withStop then RelayReturnStop.stopCells else []

set_option maxRecDepth 30000 in
set_option maxHeartbeats 240000000 in
private theorem stoppedKernel : ∀ (high : Bool) (kind : Fin 3) (fifth fourth withStop : Bool),
    farRaster.checksEvolution high 72 (stoppedContact kind fifth fourth withStop)
      ((farPlan kind fifth fourth).support ++ if withStop then RelayReturnStop.stopCells else []) = true ∧
    farRaster.checksContained high 72 (stoppedContact kind fifth fourth withStop)
      (fun p => decide (-55 ≤ longitudinal p ∧ p.1 ≤ 16 ∧ -9 ≤ transverse p)) = true := by
  decide +kernel

def stoppedSeam (distance : Nat) : RepeatedGliderRelay.Seam := ⟨(49+4*distance : Nat),(distance,distance)⟩

/-- Source and the complete stopped network are placed at generation zero. -/
def stoppedInitial (distance : Nat) (slots : List RepeatedGliderRelay.Slot) (fourth fifth a b c : Bool) : Config :=
  configOr (initial distance fourth fifth a b c)
    (configOr (StoppedRelayNetwork.stops (stoppedSeam distance) slots)
      (RepeatedGliderRelay.controls (RepeatedGliderRelay.schedule (stoppedSeam distance) slots) 0))

theorem stoppedInitial_nil (distance : Nat) (fourth fifth a b c : Bool) :
    stoppedInitial distance [] fourth fifth a b c = initial distance fourth fifth a b c := by
  funext p
  simp [stoppedInitial,StoppedRelayNetwork.stops,StoppedRelayNetwork.plan,
    RepeatedGliderRelay.schedule,RepeatedGliderRelay.controls,overlay,configOr,emptyConfig]

private def plantedPrefixFrame (high : Bool) (distance : Nat) (slots : List RepeatedGliderRelay.Slot)
    (input : Fin 8) (fifth fourth : Bool) (time : Nat) : Config :=
  let start := stoppedSeam distance
  if time < cutTime distance then
    configOr (configOr ((nearPlan high input fifth).frame (nearBox fifth) high (nearSeed input fifth) time)
        (ReturnRelay.receiverFrame distance fourth time))
      (StoppedRelayNetwork.traceAt high start slots time)
  else
    let age := time-cutTime distance
    configOr (finitePattern (layer (backwards (nearPlan high input fifth))
        (cyclesAt high input fifth distance+age/4) (age%4)))
      (configOr (shift (diagonal distance) (farRaster.replayFrame high age
        (stoppedContact (carrierKind input) (fifthReaches input fifth) fourth (!slots.isEmpty))))
        (StoppedRelayNetwork.pendingAt high start slots time))

private theorem planted_prefix (high : Bool) (distance : Nat) (slots : List RepeatedGliderRelay.Slot)
    (input : Fin 8) (fifth fourth : Bool) (far : 128 ≤ distance)
    (time : Nat) (inside : time ≤ 49+4*distance) :
    let start := stoppedSeam distance
    let seed := configOr (finitePattern (nearSeed input fifth)) (ReturnRelay.incomingReceiver distance fourth)
    evolve (rule high) time (configOr seed (StoppedRelayNetwork.trace high start slots 0)) =
      plantedPrefixFrame high distance slots input fifth fourth time := by
  let start := stoppedSeam distance
  let seed := configOr (finitePattern (nearSeed input fifth)) (ReturnRelay.incomingReceiver distance fourth)
  let before := cutTime distance
  let withStop := !slots.isEmpty
  let kind := carrierKind input
  let arrives := fifthReaches input fifth
  let body := shift (diagonal distance) (finitePattern (stoppedContact kind arrives fourth withStop))
  let back := backAt high input fifth distance
  have cutClock : start.clock = (49+4*distance : Nat) := rfl
  have startLong : longitudinal start.anchor = 2*(distance : Int) := by
    simp only [start,stoppedSeam,longitudinal,Prod.fst,Prod.snd]
    omega
  have startLane : transverse start.anchor = 0 := by simp [start,stoppedSeam,transverse]
  have endTime : 49+4*distance = before+72 := by dsimp [before,cutTime]; omega
  have place (cells : List Point) :
      shift (diagonal distance) (finitePattern (cells ++ if withStop then RelayReturnStop.stopCells else [])) =
        configOr (shift (diagonal distance) (finitePattern cells)) (StoppedRelayNetwork.firstStop start slots) := by
    rw [StoppedRelayNetwork.firstStop_at]
    cases slots <;> funext p <;> apply Bool.eq_iff_iff.mpr <;>
      simp [withStop,start,stoppedSeam,diagonal,shift,finitePattern,List.contains_iff_mem,configOr,emptyConfig]
  have earlySeparate (t : Nat) (early : t < before) : OppositeCorners (evolve (rule high) t seed)
      (evolve (rule high) t (StoppedRelayNetwork.trace high start slots 0)) := by
    intro p q liveP liveQ near
    rw [StoppedRelayNetwork.evolve_exact,Int.zero_add,StoppedRelayNetwork.trace_before high start slots t (by omega)] at liveQ
    rcases Bool.or_eq_true_iff.mp liveQ with static | incoming
    · have bounds := StoppedRelayNetwork.stops_bounds start slots q static
      rw [startLong,startLane] at bounds
      rw [show seed = configOr (finitePattern (nearSeed input fifth)) (ReturnRelay.incomingReceiver distance fourth) from rfl,
        before_handoff high input fifth fourth distance far t (by exact Nat.le_of_lt early)] at liveP
      rcases Bool.or_eq_true_iff.mp liveP with west | fourthRx
      · have support := near_eater_envelope high input fifth t p west
        unfold longitudinal transverse at bounds support
        omega
      · have lane := ReturnRelay.receiver_transverse high distance fourth t p fourthRx
        unfold transverse at lane bounds
        omega
    · have east := RepeatedGliderRelay.launchers_east start slots t q incoming
      have left := indexed_east high input fifth fourth distance far t (by omega) p liveP
      change (distance : Int)+19+(start.clock-t)/4 ≤ q.1 at east
      rw [cutClock] at east
      omega
  have ready : evolve (rule high) before (configOr seed (StoppedRelayNetwork.trace high start slots 0)) =
      configOr back (configOr body (StoppedRelayNetwork.pending high start slots before)) := by
    rw [evolve_configOr_until_oppositeCorners (supported high) _ _ before earlySeparate,
      show seed = configOr (finitePattern (nearSeed input fifth)) (ReturnRelay.incomingReceiver distance fourth) from rfl,
      handoff high input fifth fourth distance far,StoppedRelayNetwork.evolve_exact,Int.zero_add,
      StoppedRelayNetwork.trace_first_stop high start slots before (by omega)]
    change _ = configOr back (configOr (shift (diagonal distance)
      (finitePattern (contact kind arrives fourth ++ if withStop then RelayReturnStop.stopCells else []))) _)
    rw [place]
    funext p
    simp only [configOr,Bool.or_assoc,back,kind,arrives]
  have bodyBounds (tick : Nat) (early : tick ≤ 72) (p : Point) (live : evolve (rule high) tick body p = true) :
      2*(distance : Int)-55 ≤ longitudinal p ∧ p.1 ≤ (distance : Int)+16 ∧ -9 ≤ transverse p := by
    unfold body at live
    rw [evolve_shift] at live
    have inside := of_decide_eq_true (PlanarRaster.checksContained_sound
      (stoppedKernel high kind arrives fourth withStop).2 tick early (sub p (diagonal distance)) live)
    simp only [longitudinal,transverse,sub,diagonal,Prod.fst,Prod.snd] at inside ⊢
    omega
  have region (tick : Nat) (early : tick ≤ 72) :
      evolve (rule high) tick (configOr body (StoppedRelayNetwork.pending high start slots before)) =
        configOr (evolve (rule high) tick body) (StoppedRelayNetwork.pending high start slots ((before : Int)+tick)) := by
    rw [evolve_configOr_until_oppositeCorners (supported high) _ _ tick (fun n steps p q liveP liveQ near => by
      rw [StoppedRelayNetwork.evolve_pending_before high start slots before n (by omega)] at liveQ
      have left := bodyBounds n (by omega) p liveP
      have right := StoppedRelayNetwork.pending_before_bounds high start slots ((before : Int)+n) (by omega) q liveQ
      rw [startLane,show start.anchor.1 = (distance : Int) from rfl] at right
      unfold transverse at left right
      omega),StoppedRelayNetwork.evolve_pending_before high start slots before tick (by omega)]
  have around (age : Nat) (inside : age ≤ 72) : evolve (rule high) age (configOr back (configOr body (StoppedRelayNetwork.pending high start slots before))) =
      configOr (evolve (rule high) age back)
        (configOr (evolve (rule high) age body) (StoppedRelayNetwork.pending high start slots ((before : Int)+age))) := by
    rw [evolve_configOr_until (quiet high) _ _ age (fun tick early p q liveP liveQ near => by
      have left := back_bounds high input fifth distance tick p liveP
      rw [region tick (by omega)] at liveQ
      rcases Bool.or_eq_true_iff.mp liveQ with localPart | queue
      · have bound := (bodyBounds tick (by omega) q localPart).1
        unfold longitudinal at left bound
        omega
      · have usable : StoppedRelayNetwork.trace high start slots ((before : Int)+tick) q = true := by
          rw [StoppedRelayNetwork.trace_first_stop high start slots _ (by omega)]
          exact Bool.or_eq_true_iff.mpr (Or.inr queue)
        have bounds := (StoppedRelayNetwork.trace_bounds high start slots _ q usable).1
        rw [startLong] at bounds
        unfold longitudinal at left bounds
        omega),region age inside]
  change evolve (rule high) time (configOr seed (StoppedRelayNetwork.trace high start slots 0)) = _
  by_cases pre : time < before
  · have elapsed := evolve_configOr_until_oppositeCorners (supported high) seed
      (StoppedRelayNetwork.trace high start slots 0) time (fun t earlier => earlySeparate t (by omega))
    rw [elapsed,StoppedRelayNetwork.evolve_exact,Int.zero_add,plantedPrefixFrame,if_pos pre,
      before_handoff high input fifth fourth distance far time (by omega),
      MovingCutCertificate.frame_exact (near_checked high input fifth) (by rw [(localClock high input fifth).2.1]; decide),
      ReturnRelay.receiverFrame_exact,StoppedRelayNetwork.traceAt_exact]
  · let age := time-before
    have plus : time = before+age := by dsimp [age]; omega
    have room : age ≤ 72 := by omega
    have clock : (before : Int)+age = time := by omega
    have source := (evolve_add (rule high) before age (configOr seed (StoppedRelayNetwork.trace high start slots 0))).trans
      ((congrArg (evolve (rule high) age) ready).trans (around age room))
    rw [← plus,clock,back_trace,evolve_shift,
      PlanarRaster.replayFrame_exact (stoppedKernel high kind arrives fourth withStop).1 age room,
      ← StoppedRelayNetwork.pendingAt_exact] at source
    rw [source,plantedPrefixFrame,if_neg pre] <;> rfl

/-- Point query of the original source and the planted stopped stations
    through the first seam, including the remote collision. -/
def preHandoffFrame (high : Bool) (distance : Nat) (slots : List RepeatedGliderRelay.Slot)
    (fourth fifth a b c : Bool) (time : Nat) : Config :=
  plantedPrefixFrame high distance slots (inputIndex a b c) fifth fourth time

theorem preHandoffFrame_exact (high : Bool) (distance : Nat) (slots : List RepeatedGliderRelay.Slot)
    (fourth fifth a b c : Bool) (far : 128 ≤ distance) (time : Nat) (inside : time ≤ 49+4*distance) :
    evolve (rule high) time (stoppedInitial distance slots fourth fifth a b c) =
      preHandoffFrame high distance slots fourth fifth a b c time := by
  have start : (0 : Int) ≤ (stoppedSeam distance).clock := by unfold stoppedSeam; simp <;> omega
  unfold stoppedInitial
  rw [← StoppedRelayNetwork.trace_before high (stoppedSeam distance) slots 0 start]
  simpa only [preHandoffFrame,initial,nearSeed,inputIndex_seed] using
    planted_prefix high distance slots (inputIndex a b c) fifth fourth far time inside

/-- Before the remote contact, the disabled extensions only contribute
    their stationary absorbers. -/
theorem disabled_before_contact (high : Bool) (distance : Nat) (slots : List RepeatedGliderRelay.Slot)
    (fourth fifth a b c : Bool) (far : 128 ≤ distance) (time : Nat) (early : time < cutTime distance)
    (off : slots.all (fun slot => !slot.present) = true) :
    evolve (rule high) time (stoppedInitial distance slots fourth fifth a b c) =
      configOr (evolve (rule high) time (initial distance fourth fifth a b c))
        (StoppedRelayNetwork.stops (stoppedSeam distance) slots) := by
  let input := inputIndex a b c
  let anchor := stoppedSeam distance
  rw [preHandoffFrame_exact high distance slots fourth fifth a b c far time (by unfold cutTime at early; omega),
    preHandoffFrame,plantedPrefixFrame,if_pos early,StoppedRelayNetwork.traceAt_exact,
    StoppedRelayNetwork.disabled_trace high anchor slots _ off]
  have near := (localClock high input fifth).2.1
  have exactNear := MovingCutCertificate.frame_exact (near_checked high input fifth) (by rw [near]; decide) time
  have original := before_handoff high input fifth fourth distance far time (by omega)
  rw [exactNear,ReturnRelay.receiverFrame_exact] at original
  have source := original.symm
  simpa only [input,anchor,initial,nearSeed,inputIndex_seed] using
    congrArg (fun f => configOr f (StoppedRelayNetwork.stops anchor slots)) source

/-- East of the source's near tracks and prior to contact, only the
    fourth receiver can contribute to the selected point. -/
theorem receiverRead_ahead (high : Bool) (distance : Nat) (fourth fifth a b c : Bool)
    (far : 128 ≤ distance) (time : Nat) (early : time ≤ cutTime distance)
    (p : Point) (east : (distance : Int) < p.1) :
    evolve (rule high) time (initial distance fourth fifth a b c) p =
      ReturnRelay.receiverFrame distance fourth time p := by
  have split := before_handoff high (inputIndex a b c) fifth fourth distance far time early
  have notNear : evolve (rule high) time (finitePattern (nearSeed (inputIndex a b c) fifth)) p = false := by
    apply Bool.eq_false_iff.mpr
    intro live
    have bound := source_before_remote high (inputIndex a b c) fifth distance time far early p live
    omega
  rw [ReturnRelay.receiverFrame_exact] at split
  rw [show initial distance fourth fifth a b c = configOr (finitePattern (nearSeed (inputIndex a b c) fifth))
    (ReturnRelay.incomingReceiver distance fourth) by simp only [initial,nearSeed,inputIndex_seed]]
  have value := congrFun split p
  simpa only [configOr,notNear,Bool.false_or] using value

private theorem planted_indexed (high : Bool) (distance : Nat) (slots : List RepeatedGliderRelay.Slot)
    (input : Fin 8) (fifth fourth : Bool) (far : 128 ≤ distance) :
    let start := stoppedSeam distance
    let seed := configOr (finitePattern (nearSeed input fifth)) (ReturnRelay.incomingReceiver distance fourth)
    evolve (rule high) (49+4*distance) (configOr seed (StoppedRelayNetwork.trace high start slots 0)) =
      configOr (evolve (rule high) (49+4*distance) seed) (StoppedRelayNetwork.initial start slots false) := by
  let start := stoppedSeam distance
  let seed := configOr (finitePattern (nearSeed input fifth)) (ReturnRelay.incomingReceiver distance fourth)
  let time := 49+4*distance
  let kind := carrierKind input
  let arrives := fifthReaches input fifth
  have elapsed : time-cutTime distance = 72 := by dsimp [time,cutTime]; omega
  have notPre : ¬ time < cutTime distance := by omega
  have clock : (time : Int) = start.clock := rfl
  have place (cells : List Point) :
      shift (diagonal distance) (finitePattern (cells ++ if !slots.isEmpty then RelayReturnStop.stopCells else [])) =
        configOr (shift (diagonal distance) (finitePattern cells)) (StoppedRelayNetwork.firstStop start slots) := by
    rw [StoppedRelayNetwork.firstStop_at]
    cases slots <;> funext p <;> apply Bool.eq_iff_iff.mpr <;>
      simp [start,stoppedSeam,diagonal,shift,finitePattern,List.contains_iff_mem,configOr,emptyConfig]
  have startNet : StoppedRelayNetwork.initial start slots false = StoppedRelayNetwork.trace high start slots start.clock := by
    rw [StoppedRelayNetwork.trace_before high start slots start.clock (Int.le_refl _)]
    rfl
  change evolve (rule high) time (configOr seed (StoppedRelayNetwork.trace high start slots 0)) =
    configOr (evolve (rule high) time seed) (StoppedRelayNetwork.initial start slots false)
  rw [planted_prefix high distance slots input fifth fourth far time (Nat.le_refl _),
    plantedPrefixFrame,if_neg notPre,elapsed,StoppedRelayNetwork.pendingAt_exact]
  dsimp only
  rw [← PlanarRaster.replayFrame_exact (stoppedKernel high kind arrives fourth (!slots.isEmpty)).1 72 (Nat.le_refl _),
    PlanarRaster.checksEvolution_sound (stoppedKernel high kind arrives fourth (!slots.isEmpty)).1,
    place,relay_exact high input fifth fourth distance far,back_trace,startNet,clock,
    StoppedRelayNetwork.trace_first_stop high start slots start.clock (Int.le_refl _)]
  funext p
  simp only [configOr,Bool.or_assoc,kind,arrives,start]

/-- The original source hands off at its usual time with all the stopped
    slots already assembled. This holds for every source input assignment. -/
theorem stopped_handoff (high : Bool) (distance : Nat) (slots : List RepeatedGliderRelay.Slot)
    (fourth fifth a b c : Bool) (far : 128 ≤ distance) :
    evolve (rule high) (49+4*distance) (stoppedInitial distance slots fourth fifth a b c) =
      configOr (evolve (rule high) (49+4*distance) (initial distance fourth fifth a b c))
        (StoppedRelayNetwork.initial (stoppedSeam distance) slots false) := by
  have start : (0 : Int) ≤ (stoppedSeam distance).clock := by unfold stoppedSeam; simp <;> omega
  unfold stoppedInitial
  rw [← StoppedRelayNetwork.trace_before high (stoppedSeam distance) slots 0 start]
  simpa only [initial,nearSeed,inputIndex_seed] using planted_indexed high distance slots (inputIndex a b c) fifth fourth far

/-- Relative center of the output window at each of the four phases. -/
def center (phase : Fin 4) : Point := if phase.val < 2 then (-10,-7) else (-9,-7)

def outputPhase (phase : Fin 4) : List Point :=
  (farPieces 2 true true).flatMap (fun piece => piece.phaseCells phase)

def outputCenter (distance cycles : Nat) (phase : Fin 4) : Point :=
  add (diagonal ((distance : Int)+cycles)) (center phase)

private def wanted (stream : Fin 3) (fifth fourth : Bool) : Bool := (stream == 2) && fifth && fourth

private def window (phase : Fin 4) : List Point :=
  (List.finRange 3).flatMap fun x => (List.finRange 3).map fun y =>
    add (center phase) ((x.val : Int)-1,(y.val : Int)-1)

private theorem window_complete (phase : Fin 4) (site : Point) (near : within 1 (center phase) site) :
    site ∈ window phase := by
  let x : Fin 3 := ⟨(site.1-(center phase).1+1).toNat,by omega⟩
  let y : Fin 3 := ⟨(site.2-(center phase).2+1).toNat,by omega⟩
  have present (i : Fin 3) : i ∈ List.finRange 3 := List.mem_ofFn.mpr ⟨i,rfl⟩
  apply List.mem_flatMap.mpr
  refine ⟨x,present x,List.mem_map.mpr ⟨y,present y,?_⟩⟩
  apply Prod.ext <;> simp only [x,y,add,Prod.fst,Prod.snd] <;> omega

private theorem phaseReading (high : Bool) (stream : Fin 3) (fifth fourth : Bool) (cycle : Nat) (phase : Fin 4)
    (site : Point) (near : within 1 (center phase) site) :
    evolve (rule high) (72+(4*cycle+phase)) (finitePattern (contact stream fifth fourth))
      (PeriodicPiece.view forward cycle site) = (wanted stream fifth fourth && finitePattern (outputPhase phase) site) := by
  have check : ∀ (stream : Fin 3) (fifth fourth : Bool) (phase : Fin 4),
      (window phase).all (fun p => (farPlan stream fifth fourth).checkedPhaseProbe phase p forward
        (wanted stream fifth fourth && finitePattern (outputPhase phase) p)) = true := by decide +kernel
  exact MovingCutCertificate.checkedPhaseProbe_exact (remoteKernel high stream fifth fourth).1
    phase.isLt (List.all_eq_true.mp (check stream fifth fourth phase) site (window_complete phase site near)) cycle

private def receding (cert : MovingCutCertificate) : Bool := cert.pieces.any fun part => part.piece.drift == (-1,-1)

private theorem receding_geometry (stream : Fin 3) (fifth fourth : Bool) :
    let cert := farPlan stream fifth fourth
    if receding cert then
      wanted stream fifth fourth = false ∧ cert.support.all (fun p => decide (longitudinal p ≤ -21)) = true
    else cert.pieces.all (fun item => (item.piece.drift == forward) &&
      (List.range 4).all (fun phase => (item.phaseCells phase).all (fun p => decide (-55 ≤ longitudinal p)))) = true := by
  have table : ∀ (stream : Fin 3) (fifth fourth : Bool),
      let cert := farPlan stream fifth fourth
      if receding cert then
        wanted stream fifth fourth = false ∧ cert.support.all (fun p => decide (longitudinal p ≤ -21)) = true
      else cert.pieces.all (fun item => (item.piece.drift == forward) &&
        (List.range 4).all (fun phase => (item.phaseCells phase).all (fun p => decide (-55 ≤ longitudinal p)))) = true := by
    decide +kernel
  exact table stream fifth fourth

private theorem nonreceding_bound (high : Bool) (stream : Fin 3) (fifth fourth : Bool) (time distance : Nat)
    (forwardOnly : receding (farPlan stream fifth fourth) = false) (site : Point)
    (live : evolve (rule high) time (shift (diagonal distance) (finitePattern (farPlan stream fifth fourth).support)) site = true) :
    2*(distance : Int)+2*(time/4 : Nat)-55 ≤ longitudinal site := by
  let cert := farPlan stream fifth fourth
  have split : time = 4*(time/4)+time%4 := by omega
  have before := MovingCutCertificate.evolve_checked_cells (remoteKernel high stream fifth fourth).1
    (time/4) (time%4) (by change time%4 < 4; omega)
  have finish : evolve (rule high) 72 (finitePattern (contact stream fifth fourth)) = finitePattern cert.support :=
    PlanarRaster.checksEvolution_sound (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (remoteKernel high stream fifth fourth).1).1).1
  change evolve (rule high) (72+(4*(time/4)+time%4)) _ = _ at before
  rw [evolve_add,finish,← split] at before
  rw [evolve_shift,before] at live
  obtain ⟨item,used,active⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp live)
  obtain ⟨p,base,geometry⟩ := List.mem_map.mp active
  have shapes := receding_geometry stream fifth fourth
  simp only [forwardOnly,Bool.false_eq_true,if_false] at shapes
  obtain ⟨drift,range⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp shapes item used)
  have rest := List.all_eq_true.mp range (time%4) (List.mem_range.mpr (by omega : time%4 < 4))
  have low := of_decide_eq_true (List.all_eq_true.mp rest p base)
  rw [beq_iff_eq.mp drift] at geometry
  have hx := congrArg Prod.fst geometry
  have hy := congrArg Prod.snd geometry
  simp only [PeriodicPiece.view,PeriodicPiece.displacement,forward,add,sub,diagonal,Prod.fst,Prod.snd,
    Int.mul_one] at hx hy
  unfold longitudinal at low ⊢
  omega

private theorem want_actual (input : Fin 8) (fifth fourth : Bool) :
    wanted (carrierKind input) (fifthReaches input fifth) fourth = (flag input && fifth && fourth) := by
  have truth : ∀ (i : Fin 8) (fifth fourth : Bool),
      wanted (carrierKind i) (fifthReaches i fifth) fourth = (flag i && fifth && fourth) := by decide +kernel
  exact truth input fifth fourth

/-- Complete forward-traveling part of the five-input cut. The backsliding
    branches have no forward tracks. -/
def forwardPhase (input : Fin 8) (fifth fourth : Bool) (phase : Fin 4) : List Point :=
  let cert := farPlan (carrierKind input) (fifthReaches input fifth) fourth
  if receding cert then [] else cert.pieces.flatMap (fun item => item.phaseCells phase)

theorem forwardPort (input : Fin 8) (fifth fourth : Bool) (phase : Fin 4) :
    if flag input && fifth && fourth then
      forwardPhase input fifth fourth phase = outputPhase phase
    else
      (forwardPhase input fifth fourth phase).all (fun p => decide (-2 ≤ transverse p)) = true := by
  have shapes : ∀ (i : Fin 8) (fifth fourth : Bool) (phase : Fin 4),
      if flag i && fifth && fourth then
        forwardPhase i fifth fourth phase = outputPhase phase
      else (forwardPhase i fifth fourth phase).all (fun p => decide (-2 ≤ transverse p)) = true := by decide +kernel
  exact shapes input fifth fourth phase

private theorem forward_after (high : Bool) (input : Fin 8) (fifth fourth : Bool) (distance cycle : Nat) (phase : Fin 4)
    (straight : receding (farPlan (carrierKind input) (fifthReaches input fifth) fourth) = false) :
    let cert := farPlan (carrierKind input) (fifthReaches input fifth) fourth
    evolve (rule high) (4*cycle+phase) (shift (diagonal distance) (finitePattern cert.support)) =
      shift (diagonal ((distance : Int)+cycle)) (finitePattern (forwardPhase input fifth fourth phase)) := by
  dsimp only
  let stream := carrierKind input
  let arrives := fifthReaches input fifth
  let cert := farPlan stream arrives fourth
  have checked := (remoteKernel high stream arrives fourth).1
  have finish : evolve (rule high) 72 (finitePattern (contact stream arrives fourth)) = finitePattern cert.support :=
    PlanarRaster.checksEvolution_sound (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
  have reading := MovingCutCertificate.evolve_checked_cells checked cycle phase phase.isLt
  change evolve (rule high) (72+(4*cycle+(phase : Nat))) _ = finitePattern (cert.translatedLayer cycle phase) at reading
  rw [evolve_add,finish] at reading
  change evolve (rule high) _ (shift (diagonal distance) (finitePattern cert.support)) = _
  rw [evolve_shift,reading]
  have destination : diagonal ((distance : Int)+cycle) = add (diagonal distance) (diagonal cycle) := rfl
  rw [destination,shift_add]
  apply congrArg (shift (diagonal distance))
  unfold forwardPhase
  simp only [straight,Bool.false_eq_true,if_false]
  change finitePattern (cert.translatedLayer cycle phase) =
    shift (diagonal cycle) (finitePattern (cert.pieces.flatMap (fun item => item.phaseCells phase)))
  rw [← translate_finitePattern]
  apply congrArg finitePattern
  unfold MovingCutCertificate.translatedLayer
  rw [List.map_flatMap]
  have geometry := receding_geometry stream arrives fourth
  change (if receding cert then _ else _) at geometry
  have move : receding cert = false := straight
  simp only [move,Bool.false_eq_true,if_false] at geometry
  have equal (item : PeriodicPieceCertificate) (used : item ∈ cert.pieces) :
      (item.phaseCells phase).map (PeriodicPiece.view item.piece.drift cycle) =
        (item.phaseCells phase).map (fun p => add p (diagonal cycle)) := by
    have direction := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp geometry item used)).1
    rw [direction]
    simp [PeriodicPiece.view,PeriodicPiece.displacement,forward,diagonal]
  generalize selected : cert.pieces = pieces at equal ⊢
  clear selected
  induction pieces with
  | nil => rfl
  | cons head tail ih =>
    rw [List.flatMap_cons,List.flatMap_cons,equal head List.mem_cons_self,ih (fun item mem => equal item (List.mem_cons_of_mem _ mem))]

private theorem indexed_front (high : Bool) (input : Fin 8) (fifth fourth : Bool) (distance : Nat) (far : 128 ≤ distance) :
    ∃ rear : Config, DiagonalBound (2*(distance : Int)-21) rear ∧
      ((flag input && fifth && fourth) = true → DiagonalBound 13 rear) ∧
      ∀ (cycle : Nat) (phase : Fin 4),
        evolve (rule high) (49+4*distance+(4*cycle+phase))
          (configOr (finitePattern (nearSeed input fifth)) (ReturnRelay.incomingReceiver distance fourth)) =
        configOr (evolve (rule high) (4*cycle+phase) rear)
          (shift (diagonal ((distance : Int)+cycle)) (finitePattern (forwardPhase input fifth fourth phase))) := by
  let stream := carrierKind input
  let arrives := fifthReaches input fifth
  let cert := farPlan stream arrives fourth
  let old := evolve (rule high) 72 (backAt high input fifth distance)
  let front := shift (diagonal distance) (finitePattern cert.support)
  have past : DiagonalBound 13 old := back_bounds high input fifth distance 72
  have carry := receding_geometry stream arrives fourth
  by_cases reverse : receding cert = true
  · change (if receding cert then _ else _) at carry
    simp only [reverse,if_pos (rfl : true = true)] at carry
    obtain ⟨off,bands⟩ := carry
    change wanted (carrierKind input) (fifthReaches input fifth) fourth = false at off
    rw [want_actual] at off
    refine ⟨configOr old front,?_,?_,?_⟩
    · intro site live
      rcases Bool.or_eq_true_iff.mp live with left | right
      · have bound := past site left
        omega
      · have here : sub site (diagonal distance) ∈ cert.support := List.contains_iff_mem.mp right
        have bound := of_decide_eq_true (List.all_eq_true.mp bands _ here)
        simp only [longitudinal,sub,diagonal,Prod.fst,Prod.snd] at bound ⊢
        omega
    · rw [off]
      intro impossible
      cases impossible
    · intro cycle phase
      rw [evolve_add,relay_exact high input fifth fourth distance far]
      have none : forwardPhase input fifth fourth phase = [] := by
        unfold forwardPhase
        change (if receding cert then [] else _) = []
        simp [reverse]
      rw [none]
      funext site
      simp [configOr,shift,finitePattern,old,front,cert,stream,arrives]
  · have straight : receding cert = false := Bool.eq_false_iff.mpr reverse
    refine ⟨old,fun site live => ?_,fun _ => past,?_⟩
    · have bound := past site live
      omega
    · intro cycle phase
      rw [evolve_add,relay_exact high input fifth fourth distance far]
      change evolve (rule high) _ (configOr old front) = _
      rw [evolve_configOr_diagonalFront (rule high) (supported high) past _ (fun tick early site live => by
        have range := nonreceding_bound high stream arrives fourth tick distance straight site live
        omega),forward_after high input fifth fourth distance cycle phase straight]

/-- A physical handoff exposes all forward tracks, including the false
    branch bypasses, and a separately evolving trailing configuration. -/
theorem exportFront (high : Bool) (distance : Nat) (fourth fifth a b c : Bool) (far : 128 ≤ distance) :
    ∃ rear : Config, DiagonalBound (2*(distance : Int)-21) rear ∧
      ((a && b && c && fifth && fourth) = true → DiagonalBound 13 rear) ∧
      ∀ (cycle : Nat) (phase : Fin 4),
        evolve (rule high) (49+4*distance+(4*cycle+phase)) (initial distance fourth fifth a b c) =
        configOr (evolve (rule high) (4*cycle+phase) rear)
          (shift (diagonal ((distance : Int)+cycle)) (finitePattern (forwardPhase (inputIndex a b c) fifth fourth phase))) := by
  simpa only [nearSeed,inputIndex_seed,inputIndex_flag] using
    indexed_front high (inputIndex a b c) fifth fourth distance far

/-- Three independently certified pieces at the five-input output cut.
    Bounds describe isolated evolution, including all four clock phases. -/
structure OutputCut (high : Bool) (distance : Nat) (payload : Bool) where
  rear : Config
  retreat : Config
  bypass : Config
  rearBound : ∀ t, DiagonalBound 13 (evolve (rule high) t rear)
  retreatBounds : ∀ (t : Nat) p, evolve (rule high) t retreat p = true →
    4*(distance : Int)-110 ≤ 2*longitudinal p+t ∧ 2*longitudinal p+t ≤ 4*(distance : Int)-40
  bypassBounds : ∀ (t : Nat) p, evolve (rule high) t bypass p = true →
    4*(distance : Int)-113 ≤ 2*longitudinal p-t ∧ -2 ≤ transverse p
  directions : retreat = emptyConfig ∨ (payload = false ∧ bypass = emptyConfig)
  trueBypass : payload = true → bypass = emptyConfig

private theorem empty_after (high : Bool) (t : Nat) : evolve (rule high) t emptyConfig = emptyConfig := by
  induction t with
  | zero => rfl
  | succ n ih => rw [evolve,ih,step_empty _ (quiet high)]

private theorem far_layer (high : Bool) (stream : Fin 3) (fifth fourth : Bool) (distance time : Nat) :
    let cert := farPlan stream fifth fourth
    evolve (rule high) time (shift (diagonal distance) (finitePattern cert.support)) =
      shift (diagonal distance) (finitePattern (cert.translatedLayer (time/4) (time%4))) := by
  dsimp only
  have verified := (remoteKernel high stream fifth fourth).1
  have ready : evolve (rule high) 72 (finitePattern (contact stream fifth fourth)) =
      finitePattern (farPlan stream fifth fourth).support :=
    PlanarRaster.checksEvolution_sound (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp verified).1).1
  have moved := MovingCutCertificate.evolve_checked_cells verified (time/4) (time%4) (by change time%4 < 4; omega)
  change evolve (rule high) (72+(4*(time/4)+time%4)) _ = _ at moved
  rw [evolve_add,ready,show 4*(time/4)+time%4 = time by omega] at moved
  rw [evolve_shift,moved]

/-- The old source tracks, after the original handoff, at a given age. -/
def rearFrame (high : Bool) (input : Fin 8) (fifth : Bool) (distance time : Nat) : Config :=
  finitePattern (layer (backwards (nearPlan high input fifth))
    (cyclesAt high input fifth distance+(72+time)/4) ((72+time)%4))

/-- The distant source outputs in a common clock, before any local return
    collision back at the original source. -/
def frontFrame (input : Fin 8) (fifth fourth : Bool) (distance time : Nat) : Config :=
  let cert := farPlan (carrierKind input) (fifthReaches input fifth) fourth
  shift (diagonal distance) (finitePattern (cert.translatedLayer (time/4) (time%4)))

private theorem rearFrame_exact (high : Bool) (input : Fin 8) (fifth : Bool) (distance time : Nat) :
    evolve (rule high) time (evolve (rule high) 72 (backAt high input fifth distance)) =
      rearFrame high input fifth distance time := by
  rw [← evolve_add,back_trace,rearFrame]

theorem rearFrame_longitudinal (high : Bool) (input : Fin 8) (fifth : Bool) (distance age : Nat) :
    DiagonalBound 13 (rearFrame high input fifth distance age) := by
  rw [← rearFrame_exact high input fifth distance age,← evolve_add]
  exact back_bounds high input fifth distance (72+age)

private theorem retreat_flight_lane (high : Bool) (stream : Fin 3) (fifth fourth : Bool) (distance time : Nat)
    (back : receding (farPlan stream fifth fourth) = true) (site : Point)
    (live : evolve (rule high) time (shift (diagonal distance) (finitePattern (farPlan stream fifth fourth).support)) site = true) :
    4*(distance : Int)-110 ≤ 2*longitudinal site+time ∧ 2*longitudinal site+time ≤ 4*(distance : Int)-40 ∧
      -3 ≤ transverse site := by
  have table : ∀ (k : Fin 3) (a b : Bool),
      let cert := farPlan k a b
      if receding cert then cert.pieces.all (fun item => (item.piece.drift == (-1,-1)) &&
        (List.range 4).all (fun phase => (item.phaseCells phase).all (fun p =>
          decide (-110 ≤ 2*longitudinal p+phase ∧ 2*longitudinal p+phase ≤ -40 ∧ -3 ≤ transverse p)))) = true
      else True := by decide +kernel
  have shapes := table stream fifth fourth
  simp only [back,if_pos (rfl : true = true)] at shapes
  have moved := far_layer high stream fifth fourth distance time
  dsimp only at moved
  rw [moved] at live
  obtain ⟨item,kept,cells⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp live)
  obtain ⟨p,used,position⟩ := List.mem_map.mp cells
  obtain ⟨direction,coordinates⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp shapes item kept)
  have h := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp coordinates (time%4) (List.mem_range.mpr (by omega))) p used)
  rw [beq_iff_eq.mp direction] at position
  have x := congrArg Prod.fst position
  have y := congrArg Prod.snd position
  simp only [PeriodicPiece.view,PeriodicPiece.displacement,add,sub,diagonal,Prod.fst,Prod.snd,
    Int.mul_neg,Int.mul_one] at x y
  unfold longitudinal transverse at h ⊢
  omega

private theorem indexed_cut (high : Bool) (input : Fin 8) (fifth fourth : Bool) (distance : Nat) (far : 128 ≤ distance) :
    ∃ cut : OutputCut high distance (flag input && fifth && fourth),
      (receding (farPlan (carrierKind input) (fifthReaches input fifth) fourth) = false → cut.retreat = emptyConfig) ∧
      (∀ t, evolve (rule high) t cut.rear = rearFrame high input fifth distance t) ∧
      (∀ t, receding (farPlan (carrierKind input) (fifthReaches input fifth) fourth) = false →
        evolve (rule high) t cut.bypass =
          (if flag input && fifth && fourth then emptyConfig else frontFrame input fifth fourth distance t)) ∧
      evolve (rule high) (49+4*distance)
        (configOr (finitePattern (nearSeed input fifth)) (ReturnRelay.incomingReceiver distance fourth)) =
      configOr cut.rear (configOr cut.retreat (configOr cut.bypass
        (if flag input && fifth && fourth then shift (diagonal distance) (finitePattern (outputPhase 0)) else emptyConfig))) := by
  let stream := carrierKind input
  let arrives := fifthReaches input fifth
  let cert := farPlan stream arrives fourth
  let old := evolve (rule high) 72 (backAt high input fifth distance)
  let localPort := shift (diagonal distance) (finitePattern cert.support)
  let active := flag input && fifth && fourth
  have oldBound (t : Nat) : DiagonalBound 13 (evolve (rule high) t old) := by
    rw [show old = evolve (rule high) 72 (backAt high input fifth distance) from rfl,← evolve_add]
    exact back_bounds high input fifth distance (72+t)
  have split := relay_exact high input fifth fourth distance far
  change evolve (rule high) _ _ = configOr old localPort at split
  have inactive (t : Nat) (p : Point) (live : evolve (rule high) t emptyConfig p = true) : False := by
    rw [empty_after] at live
    cases live
  by_cases back : receding cert = true
  · have status := receding_geometry stream arrives fourth
    change (if receding cert then _ else _) at status
    simp only [back,if_pos (rfl : true = true)] at status
    have off : active = false := by
      have h := status.1
      change wanted (carrierKind input) (fifthReaches input fifth) fourth = false at h
      simpa only [want_actual,active] using h
    let cut : OutputCut high distance active :=
      ⟨old,localPort,emptyConfig,oldBound,fun t p live => by
          obtain ⟨lo,hi,_⟩ := retreat_flight_lane high stream arrives fourth distance t back p live
          exact ⟨lo,hi⟩,
        fun t p live => False.elim (inactive t p live),Or.inr ⟨off,rfl⟩,fun _ => rfl⟩
    have incompatible (no : receding cert = false) : False := by
      rw [back] at no
      cases no
    refine ⟨cut,fun no => (incompatible no).elim,rearFrame_exact high input fifth distance,
      fun _ no => (incompatible no).elim,?_⟩
    rw [split]
    change configOr old localPort = configOr old (configOr localPort (configOr emptyConfig
      (if active then _ else _)))
    rw [off]
    funext p
    simp [configOr,emptyConfig]
  · have plain : receding cert = false := Bool.eq_false_iff.mpr back
    by_cases on : active = true
    · let cut : OutputCut high distance active :=
        ⟨old,emptyConfig,emptyConfig,oldBound,fun t p live => False.elim (inactive t p live),
          fun t p live => False.elim (inactive t p live),Or.inl rfl,fun _ => rfl⟩
      refine ⟨cut,fun _ => rfl,rearFrame_exact high input fifth distance,?_,?_⟩
      · intro t _
        change evolve (rule high) t emptyConfig = if active then _ else _
        simp only [empty_after,on,if_pos (rfl : true = true),if_true]
      rw [split]
      have exactPhase := forward_after high input fifth fourth distance 0 0 plain
      change evolve (rule high) (4*0+0) localPort = _ at exactPhase
      simp only [Nat.mul_zero,Nat.add_zero,Fin.val_zero,evolve,Int.natCast_zero,Int.add_zero] at exactPhase
      have shape := forwardPort input fifth fourth 0
      change (if active then _ else _) at shape
      simp only [on,if_pos (rfl : true = true)] at shape
      change localPort = shift (diagonal distance) (finitePattern (forwardPhase input fifth fourth 0)) at exactPhase
      change configOr old localPort = configOr old (configOr emptyConfig (configOr emptyConfig
        (if active then _ else _)))
      rw [on,exactPhase,shape]
      rfl
    · have off : active = false := Bool.eq_false_iff.mpr on
      have bound (t : Nat) (p : Point) (live : evolve (rule high) t localPort p = true) :
          4*(distance : Int)-113 ≤ 2*longitudinal p-t ∧ -2 ≤ transverse p := by
        have longitudinalBound := nonreceding_bound high stream arrives fourth t distance plain p live
        refine ⟨by omega,?_⟩
        let phase : Fin 4 := ⟨t%4,by omega⟩
        have elapsed : t = 4*(t/4)+(phase : Nat) := by dsimp [phase]; omega
        rw [elapsed] at live
        have moved := forward_after high input fifth fourth distance (t/4) phase plain
        dsimp only at moved
        rw [moved] at live
        have shape := forwardPort input fifth fourth phase
        change (if active then _ else _) at shape
        simp only [off,Bool.false_eq_true,if_false] at shape
        have member := List.contains_iff_mem.mp live
        have lane := of_decide_eq_true (List.all_eq_true.mp shape _ member)
        simp only [diagonal,transverse,sub,Prod.fst,Prod.snd] at lane ⊢
        omega
      let cut : OutputCut high distance active :=
        ⟨old,emptyConfig,localPort,oldBound,fun t p live => False.elim (inactive t p live),
          bound,Or.inl rfl,fun yes => by rw [off] at yes; cases yes⟩
      refine ⟨cut,fun _ => rfl,rearFrame_exact high input fifth distance,?_,?_⟩
      · intro t _
        change evolve (rule high) t localPort = if active then _ else _
        simp only [off,Bool.false_eq_true,if_false]
        exact far_layer high stream arrives fourth distance t
      rw [split]
      change configOr old localPort = configOr old (configOr emptyConfig (configOr localPort
        (if active then _ else _)))
      rw [off]
      funext p
      simp [configOr,emptyConfig]

/-- The fine cut retains both the direction of the residual carrier and
    the low rear envelope needed to add receivers before the original run. -/
theorem outputCut (high : Bool) (distance : Nat) (fourth fifth a b c : Bool) (far : 128 ≤ distance) :
    ∃ cut : OutputCut high distance (a && b && c && fifth && fourth),
      evolve (rule high) (49+4*distance) (initial distance fourth fifth a b c) =
      configOr cut.rear (configOr cut.retreat (configOr cut.bypass
        (if a && b && c && fifth && fourth then shift (diagonal distance) (finitePattern (outputPhase 0)) else emptyConfig))) := by
  rw [← inputIndex_flag a b c]
  obtain ⟨cut,_,_,_,decoded⟩ := indexed_cut high (inputIndex a b c) fifth fourth distance far
  exact ⟨cut,by simpa only [initial,nearSeed,inputIndex_seed] using decoded⟩

/-- Whether the source emits a separate backward-traveling residual at
    its output cut. -/
def hasRetreat (fourth fifth a b c : Bool) : Bool :=
  let index := inputIndex a b c
  receding (farPlan (carrierKind index) (fifthReaches index fifth) fourth)

/-- The stationary source remainder and the returning carrier with
    diagonal anchor forty. The earlier backward tracks are omitted. -/
def normalizedRetreat (high : Bool) (input : Fin 8) (fifth : Bool) : List Point :=
  let arrival := farPlan (carrierKind input) (fifthReaches input fifth) true
  if receding arrival then
    ((nearPlan high input fifth).pieces.filter (fun part => part.piece.drift == (0,0))).flatMap
      (fun part => part.phaseCells 0) ++ arrival.support.map (fun p => add p (40,40))
  else []

/-- The return front reaches the fixed reference layout after this many
    generations from the source seam. -/
def retreatDelay (distance : Nat) : Nat := 4*(distance-40)

structure RetreatHandoff (high : Bool) (distance : Nat) (seed : List Point) where
  rear : Config
  retreat : Config
  west : Config
  rearBound : ∀ t, DiagonalBound 13 (evolve (rule high) t rear)
  retreatBounds : ∀ (t : Nat) p, evolve (rule high) t retreat p = true →
    4*(distance : Int)-110 ≤ 2*longitudinal p+t ∧
      2*longitudinal p+t ≤ 4*(distance : Int)-40 ∧ -3 ≤ transverse p
  westBounds : ∀ (t : Nat) p, evolve (rule high) t west p = true →
    p.1 ≤ 60-2*(distance : Int)-(t/4 : Nat) ∧ longitudinal p ≤ 13
  normalize : evolve (rule high) (retreatDelay distance) (configOr rear retreat) =
    configOr (finitePattern seed) west

private theorem separate_retreat (high : Bool) (distance : Nat) (far : 128 ≤ distance) (rear retreat : Config)
    (oldBound : ∀ t, DiagonalBound 13 (evolve (rule high) t rear))
    (backBound : ∀ (t : Nat) p, evolve (rule high) t retreat p = true →
      4*(distance : Int)-110 ≤ 2*longitudinal p+t)
    (time : Nat) (early : time ≤ retreatDelay distance) :
    evolve (rule high) time (configOr rear retreat) =
      configOr (evolve (rule high) time rear) (evolve (rule high) time retreat) := by
  apply evolve_configOr_until (quiet high)
  intro tick before p q liveP liveQ near
  have lo := oldBound tick p liveP
  have hi := backBound tick q liveQ
  unfold retreatDelay at early
  unfold longitudinal at lo hi
  omega

theorem RetreatHandoff.before_normalize {high : Bool} {distance : Nat} {seed : List Point}
    (handoff : RetreatHandoff high distance seed) (far : 128 ≤ distance)
    (time : Nat) (early : time ≤ retreatDelay distance) :
    evolve (rule high) time (configOr handoff.rear handoff.retreat) =
      configOr (evolve (rule high) time handoff.rear) (evolve (rule high) time handoff.retreat) :=
  separate_retreat high distance far _ _ handoff.rearBound (fun t p live => (handoff.retreatBounds t p live).1)
    time early

private def stayTracks (cert : MovingCutCertificate) : List PeriodicPieceCertificate :=
  cert.pieces.filter fun item => item.piece.drift == (0,0)

private def westTracks (cert : MovingCutCertificate) : List PeriodicPieceCertificate :=
  cert.pieces.filter fun item => item.piece.drift == (-1,-1)

private theorem rear_shape : ∀ (high : Bool) (input : Fin 8) (fifth : Bool),
    (nearPlan high input fifth).pieces.all (fun item =>
      (item.piece.drift == forward) || (item.piece.drift == (0,0)) || (item.piece.drift == (-1,-1))) = true := by
  decide +kernel

private theorem back_partition (high : Bool) (input : Fin 8) (fifth : Bool) (cycles : Nat) :
    let cert := nearPlan high input fifth
    finitePattern (layer (backwards cert) cycles 0) =
      configOr (finitePattern ((stayTracks cert).flatMap fun item => item.phaseCells 0))
        (finitePattern (layer (westTracks cert) cycles 0)) := by
  let cert := nearPlan high input fifth
  have exclude : ∀ item ∈ cert.pieces, item.piece.drift ≠ forward →
      item.piece.drift = (0,0) ∨ item.piece.drift = (-1,-1) := by
    intro item kept no
    have drift := List.all_eq_true.mp (rear_shape high input fifth) item kept
    simpa only [Bool.or_eq_true_iff,beq_iff_eq,no,false_or] using drift
  have stay (item : PeriodicPieceCertificate) (zero : item.piece.drift = (0,0)) (base : Point) :
      PeriodicPiece.view item.piece.drift cycles base = base := by
    rw [zero]
    apply Prod.ext <;> simp [PeriodicPiece.view,PeriodicPiece.displacement,add]
  change finitePattern (layer (backwards cert) cycles 0) = _
  funext p
  apply Bool.eq_iff_iff.mpr
  simp only [finitePattern,List.contains_iff_mem,configOr,Bool.or_eq_true_iff,backwards,stayTracks,westTracks,
    layer,List.mem_flatMap,List.mem_filter,List.mem_map,beq_iff_eq,Bool.not_eq_true']
  constructor
  · rintro ⟨item,⟨kept,no⟩,base,phase,rfl⟩
    have different : item.piece.drift ≠ forward := by
      intro eq
      have impossible : (true : Bool) = false := (beq_iff_eq.mpr eq).symm.trans no
      cases impossible
    rcases exclude item kept different with zero | west
    · exact Or.inl ⟨item,⟨kept,zero⟩,by rwa [stay item zero]⟩
    · exact Or.inr ⟨item,⟨kept,west⟩,base,phase,rfl⟩
  · rintro (⟨item,⟨kept,zero⟩,phase⟩ | ⟨item,⟨kept,west⟩,base,phase,same⟩)
    · exact ⟨item,⟨kept,by simp [zero,forward]⟩,p,phase,stay item zero p⟩
    · exact ⟨item,⟨kept,by simp [west,forward]⟩,base,phase,same⟩

private def westAt (high : Bool) (input : Fin 8) (fifth : Bool) (cycles : Nat) : Config :=
  evolve (rule high) (4*cycles)
    (overlay ((westTracks (nearPlan high input fifth)).map fun item => finitePattern item.piece.cells))

private theorem west_trace (high : Bool) (input : Fin 8) (fifth : Bool) (cycles time : Nat) :
    evolve (rule high) time (westAt high input fifth cycles) =
      finitePattern (layer (westTracks (nearPlan high input fifth)) (cycles+time/4) (time%4)) := by
  rw [westAt,← evolve_add]
  have period := (localClock high input fifth).2.1
  have elapsed : 4*cycles+time = (nearPlan high input fifth).period*(cycles+time/4)+time%4 := by
    rw [period]
    omega
  rw [elapsed]
  exact MovingCutCertificate.evolve_subtracks_cells (near_checked high input fifth) List.filter_sublist _ _
    (by rw [period]; omega)

/-- The old westbound tracks, evaluated at an age relative to the
    normalized collision cut. -/
def westFrame (high : Bool) (input : Fin 8) (fifth : Bool) (distance age : Nat) : Config :=
  let n := cyclesAt high input fifth distance+(72+retreatDelay distance)/4
  finitePattern (layer (westTracks (nearPlan high input fifth)) (n+age/4) (age%4))

private theorem west_bounds (high : Bool) (input : Fin 8) (fifth : Bool) (cycles time : Nat) (p : Point)
    (live : evolve (rule high) time (westAt high input fifth cycles) p = true) :
    p.1 ≤ 6-(cycles : Int)-(time/4 : Nat) ∧ longitudinal p ≤ 13 := by
  have table : ∀ (high : Bool) (input : Fin 8) (fifth : Bool),
      (westTracks (nearPlan high input fifth)).all (fun item =>
        (List.range 4).all (fun phase => (item.phaseCells phase).all (fun q =>
          decide (q.1 ≤ 6 ∧ longitudinal q ≤ 13)))) = true := by decide +kernel
  rw [west_trace] at live
  obtain ⟨item,kept,atPhase⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp live)
  obtain ⟨base,listed,rfl⟩ := List.mem_map.mp atPhase
  have rows := List.all_eq_true.mp (table high input fifth) item kept
  have bound := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp rows _ (List.mem_range.mpr (by omega : time%4 < 4))) base listed)
  have direction := beq_iff_eq.mp (List.mem_filter.mp kept).2
  rw [direction]
  simp only [PeriodicPiece.view,PeriodicPiece.displacement,add,longitudinal,Prod.fst,Prod.snd,
    Int.mul_neg,Int.mul_one] at bound ⊢
  omega

private theorem retreat_aligned (high : Bool) (stream : Fin 3) (arrives : Bool) (distance : Nat)
    (far : 128 ≤ distance) (back : receding (farPlan stream arrives true) = true) :
    let cert := farPlan stream arrives true
    evolve (rule high) (retreatDelay distance) (shift (diagonal distance) (finitePattern cert.support)) =
      finitePattern (cert.support.map fun p => add p (40,40)) := by
  let cert := farPlan stream arrives true
  have table : ∀ (stream : Fin 3) (arrives : Bool),
      let cert := farPlan stream arrives true
      if receding cert then cert.pieces.all (fun item =>
        (item.piece.drift == (-1,-1)) && (item.phaseCells 0 == item.piece.cells)) = true else True := by
    decide +kernel
  have rows := table stream arrives
  simp only [back,if_pos (rfl : true = true)] at rows
  change evolve (rule high) (retreatDelay distance) (shift (diagonal distance) (finitePattern cert.support)) = _
  rw [far_layer]
  have phase : retreatDelay distance % 4 = 0 := by unfold retreatDelay; omega
  have cycles : retreatDelay distance / 4 = distance-40 := by unfold retreatDelay; omega
  rw [phase,cycles]
  have position (base p : Point) :
      PeriodicPiece.view (-1,-1) (distance-40) base = sub p (diagonal distance) ↔ add base (40,40) = p := by
    simp only [Prod.ext_iff,PeriodicPiece.view,PeriodicPiece.displacement,add,sub,diagonal,Prod.fst,Prod.snd,
      Int.mul_neg,Int.mul_one]
    omega
  funext p
  apply Bool.eq_iff_iff.mpr
  simp only [shift,finitePattern,List.contains_iff_mem,MovingCutCertificate.translatedLayer,
    MovingCutCertificate.support,List.mem_map,List.mem_flatMap]
  constructor
  · rintro ⟨item,kept,base,present,atSite⟩
    obtain ⟨direction,first⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp rows item kept)
    rw [beq_iff_eq.mp direction] at atSite
    rw [beq_iff_eq.mp first] at present
    exact ⟨base,⟨item,kept,present⟩,(position base p).mp atSite⟩
  · rintro ⟨base,⟨item,kept,present⟩,atSite⟩
    obtain ⟨direction,first⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp rows item kept)
    refine ⟨item,kept,base,?_,?_⟩
    · rwa [beq_iff_eq.mp first]
    · rw [beq_iff_eq.mp direction]
      exact (position base p).mpr atSite

/-- An actual retreating source reaches the normalized collision with
    its westbound tracks already separated. The distance can be arbitrary. -/
theorem retreatHandoff (high : Bool) (distance : Nat) (fourth fifth a b c : Bool)
    (far : 128 ≤ distance) (present : hasRetreat fourth fifth a b c = true) :
    (a && b && c && fifth && fourth) = false ∧
      ∃ cut : RetreatHandoff high distance (normalizedRetreat high (inputIndex a b c) fifth),
        (∀ t, evolve (rule high) t cut.rear = rearFrame high (inputIndex a b c) fifth distance t) ∧
        (∀ t, evolve (rule high) t cut.retreat = frontFrame (inputIndex a b c) fifth fourth distance t) ∧
        (∀ t, evolve (rule high) t cut.west = westFrame high (inputIndex a b c) fifth distance t) ∧
        evolve (rule high) (49+4*distance) (initial distance fourth fifth a b c) =
          configOr cut.rear cut.retreat := by
  let input := inputIndex a b c
  have four : fourth = true := by
    have no : ∀ (input : Fin 8) (fifth : Bool),
        receding (farPlan (carrierKind input) (fifthReaches input fifth) false) = false := by decide +kernel
    cases fourth
    · change receding (farPlan (carrierKind input) (fifthReaches input fifth) false) = true at present
      rw [no] at present
      cases present
    · rfl
  subst fourth
  let stream := carrierKind input
  let arrives := fifthReaches input fifth
  let cert := farPlan stream arrives true
  have back : receding cert = true := present
  have inactive := receding_geometry stream arrives true
  change (if receding cert then _ else _) at inactive
  simp only [back,if_pos (rfl : true = true)] at inactive
  have off := inactive.1
  rw [want_actual,inputIndex_flag] at off
  refine ⟨off,?_⟩
  let old := evolve (rule high) 72 (backAt high input fifth distance)
  let localPort := shift (diagonal distance) (finitePattern cert.support)
  let delay := retreatDelay distance
  let n := cyclesAt high input fifth distance+(72+delay)/4
  have past (t : Nat) : DiagonalBound 13 (evolve (rule high) t old) := by
    rw [show old = evolve (rule high) 72 (backAt high input fifth distance) from rfl,← evolve_add]
    exact back_bounds high input fifth distance (72+t)
  have coming (t : Nat) (p : Point) (live : evolve (rule high) t localPort p = true) :
      4*(distance : Int)-110 ≤ 2*longitudinal p+t ∧
        2*longitudinal p+t ≤ 4*(distance : Int)-40 ∧ -3 ≤ transverse p :=
    retreat_flight_lane high stream arrives true distance t back p live
  have enough : 2*distance-54 ≤ n := by
    have clock := (localClock high input fifth).2.2
    dsimp [n,cyclesAt,delay,retreatDelay]
    omega
  let west := westAt high input fifth n
  have permanent (t : Nat) (p : Point) (live : evolve (rule high) t west p = true) :
      p.1 ≤ 60-2*(distance : Int)-(t/4 : Nat) ∧ longitudinal p ≤ 13 := by
    have point := west_bounds high input fifth n t p live
    exact ⟨by omega,point.2⟩
  have phase : (72+delay)%4 = 0 := by dsimp [delay,retreatDelay]; omega
  have static : evolve (rule high) delay old =
      configOr (finitePattern ((stayTracks (nearPlan high input fifth)).flatMap fun item => item.phaseCells 0)) west := by
    rw [show old = evolve (rule high) 72 (backAt high input fifth distance) from rfl,← evolve_add,back_trace,phase]
    change finitePattern (layer (backwards (nearPlan high input fifth)) n 0) = _
    have motion := west_trace high input fifth n 0
    simp only [evolve,Nat.zero_div,Nat.add_zero,Nat.zero_mod] at motion
    change west = _ at motion
    rw [motion]
    exact back_partition high input fifth n
  have aligned := retreat_aligned high stream arrives distance far back
  change evolve (rule high) delay localPort = _ at aligned
  have normalize : evolve (rule high) delay (configOr old localPort) =
      configOr (finitePattern (normalizedRetreat high input fifth)) west := by
    rw [separate_retreat high distance far old localPort past (fun t p live => (coming t p live).1)
      delay (Nat.le_refl _),static,aligned]
    unfold normalizedRetreat
    change _ = configOr (finitePattern (if receding cert then _ else _)) west
    simp only [back,if_pos (rfl : true = true),if_true]
    funext p
    apply Bool.eq_iff_iff.mpr
    simp only [configOr,Bool.or_eq_true_iff,finitePattern,List.contains_iff_mem,List.mem_append,stayTracks]
    exact or_right_comm
  refine ⟨⟨old,localPort,west,past,coming,permanent,normalize⟩,
    rearFrame_exact high input fifth distance,far_layer high stream arrives true distance,
    west_trace high input fifth n,?_⟩
  simpa only [initial,nearSeed,inputIndex_seed] using relay_exact high (inputIndex a b c) fifth true distance far

theorem outputCut_noRetreat_frames (high : Bool) (distance : Nat) (fourth fifth a b c : Bool) (far : 128 ≤ distance)
    (quietReturn : hasRetreat fourth fifth a b c = false) :
    ∃ cut : OutputCut high distance (a && b && c && fifth && fourth), cut.retreat = emptyConfig ∧
      (∀ t, evolve (rule high) t cut.rear = rearFrame high (inputIndex a b c) fifth distance t) ∧
      (∀ t, evolve (rule high) t cut.bypass =
        (if a && b && c && fifth && fourth then emptyConfig else frontFrame (inputIndex a b c) fifth fourth distance t)) ∧
      evolve (rule high) (49+4*distance) (initial distance fourth fifth a b c) =
      configOr cut.rear (configOr cut.bypass
        (if a && b && c && fifth && fourth then shift (diagonal distance) (finitePattern (outputPhase 0)) else emptyConfig)) := by
  rw [← inputIndex_flag a b c]
  obtain ⟨cut,clear,rear,bypass,decoded⟩ := indexed_cut high (inputIndex a b c) fifth fourth distance far
  have noReturn := clear quietReturn
  refine ⟨cut,noReturn,rear,fun t => bypass t quietReturn,?_⟩
  rw [noReturn] at decoded
  simpa only [initial,nearSeed,inputIndex_seed] using decoded

theorem outputCut_noRetreat (high : Bool) (distance : Nat) (fourth fifth a b c : Bool) (far : 128 ≤ distance)
    (quietReturn : hasRetreat fourth fifth a b c = false) :
    ∃ cut : OutputCut high distance (a && b && c && fifth && fourth), cut.retreat = emptyConfig ∧
      evolve (rule high) (49+4*distance) (initial distance fourth fifth a b c) =
      configOr cut.rear (configOr cut.bypass
        (if a && b && c && fifth && fourth then shift (diagonal distance) (finitePattern (outputPhase 0)) else emptyConfig)) := by
  obtain ⟨cut,clear,_,_,decoded⟩ := outputCut_noRetreat_frames high distance fourth fifth a b c far quietReturn
  exact ⟨cut,clear,decoded⟩

/-- All source pieces outside the normalized return collision fit this band. -/
def sourceCoreBand (high : Bool) : TransverseBand := if high then ⟨-17,6⟩ else ⟨-24,24⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 180000000 in
private theorem nearBand_check : ∀ (high : Bool) (input : Fin 8) (fifth : Bool),
    (nearBox fifth).checksContained high (nearPlan high input fifth).cut (nearSeed input fifth)
      (fun p => decide ((sourceCoreBand high).contains p)) = true ∧
    MovingCutCertificate.tracksFit (nearPlan high input fifth).pieces 4 (sourceCoreBand high) = true := by
  decide +kernel

private theorem nearBand (high : Bool) (input : Fin 8) (fifth : Bool) (time : Nat) :
    (sourceCoreBand high).Bounded (evolve (rule high) time (finitePattern (nearSeed input fifth))) := by
  let cert := nearPlan high input fifth
  intro p live
  by_cases first : time ≤ cert.cut
  · exact of_decide_eq_true (PlanarRaster.checksContained_sound (nearBand_check high input fifth).1 time first p live)
  · let cycles := (time-cert.cut)/4
    let phase := (time-cert.cut)%4
    have every : cert.period = 4 := (localClock high input fifth).2.1
    have elapsed : time = cert.cut+(cert.period*cycles+phase) := by rw [every]; dsimp [cycles,phase]; omega
    have inFour : phase < 4 := by dsimp [phase]; omega
    rw [elapsed,MovingCutCertificate.evolve_checked_cells (near_checked high input fifth) cycles phase
      (by rw [every]; exact inFour)] at live
    exact MovingCutCertificate.layer_bounded inFour (nearBand_check high input fifth).2 p live

private theorem oldBand (high : Bool) (input : Fin 8) (fifth : Bool) (distance age : Nat) :
    (sourceCoreBand high).Bounded (evolve (rule high) age (backAt high input fifth distance)) := by
  rw [back_trace]
  exact MovingCutCertificate.layer_bounded (by omega)
    (MovingCutCertificate.tracksFit_sublist List.filter_sublist (nearBand_check high input fifth).2)

theorem rearFrame_band (high : Bool) (input : Fin 8) (fifth : Bool) (distance age : Nat) :
    (sourceCoreBand high).Bounded (rearFrame high input fifth distance age) := by
  rw [← rearFrame_exact high input fifth distance age,← evolve_add]
  exact oldBand high input fifth distance (72+age)

theorem westFrame_band (high : Bool) (input : Fin 8) (fifth : Bool) (distance age : Nat) :
    (sourceCoreBand high).Bounded (westFrame high input fifth distance age) := by
  unfold westFrame
  exact MovingCutCertificate.layer_bounded (by omega)
    (MovingCutCertificate.tracksFit_sublist List.filter_sublist (nearBand_check high input fifth).2)

private theorem incomingBand (high fourth : Bool) (distance time : Nat) :
    (sourceCoreBand high).Bounded (evolve (rule high) time (ReturnRelay.incomingReceiver distance fourth)) := by
  rw [ReturnRelay.receiverFrame_exact,ReturnRelay.receiverFrame]
  apply TransverseBand.Bounded.shiftDiagonal
  intro p live
  cases fourth
  · simp [finitePattern] at live
  · let phase : Fin 4 := ⟨time%4,by omega⟩
    have check : ∀ (high : Bool) (phase : Fin 4),
        (ReturnRelay.receiverTravel.phaseCells phase).all (fun q => decide ((sourceCoreBand high).contains q)) = true := by
      decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp (check high phase) p (List.contains_iff_mem.mp live))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 160000000 in
private theorem contactBand_check : ∀ (high : Bool) (kind : Fin 3) (arrives fourth withStop : Bool),
    farRaster.checksContained high 72 (stoppedContact kind arrives fourth withStop)
      (fun p => decide ((sourceCoreBand high).contains p)) = true := by
  decide +kernel

private theorem contactBand (high : Bool) (kind : Fin 3) (arrives fourth withStop : Bool)
    (age : Nat) (early : age ≤ 72) :
    (sourceCoreBand high).Bounded (evolve (rule high) age (finitePattern (stoppedContact kind arrives fourth withStop))) := by
  intro p live
  exact of_decide_eq_true (PlanarRaster.checksContained_sound
    (contactBand_check high kind arrives fourth withStop) age early p live)

theorem frontFrame_band (high : Bool) (input : Fin 8) (fifth fourth : Bool) (distance age : Nat) :
    (sourceCoreBand high).Bounded (frontFrame input fifth fourth distance age) := by
  have checked : ∀ (high : Bool) (kind : Fin 3) (arrives fourth : Bool),
      MovingCutCertificate.tracksFit (farPlan kind arrives fourth).pieces 4 (sourceCoreBand high) = true := by
    decide +kernel
  unfold frontFrame
  apply TransverseBand.Bounded.shiftDiagonal
  exact MovingCutCertificate.layer_bounded (by omega) (checked high _ _ _)

theorem sourcePrefix_band (high : Bool) (distance : Nat) (fourth fifth a b c : Bool) (far : 128 ≤ distance)
    (time : Nat) (early : time ≤ 49+4*distance) :
    (sourceCoreBand high).Bounded (evolve (rule high) time (initial distance fourth fifth a b c)) := by
  let input := inputIndex a b c
  change (sourceCoreBand high).Bounded (evolve (rule high) time
    (configOr (finitePattern (guardedSeed a b c ++ if fifth then fifthSeed else [])) (ReturnRelay.incomingReceiver distance fourth)))
  rw [← inputIndex_seed a b c]
  change (sourceCoreBand high).Bounded (evolve (rule high) time
    (configOr (finitePattern (nearSeed input fifth)) (ReturnRelay.incomingReceiver distance fourth)))
  by_cases before : time ≤ cutTime distance
  · rw [before_handoff high input fifth fourth distance far time before]
    exact (nearBand high input fifth time).union (incomingBand high fourth distance time)
  · let age := time-cutTime distance
    have elapsed : time = cutTime distance+age := by dsimp [age]; omega
    have room : age ≤ 72 := by dsimp [age,cutTime]; omega
    rw [elapsed,relay_prefix high input fifth fourth distance far age room]
    have channel := (contactBand high (carrierKind input) (fifthReaches input fifth) fourth false age room)
    simp only [stoppedContact,Bool.false_eq_true,if_false,List.append_nil] at channel
    exact (oldBand high input fifth distance age).union (channel.shiftDiagonal distance)

/-- Before the source seam, the source code fits its fixed corridor and
    stations fit the usual relay corridor, including during grafting. -/
theorem stoppedPrefix_band (high : Bool) (distance : Nat) (slots : List RepeatedGliderRelay.Slot)
    (fourth fifth a b c : Bool) (time : Nat) (early : time ≤ 49+4*distance) :
    (⟨min (sourceCoreBand high).lo (-6*(slots.length : Int)-4),(sourceCoreBand high).hi⟩ :
      TransverseBand).Bounded (preHandoffFrame high distance slots fourth fifth a b c time) := by
  let start := stoppedSeam distance
  let input := inputIndex a b c
  let profile : TransverseBand := ⟨min (sourceCoreBand high).lo (-6*(slots.length : Int)-4),(sourceCoreBand high).hi⟩
  have lane : transverse start.anchor = 0 := by simp [start,stoppedSeam,transverse]
  have surround {p : Point} (core : (sourceCoreBand high).contains p) : profile.contains p :=
    TransverseBand.weaken (Int.min_le_left _ _) (Int.le_refl _) core
  have network {p : Point} (inside : RepeatedGliderRelay.lowerBand start slots ≤ transverse p ∧
      transverse p ≤ RepeatedGliderRelay.upperBand start) : profile.contains p := by
    have top : (-1 : Int) ≤ (sourceCoreBand high).hi := by cases high <;> decide
    have lo := Int.min_le_right (sourceCoreBand high).lo (-6*(slots.length : Int)-4)
    simp only [RepeatedGliderRelay.lowerBand,RepeatedGliderRelay.upperBand,lane,Int.zero_sub] at inside
    change min (sourceCoreBand high).lo (-6*(slots.length : Int)-4) ≤ transverse p ∧
      transverse p ≤ (sourceCoreBand high).hi
    omega
  intro p live
  unfold preHandoffFrame plantedPrefixFrame at live
  dsimp only at live
  by_cases before : time < cutTime distance
  · rw [if_pos before] at live
    rcases Bool.or_eq_true_iff.mp live with source | rest
    · rcases Bool.or_eq_true_iff.mp source with near | fourthRx
      · rw [← MovingCutCertificate.frame_exact (near_checked high input fifth)
          (by rw [(localClock high input fifth).2.1]; decide) time] at near
        exact surround (nearBand high input fifth time p near)
      · rw [← ReturnRelay.receiverFrame_exact high] at fourthRx
        exact surround (incomingBand high fourth distance time p fourthRx)
    · rw [StoppedRelayNetwork.traceAt_exact] at rest
      exact network (StoppedRelayNetwork.trace_band high start slots _ p rest)
  · rw [if_neg before] at live
    let age := time-cutTime distance
    have room : age ≤ 72 := by dsimp [age,cutTime]; omega
    rcases Bool.or_eq_true_iff.mp live with rear | rest
    · rw [← back_trace high input fifth distance age] at rear
      exact surround (oldBand high input fifth distance age p rear)
    · rcases Bool.or_eq_true_iff.mp rest with localContact | pending
      · rw [← PlanarRaster.replayFrame_exact (stoppedKernel high (carrierKind input) (fifthReaches input fifth)
          fourth (!slots.isEmpty)).1 age room] at localContact
        exact surround ((contactBand high (carrierKind input) (fifthReaches input fifth)
          fourth (!slots.isEmpty) age room).shiftDiagonal distance p localContact)
      · rw [StoppedRelayNetwork.pendingAt_exact] at pending
        exact network (StoppedRelayNetwork.pending_band high start slots _ p pending)

/-- Without a separate retreat, both source pieces keep their certified
    periodic trajectories after the distant seam. -/
theorem sourceClear_exact (high : Bool) (distance : Nat) (fourth fifth a b c : Bool) (far : 128 ≤ distance)
    (clear : hasRetreat fourth fifth a b c = false) (time : Nat) :
    evolve (rule high) (49+4*distance+time) (initial distance fourth fifth a b c) =
      configOr (rearFrame high (inputIndex a b c) fifth distance time)
        (frontFrame (inputIndex a b c) fifth fourth distance time) := by
  let input := inputIndex a b c
  let stream := carrierKind input
  let arrives := fifthReaches input fifth
  let old := evolve (rule high) 72 (backAt high input fifth distance)
  let front := shift (diagonal distance) (finitePattern (farPlan stream arrives fourth).support)
  have hand : evolve (rule high) (49+4*distance) (initial distance fourth fifth a b c) = configOr old front := by
    simpa only [initial,nearSeed,inputIndex_seed] using relay_exact high (inputIndex a b c) fifth fourth distance far
  have past : DiagonalBound 13 old := back_bounds high input fifth distance 72
  rw [evolve_add,hand,evolve_configOr_diagonalFront (rule high) (supported high) past time (fun t early p live => by
    have span := nonreceding_bound high stream arrives fourth t distance clear p live
    omega),rearFrame_exact high input fifth distance time,far_layer high stream arrives fourth distance time]
  rfl

private theorem window_longitudinal (phase : Fin 4) (base : Point) (near : within 1 (center phase) base) :
    -21+↑(((phase : Nat)+1)/2 : Nat) < longitudinal base := by
  have small := phase.isLt
  unfold center at near
  unfold longitudinal
  split at near <;> omega

private theorem indexed_window (high : Bool) (input : Fin 8) (fifth fourth : Bool) (distance cycle : Nat) (phase : Fin 4)
    (far : 128 ≤ distance) :
    agreeWithin 1 (outputCenter distance cycle phase)
      (evolve (rule high) (49+4*distance+(4*cycle+phase))
        (configOr (finitePattern (nearSeed input fifth)) (ReturnRelay.incomingReceiver distance fourth)))
      (fun p => (flag input && fifth && fourth) &&
        shift (diagonal ((distance : Int)+cycle)) (finitePattern (outputPhase phase)) p) := by
  let stream := carrierKind input
  let arrives := fifthReaches input fifth
  let cert := farPlan stream arrives fourth
  let old := evolve (rule high) 72 (backAt high input fifth distance)
  let front := shift (diagonal distance) (finitePattern cert.support)
  let time := 4*cycle+(phase : Nat)
  have past : DiagonalBound 13 old := back_bounds high input fifth distance 72
  rw [evolve_add,relay_exact high input fifth fourth distance far]
  change agreeWithin 1 _ (evolve (rule high) time (configOr old front)) _
  intro p near
  let base := sub p (diagonal ((distance : Int)+cycle))
  have close : within 1 (center phase) base := by
    simp only [base,outputCenter,diagonal,add,sub,Prod.fst,Prod.snd] at near ⊢
    omega
  have target := window_longitudinal phase base close
  have height : longitudinal p = 2*(distance : Int)+2*(cycle : Int)+longitudinal base := by
    simp only [base,longitudinal,sub,diagonal,Prod.fst,Prod.snd]
    omega
  have carry := receding_geometry stream arrives fourth
  by_cases reverse : receding cert = true
  · change (if receding cert then _ else _) at carry
    simp only [reverse,if_pos (rfl : true = true)] at carry
    obtain ⟨empty,rightBound⟩ := carry
    change wanted (carrierKind input) (fifthReaches input fifth) fourth = false at empty
    rw [want_actual] at empty
    have cap : DiagonalBound (2*(distance : Int)-21) (configOr old front) := by
      intro site live
      rcases Bool.or_eq_true_iff.mp live with left | right
      · have leftBound := past site left
        omega
      · have here : sub site (diagonal distance) ∈ cert.support := List.contains_iff_mem.mp right
        have bound := of_decide_eq_true (List.all_eq_true.mp rightBound _ here)
        simp only [longitudinal,sub,diagonal,Prod.fst,Prod.snd] at bound ⊢
        omega
    simp only [empty,Bool.false_and]
    apply Bool.eq_false_iff.mpr
    intro live
    have attained := (cap.evolve (supported high) time) p live
    unfold time at attained
    omega
  · have positive : receding cert = false := Bool.eq_false_iff.mpr reverse
    have apart (tick : Nat) (early : tick < time) (site : Point) (live : evolve (rule high) tick front site = true) :
        13+↑((tick+1)/2 : Nat)+4 ≤ longitudinal site := by
      have left := nonreceding_bound high stream arrives fourth tick distance positive site live
      omega
    rw [evolve_configOr_diagonalFront (rule high) (supported high) past time apart]
    have noBack : evolve (rule high) time old p = false := by
      apply Bool.eq_false_iff.mpr
      intro alive
      have reached := (past.evolve (supported high) time) _ alive
      unfold time at reached
      omega
    simp only [configOr,noBack,Bool.false_or]
    have finish : evolve (rule high) 72 (finitePattern (contact stream arrives fourth)) = finitePattern cert.support :=
      PlanarRaster.checksEvolution_sound (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp (remoteKernel high stream arrives fourth).1).1).1
    have observed := phaseReading high stream arrives fourth cycle phase base close
    change evolve (rule high) (72+time) _ _ = _ at observed
    rw [evolve_add,finish] at observed
    have position : PeriodicPiece.view forward cycle base = sub p (diagonal distance) := by
      apply Prod.ext <;> simp [PeriodicPiece.view,PeriodicPiece.displacement,base,diagonal,forward,add,sub] <;> omega
    rw [position] at observed
    change _ = (wanted (carrierKind input) (fifthReaches input fifth) fourth && _) at observed
    rw [want_actual] at observed
    simpa [front,evolve_shift,shift,base] using observed

/-- The five-input chain exports a complete glider or an empty window at
    every later phase. The distance between source and relay is unbounded. -/
theorem outputWindow (caRule : Rule) (supportedRule : caRule = life ∨ caRule = highLife)
    (distance cycle : Nat) (phase : Fin 4) (fourth fifth a b c : Bool) (far : 128 ≤ distance) :
    agreeWithin 1 (outputCenter distance cycle phase)
      (evolve caRule (49+4*distance+(4*cycle+phase)) (initial distance fourth fifth a b c))
      (fun p => (a && b && c && fifth && fourth) &&
        shift (diagonal ((distance : Int)+cycle)) (finitePattern (outputPhase phase)) p) := by
  have lifeAnswer := indexed_window false (inputIndex a b c) fifth fourth distance cycle phase far
  have highAnswer := indexed_window true (inputIndex a b c) fifth fourth distance cycle phase far
  simp only [nearSeed,inputIndex_seed,inputIndex_flag] at lifeAnswer highAnswer
  rcases supportedRule with rfl | rfl
  · exact lifeAnswer
  · exact highAnswer

def outputMarker (distance cycle : Nat) : Point := add (diagonal ((distance : Int)+cycle)) (-9,-7)

theorem outputMarker_and (caRule : Rule) (supportedRule : caRule = life ∨ caRule = highLife)
    (distance cycle : Nat) (fourth fifth a b c : Bool) (far : 128 ≤ distance) :
    evolve caRule (49+4*distance+4*cycle) (initial distance fourth fifth a b c) (outputMarker distance cycle) =
      (a && b && c && fifth && fourth) := by
  have near : within 1 (outputCenter distance cycle 0) (outputMarker distance cycle) := by
    change within 1 ((distance : Int)+cycle-10,(distance : Int)+cycle-7)
      ((distance : Int)+cycle-9,(distance : Int)+cycle-7)
    omega
  have observed := outputWindow caRule supportedRule distance cycle 0 fourth fifth a b c far _ near
  have offset : sub (outputMarker distance cycle) (diagonal ((distance : Int)+cycle)) = (-9,-7) := by
    apply Prod.ext <;> simp [diagonal,outputMarker,add,sub] <;> omega
  have live : finitePattern (outputPhase 0) (-9,-7) = true := by decide +kernel
  simpa only [Fin.val_zero,Nat.add_zero,shift,offset,live,Bool.and_true] using observed

theorem outputMarker_requires_five (caRule : Rule) (supportedRule : caRule = life ∨ caRule = highLife)
    (distance cycle : Nat) (far : 128 ≤ distance) :
    ¬ SlotDegree (Index := Fin 5) 4 (fun input : Fin 5 → Bool =>
      evolve caRule (49+4*distance+4*cycle) (initial distance (input 4) (input 3) (input 0) (input 1) (input 2))
        (outputMarker distance cycle)) := by
  have truth : (fun input : Fin 5 → Bool =>
      evolve caRule (49+4*distance+4*cycle) (initial distance (input 4) (input 3) (input 0) (input 1) (input 2))
        (outputMarker distance cycle)) = (fun input => ([0,1,2,3,4] : List (Fin 5)).all input) := by
    funext input
    rw [outputMarker_and caRule supportedRule _ _ _ _ _ _ _ far]
    simp [Bool.and_assoc]
  rw [truth]
  exact slotDegree_all_lower [0,1,2,3,4] (by decide) 4 (by decide)

end CVLab.GuardedGliderOutput.FiveInput
