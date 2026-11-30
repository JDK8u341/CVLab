import CVLab.RepeatedGliderRelay

namespace CVLab.RelayReturnStop

open RepeatedGliderRelay

private abbrev rule := PlanarRaster.rasterRule

/-- A reflected diagonal eater placed behind the normalized relay contact. -/
def stopCells : List Point := diagonalEater.map fun p => (-11-p.2,-4-p.1)

def stoppedGate (payload receiver : Bool) : List Point :=
  stopCells ++ (if payload then (glider false).piece.cells else []) ++
    (if receiver then (glider true).piece.cells else [])

private def box : PlanarRaster := ⟨(-22,-15),54,49⟩

private def shiftedLead (anchor : Point) : List Point := (glider false).piece.cells.map (fun p => add p anchor)

private theorem decoded (anchor : Point) :
    finitePattern (stopCells ++ shiftedLead anchor) = configOr (finitePattern stopCells) (signal anchor) := by
  unfold signal
  rw [← translate_finitePattern]
  funext p
  apply Bool.eq_iff_iff.mpr
  simp [configOr,finitePattern,shiftedLead,List.contains_iff_mem,List.mem_append]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 120000000 in
private theorem checked : ∀ high : Bool,
    box.checksEvolution high 1 stopCells stopCells = true ∧
    box.checksEvolution high 71 (stoppedGate true true) (stopCells ++ shiftedLead (15,21)) = true ∧
    box.checksEvolution high 136 (stoppedGate false true) stopCells = true ∧
    box.checksEvolution high 136 (stoppedGate true false) (stopCells ++ shiftedLead (34,34)) = true := by
  decide +kernel

theorem stopStill (high : Bool) : step (rule high) (finitePattern stopCells) = finitePattern stopCells :=
  PlanarRaster.checksEvolution_sound (checked high).1

/-- A successful contact hands off the usual carrier and restores the eater. -/
theorem pass (high : Bool) :
    evolve (rule high) 71 (finitePattern (stoppedGate true true)) =
      configOr (finitePattern stopCells) (signal (15,21)) :=
  (PlanarRaster.checksEvolution_sound (checked high).2.1).trans (decoded (15,21))

/-- When the forward carrier is absent, the unused receiver is absorbed. -/
theorem absorb (high : Bool) :
    evolve (rule high) 136 (finitePattern (stoppedGate false true)) = finitePattern stopCells :=
  PlanarRaster.checksEvolution_sound (checked high).2.2.1

/-- When the receiver is absent, the original forward carrier passes the eater. -/
theorem bypass (high : Bool) :
    evolve (rule high) 136 (finitePattern (stoppedGate true false)) =
      configOr (finitePattern stopCells) (orbit false (0,0) 136) := by
  rw [PlanarRaster.checksEvolution_sound (checked high).2.2.2,decoded]
  rfl

theorem stopBounds (p : Point) (live : finitePattern stopCells p = true) :
    -9 ≤ transverse p ∧ transverse p ≤ -7 ∧ -28 ≤ longitudinal p ∧ longitudinal p ≤ -22 := by
  have checked : stopCells.all (fun p => decide
    (-9 ≤ transverse p ∧ transverse p ≤ -7 ∧ -28 ≤ longitudinal p ∧ longitudinal p ≤ -22)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked p (List.contains_iff_mem.mp live))

private def returnFrame (high : Bool) (tick : Nat) : Config :=
  (box.replay high tick (box.encode (stoppedGate false true))).elim emptyConfig box.read

private theorem returnFrame_exact (high : Bool) (tick : Nat) (inside : tick ≤ 136) :
    evolve (rule high) tick (finitePattern (stoppedGate false true)) = returnFrame high tick := by
  have agrees := (checked high).2.2.1
  unfold PlanarRaster.checksEvolution at agrees
  obtain ⟨⟨fits,_⟩,accepted⟩ := Bool.and_eq_true_iff.mp agrees |>.imp Bool.and_eq_true_iff.mp id
  obtain ⟨mid,seen⟩ := box.replay_prefix high inside (beq_iff_eq.mp accepted)
  have walk := box.replay_exact high tick _ _ seen
  rw [box.encode_exact _ (fun p mem => of_decide_eq_true (List.all_eq_true.mp fits p mem))] at walk
  simpa only [returnFrame,seen,Option.elim_some] using walk

/-- A single returning receiver, with signed flight before the local
    replay and a stationary shape after it. -/
def returnAt (high : Bool) : Bool → Int → Config
  | false, _ => finitePattern stopCells
  | true, clock => if clock < 0 then configOr (finitePattern stopCells) (orbit true (0,0) clock)
    else if clock < 136 then returnFrame high clock.toNat else finitePattern stopCells

theorem returnAt_before (high present : Bool) (clock : Int) (early : clock ≤ 0) :
    returnAt high present clock = configOr (finitePattern stopCells)
      (if present then orbit true (0,0) clock else emptyConfig) := by
  cases present
  · funext p
    simp [returnAt,configOr,emptyConfig]
  · by_cases strict : clock < 0
    · simp [returnAt,strict]
    · have atZero : clock = 0 := by omega
      subst clock
      have frame := returnFrame_exact high 0 (by decide)
      have atStart : returnAt high true 0 = returnFrame high 0 := rfl
      rw [atStart,← frame,orbit_zero]
      funext p
      apply Bool.eq_iff_iff.mpr
      simp [evolve,configOr,stoppedGate,finitePattern,shift,sub,List.contains_iff_mem]

private theorem returnAt_local (high : Bool) (clock : Int) (positive : 0 ≤ clock) (inside : clock < 136) :
    returnAt high true clock = evolve (rule high) clock.toNat (finitePattern (stoppedGate false true)) := by
  simp only [returnAt,if_neg (show ¬ clock < 0 by omega),if_pos inside]
  exact (returnFrame_exact high _ (by omega)).symm

theorem returnAt_step (high present : Bool) (clock : Int) :
    step (rule high) (returnAt high present clock) = returnAt high present (clock+1) := by
  cases present
  · exact stopStill high
  · by_cases early : clock < 0
    · rw [returnAt_before high true clock (by omega),returnAt_before high true (clock+1) (by omega)]
      simp only [if_true]
      have supported : rule high = life ∨ rule high = highLife := by
        cases high
        · exact Or.inl rfl
        · exact Or.inr rfl
      rw [step_configOr_longitudinal (rule high) supported (by decide : (-22 : Int)+4 ≤ 40) _ _
        (fun p live => (stopBounds p live).2.2.2) (fun p live => by
          have h := (orbit_geometry true (0,0) clock p live).2.2.1
          simp only [longitudinal,Prod.fst,Prod.snd] at h ⊢
          omega),stopStill,orbit_step]
    · by_cases inside : clock < 136
      · rw [returnAt_local high clock (by omega) inside]
        have addOne : (clock+1).toNat = clock.toNat+1 := by omega
        by_cases next : clock+1 < 136
        · rw [returnAt_local high (clock+1) (by omega) next,addOne]
          rfl
        · change evolve (rule high) (clock.toNat+1) (finitePattern (stoppedGate false true)) = _
          rw [show clock.toNat+1 = 136 by omega,absorb]
          simp [returnAt,next,show ¬ clock+1 < 0 by omega]
      · simp [returnAt,early,inside,show ¬ clock+1 < 0 by omega,show ¬ clock+1 < 136 by omega,stopStill]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 120000000 in
private theorem shape_checked : ∀ high : Bool, box.checksContained high 136 (stoppedGate false true)
    (fun p => decide (-9 ≤ transverse p ∧ transverse p ≤ -6 ∧ -28 ≤ longitudinal p)) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 150000000 in
private theorem velocity_checked : ∀ (high : Bool) (block : Fin 3),
    box.checksContainedFrom high (130+2*block.val) 2 (stoppedGate false true) (fun p => decide
      (2*longitudinal p+(130+2*(block.val : Int)) ≤ 100 ∧
        (transverse p ≤ -7 ∨ 89 ≤ 2*longitudinal p+(130+2*(block.val : Int))+2))) = true := by
  decide +kernel

private theorem free_approach (high : Bool) (tick : Nat) (early : tick ≤ 131) :
    evolve (rule high) tick (finitePattern (stoppedGate false true)) =
      configOr (finitePattern stopCells) (orbit true (0,0) tick) := by
  induction tick with
  | zero =>
    have frame := returnAt_local high 0 (by decide) (by decide)
    simpa only [frame,if_true] using returnAt_before high true 0 (by decide)
  | succ n ih =>
    have supported : rule high = life ∨ rule high = highLife := by
      cases high
      · exact Or.inl rfl
      · exact Or.inr rfl
    rw [evolve,ih (by omega),step_configOr_longitudinal (rule high) supported (by decide : (-22 : Int)+4 ≤ -18) _ _
      (fun p live => (stopBounds p live).2.2.2) (fun p live => by
        have h := (orbit_geometry true (0,0) n p live).2.2.1
        simp only [longitudinal,Prod.fst,Prod.snd] at h ⊢
        omega),stopStill,orbit_step,Int.natCast_succ]

private theorem returnAt_approach (high : Bool) (clock : Int) (early : clock ≤ 131) :
    returnAt high true clock = configOr (finitePattern stopCells) (orbit true (0,0) clock) := by
  by_cases negative : clock < 0
  · simpa using returnAt_before high true clock (by omega)
  · rw [returnAt_local high clock (by omega) (by omega),free_approach high clock.toNat (by omega),
      show (clock.toNat : Int) = clock by omega]

/-- Support and signed clock bounds through approach, absorption, and
    rest. Only the returning part can meet the edge of the next lane. -/
theorem returnAt_bounds (high present : Bool) (clock : Int) (p : Point) (live : returnAt high present clock p = true) :
    (-9 ≤ transverse p ∧ transverse p ≤ -6) ∧ -28 ≤ longitudinal p ∧
      (longitudinal p ≤ -22 ∨ 2*longitudinal p+clock ≤ 102) ∧
      (transverse p ≤ -7 ∨ 87 ≤ 2*longitudinal p+clock) := by
  have resting (alive : finitePattern stopCells p = true) :
      (-9 ≤ transverse p ∧ transverse p ≤ -6) ∧ -28 ≤ longitudinal p ∧
        (longitudinal p ≤ -22 ∨ 2*longitudinal p+clock ≤ 102) ∧
        (transverse p ≤ -7 ∨ 87 ≤ 2*longitudinal p+clock) := by
    have ⟨low,high,west,east⟩ := stopBounds p alive
    exact ⟨⟨low,by omega⟩,west,Or.inl east,Or.inl high⟩
  cases present
  · exact resting live
  · by_cases early : clock ≤ 131
    · rw [returnAt_approach high clock early] at live
      rcases Bool.or_eq_true_iff.mp live with stop | fly
      · exact resting stop
      · have geo := orbit_geometry true (0,0) clock p fly
        simp only [if_true,transverse,longitudinal,Prod.fst,Prod.snd] at geo ⊢
        omega
    · by_cases inside : clock < 136
      · rw [returnAt_local high clock (by omega) inside] at live
        have base := of_decide_eq_true (PlanarRaster.checksContained_sound (shape_checked high)
          clock.toNat (by omega) p live)
        let b : Fin 3 := ⟨(clock.toNat-130)/2,by omega⟩
        have near : clock.toNat-(130+2*b.val) ≤ 2 := by dsimp [b]; omega
        have time : clock.toNat = (130+2*b.val)+(clock.toNat-(130+2*b.val)) := by dsimp [b]; omega
        rw [time] at live
        have speed := of_decide_eq_true (PlanarRaster.checksContainedFrom_sound (velocity_checked high b)
          _ near p live)
        dsimp [b] at speed
        omega
      · have stay : returnAt high true clock = finitePattern stopCells := by
          simp [returnAt,show ¬ clock < 0 by omega,inside]
        exact resting (stay ▸ live)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 85000000 in
private theorem restoration_checked : ∀ high : Bool,
    box.checksEvolution high 135 (stoppedGate false true) stopCells = true ∧
    box.checksReading high 134 (stoppedGate false true) (-13,-5) true = true := by
  decide +kernel

theorem returnAt_restored (high present : Bool) (clock : Int) (late : 135 ≤ clock) :
    returnAt high present clock = finitePattern stopCells := by
  cases present
  · rfl
  · by_cases now : clock < 136
    · have atLast : clock = 135 := by omega
      subst clock
      rw [returnAt_local high 135 (by decide) (by decide)]
      exact PlanarRaster.checksEvolution_sound (restoration_checked high).1
    · simp [returnAt,now,show ¬ clock < 0 by omega]

theorem returning134 (high : Bool) : returnAt high true 134 (-13,-5) = true ∧ finitePattern stopCells (-13,-5) = false := by
  rw [returnAt_local high 134 (by decide) (by decide)]
  exact ⟨PlanarRaster.checksReading_sound (restoration_checked high).2,by decide +kernel⟩

theorem stable (high : Bool) (time : Nat) : evolve (rule high) time (finitePattern stopCells) = finitePattern stopCells := by
  induction time with
  | zero => rfl
  | succ time prior => rw [evolve,prior,stopStill]

private theorem bypassBase (high : Bool) : step (rule high) (configOr (finitePattern stopCells) (orbit false (0,0) 0)) =
    configOr (finitePattern stopCells) (orbit false (0,0) 1) := by
  have check : ∀ high : Bool, box.checksEvolution high 1 (stoppedGate true false)
      (stopCells ++ (glider false).phaseCells 1) = true := by decide +kernel
  have result := PlanarRaster.checksEvolution_sound (check high)
  have phases (phase : Fin 2) : finitePattern (stopCells ++ (glider false).phaseCells phase) =
      configOr (finitePattern stopCells) (orbit false (0,0) (phase.val : Int)) := by
    have small := phase.isLt
    have clock : (phase.val : Int)/4 = 0 := by omega
    have mod : ((phase.val : Int)%4).toNat = phase.val := by omega
    unfold orbit
    rw [clock,mod]
    funext p
    change finitePattern (stopCells ++ (glider false).phaseCells phase) p =
      (finitePattern stopCells p || finitePattern ((glider false).phaseCells phase) (sub p (0,0)))
    apply Bool.eq_iff_iff.mpr
    simp [sub,finitePattern,List.contains_iff_mem]
  have seed : finitePattern (stoppedGate true false) =
      configOr (finitePattern stopCells) (orbit false (0,0) 0) := phases 0
  have out : finitePattern (stopCells ++ (glider false).phaseCells 1) =
      configOr (finitePattern stopCells) (orbit false (0,0) 1) := phases 1
  rw [seed,out] at result
  exact result

/-- A forward carrier emitted at this seam is never changed by the eater
    behind it, including the initial step at distance three. -/
theorem bypass_exact (high : Bool) (time : Nat) :
    evolve (rule high) time (configOr (finitePattern stopCells) (orbit false (0,0) 0)) =
      configOr (finitePattern stopCells) (orbit false (0,0) time) := by
  induction time with
  | zero => rfl
  | succ time prior =>
    rw [evolve,prior]
    cases time with
    | zero => exact bypassBase high
    | succ n =>
      have supported : rule high = life ∨ rule high = highLife := by
        cases high
        · exact Or.inl rfl
        · exact Or.inr rfl
      rw [step_configOr_longitudinal (rule high) supported (by decide : (-22 : Int)+4 ≤ -18) _ _
        (fun p live => (stopBounds p live).2.2.2) (fun p live => by
          have lon := (orbit_geometry false (0,0) (n+1 : Nat) p live).2.2.1
          simp only [longitudinal,Prod.fst,Prod.snd] at lon ⊢
          omega),stopStill,orbit_step]
      simp only [Int.natCast_succ]

private def nextStopCells : List Point := stopCells.map (fun p => add p (15,21))

/-- The contact includes the next eater when there is a following slot.
    With a positive wait the current eater stays behind the contact. -/
def contactProgram (own next : Bool) : List Point :=
  (if own then stopCells else []) ++ (glider false).piece.cells ++ (glider true).piece.cells ++
    (if next then nextStopCells else [])

def contactCluster (next : Bool) : List Point := contactProgram true next

theorem contact_seed_program (own next : Bool) : finitePattern (contactProgram own next) =
    configOr (if own then finitePattern stopCells else emptyConfig) (configOr
      (if next then shift (15,21) (finitePattern stopCells) else emptyConfig)
      (configOr (signal (0,0)) (orbit true (0,0) 0))) := by
  rw [orbit_zero]
  cases own <;> cases next
  all_goals
    simp only [Bool.false_eq_true,if_true,if_false]
    try rw [← translate_finitePattern stopCells (15,21)]
    funext p
    apply Bool.eq_iff_iff.mpr
    simp [configOr,signal,contactProgram,nextStopCells,shift,sub,
      finitePattern,List.contains_iff_mem,emptyConfig,or_comm,or_left_comm,or_assoc]

theorem contact_seed (next : Bool) : finitePattern (contactCluster next) =
    configOr (finitePattern stopCells) (configOr
      (if next then shift (15,21) (finitePattern stopCells) else emptyConfig)
      (configOr (signal (0,0)) (orbit true (0,0) 0))) :=
  contact_seed_program true next

set_option maxRecDepth 30000 in
set_option maxHeartbeats 240000000 in
private theorem cluster_checked : ∀ (high own next : Bool), (box.checksEvolution high 71 (contactProgram own next)
      ((if own then stopCells else []) ++ (if next then nextStopCells else []) ++ shiftedLead (15,21)) = true) ∧
    box.checksContained high 71 (contactProgram own next) (fun p => decide
      ((if own then (-28 : Int) else -19) ≤ longitudinal p ∧ longitudinal p ≤ 50 ∧ -15 ≤ transverse p ∧
        (if next then (-15 : Int) else -10) ≤ transverse p ∧ transverse p ≤ -1)) = true := by
  decide +kernel

theorem contact_exit_program (high own next : Bool) : evolve (rule high) 71 (finitePattern (contactProgram own next)) =
    configOr (if own then finitePattern stopCells else emptyConfig) (configOr
      (if next then shift (15,21) (finitePattern stopCells) else emptyConfig) (signal (15,21))) := by
  rw [PlanarRaster.checksEvolution_sound (cluster_checked high own next).1]
  cases own <;> cases next <;> funext p <;> apply Bool.eq_iff_iff.mpr <;>
    simp [configOr,signal,nextStopCells,shiftedLead,← translate_finitePattern,
      finitePattern,List.contains_iff_mem,emptyConfig,or_assoc]

theorem contact_exit (high next : Bool) : evolve (rule high) 71 (finitePattern (contactCluster next)) =
    configOr (finitePattern stopCells) (configOr
      (if next then shift (15,21) (finitePattern stopCells) else emptyConfig) (signal (15,21))) :=
  contact_exit_program high true next

theorem contact_bounds_program (high own next : Bool) (time : Nat) (early : time ≤ 71) (p : Point)
    (live : evolve (rule high) time (finitePattern (contactProgram own next)) p = true) :
    (if own then (-28 : Int) else -19) ≤ longitudinal p ∧ longitudinal p ≤ 50 ∧ -15 ≤ transverse p :=
  let h := of_decide_eq_true (PlanarRaster.checksContained_sound (cluster_checked high own next).2 time early p live)
  ⟨h.1,h.2.1,h.2.2.1⟩

theorem contact_lanes (high own next : Bool) (time : Nat) (early : time ≤ 71) (p : Point)
    (live : evolve (rule high) time (finitePattern (contactProgram own next)) p = true) :
    (if next then (-15 : Int) else -10) ≤ transverse p ∧ transverse p ≤ -1 :=
  (of_decide_eq_true (PlanarRaster.checksContained_sound (cluster_checked high own next).2 time early p live)).2.2.2

theorem contact_bounds (high next : Bool) (time : Nat) (early : time ≤ 71) (p : Point)
    (live : evolve (rule high) time (finitePattern (contactCluster next)) p = true) :
    -28 ≤ longitudinal p ∧ longitudinal p ≤ 50 ∧ -15 ≤ transverse p :=
  contact_bounds_program high true next time early p live

/-- Packed replay of a bounded contact. -/
def contactProgramFrame (high own next : Bool) (time : Nat) : Config :=
  (box.replay high time (box.encode (contactProgram own next))).elim emptyConfig box.read

def contactFrame (high next : Bool) (time : Nat) : Config := contactProgramFrame high true next time

theorem contactProgramFrame_exact (high own next : Bool) (time : Nat) (inside : time ≤ 71) :
    evolve (rule high) time (finitePattern (contactProgram own next)) = contactProgramFrame high own next time := by
  have verified := (cluster_checked high own next).1
  unfold PlanarRaster.checksEvolution at verified
  obtain ⟨⟨fits,_⟩,accepted⟩ := Bool.and_eq_true_iff.mp verified |>.imp Bool.and_eq_true_iff.mp id
  obtain ⟨word,seen⟩ := box.replay_prefix high inside (beq_iff_eq.mp accepted)
  have walk := box.replay_exact high time _ _ seen
  rw [box.encode_exact _ (fun p mem => of_decide_eq_true (List.all_eq_true.mp fits p mem))] at walk
  simpa only [contactProgramFrame,seen,Option.elim_some] using walk

theorem contactFrame_exact (high next : Bool) (time : Nat) (inside : time ≤ 71) :
    evolve (rule high) time (finitePattern (contactCluster next)) = contactFrame high next time :=
  contactProgramFrame_exact high true next time inside

private def closeStop : List Point := stopCells.map (fun p => add p (16,21))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 85000000 in
private theorem five_checked : ∀ high : Bool,
    box.checksReading high 65 (stoppedGate false true ++ closeStop) (2,13) true = true ∧
    box.checksReading high 65 (stoppedGate false true) (2,13) false = true := by
  decide +kernel

/-- At a transverse gap of five, the first receiver can mix with the
    neighboring eater even when the second receiver is absent. -/
theorem gapFive_birth (high : Bool) :
    let first := finitePattern (stoppedGate false true)
    let second := shift (16,21) (finitePattern stopCells)
    evolve (rule high) 65 (configOr first second) (2,13) = true ∧
      configOr (evolve (rule high) 65 first) (evolve (rule high) 65 second) (2,13) = false := by
  dsimp only
  have combined : configOr (finitePattern (stoppedGate false true)) (shift (16,21) (finitePattern stopCells)) =
      finitePattern (stoppedGate false true ++ closeStop) := by
    rw [← translate_finitePattern]
    funext p
    apply Bool.eq_iff_iff.mpr
    simp [configOr,closeStop,finitePattern,List.contains_iff_mem]
  have lone := PlanarRaster.checksReading_sound (five_checked high).2
  constructor
  · rw [combined]
    exact PlanarRaster.checksReading_sound (five_checked high).1
  · rw [evolve_shift,stable]
    simpa only [configOr,lone,Bool.false_or] using (show shift (16,21) (finitePattern stopCells) (2,13) = false by decide +kernel)

end CVLab.RelayReturnStop
