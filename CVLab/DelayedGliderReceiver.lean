import CVLab.GuardedGliderOutput

namespace CVLab.GuardedGliderOutput

private def receiverCells (enabled : Bool) : List Point := if enabled then diagonalEater else []

private def receiver (distance : Nat) (enabled : Bool) : Config :=
  shift ((distance : Int),distance) (finitePattern (receiverCells enabled))

def withReceiver (distance : Nat) (enabled a b c : Bool) : Config :=
  configOr (guardedInitial a b c) (receiver distance enabled)

/-- The handoff time before the final bounded collision. -/
def cutTime (distance : Nat) : Nat := 9+4*(distance-8)
private def outputTime (distance : Nat) : Nat := 11+4*distance

def receiverProbe (distance : Nat) : Point := (distance+2,distance+3)

private theorem clears (sixBirth : Bool) : PlanarRaster.rasterRule sixBirth false 0 = false := by
  cases sixBirth <;> decide

private theorem supportedRaster (sixBirth : Bool) : PlanarRaster.rasterRule sixBirth = life ∨
    PlanarRaster.rasterRule sixBirth = highLife := by cases sixBirth <;> simp [PlanarRaster.rasterRule]

private theorem receiver_still (sixBirth : Bool) (distance : Nat) (enabled : Bool) :
    step (PlanarRaster.rasterRule sixBirth) (receiver distance enabled) = receiver distance enabled := by
  rw [receiver,step_shift]
  apply congrArg (shift ((distance : Int),distance))
  cases enabled
  · exact step_empty _ (clears sixBirth)
  · exact (eaterLocal_phases _ (supportedRaster sixBirth) false).1

private theorem receiver_left (distance : Nat) (enabled : Bool) (p : Point) (before : p.1 < (distance : Int)+3) :
    receiver distance enabled p = false := by
  have min : diagonalEater.all (fun q => decide (3 ≤ q.1)) = true := by decide +kernel
  apply Bool.eq_false_iff.mpr
  intro live
  cases enabled
  · simp [receiver,receiverCells,shift,finitePattern] at live
  · have member : sub p (distance,distance) ∈ diagonalEater := List.contains_iff_mem.mp live
    have bound := of_decide_eq_true (List.all_eq_true.mp min _ member)
    unfold sub at bound
    omega

private def outline (sixBirth : Bool) (input : Fin 8) : Bool :=
  let (settled,pieces) := compiled sixBirth input
  (settled ≤ 8) && pieces.all (fun item =>
    (item.piece.drift == (1,1) || decide (item.piece.drift.1 ≤ 0)) &&
    (List.range 4).all (fun phase => (item.phaseCells phase).all (fun p => decide (p.1 ≤ (settled : Int)+6))))

private theorem outline_checked (sixBirth : Bool) (input : Fin 8) : outline sixBirth input = true := by
  have all : ∀ (flag : Bool) (index : Fin 8), outline flag index = true := by decide +kernel
  exact all sixBirth input

theorem outline_bounds (sixBirth : Bool) (input : Fin 8) : (compiled sixBirth input).1 ≤ 8 ∧
    ∀ item ∈ (certificate sixBirth input).pieces, (item.piece.drift = (1,1) ∨ item.piece.drift.1 ≤ 0) ∧
      ∀ phase < 4, ∀ p ∈ item.phaseCells phase, p.1 ≤ ((compiled sixBirth input).1 : Int)+6 := by
  have valid := outline_checked sixBirth input
  simp only [outline,Bool.and_eq_true_iff,List.all_eq_true,decide_eq_true_eq,Bool.or_eq_true_iff,beq_iff_eq,
    List.mem_range] at valid
  exact valid

private theorem seed_right (input : Fin 8) : ∀ p ∈ indexedSeed input, p.1 ≤ 5 := by
  have checked : ∀ (index : Fin 8), (indexedSeed index).all (fun p => decide (p.1 ≤ 5)) = true := by decide +kernel
  exact fun p member => of_decide_eq_true (List.all_eq_true.mp (checked input) p member)

private theorem noBeyond (sixBirth : Bool) (input : Fin 8) (time : Nat) (p : Point)
    (away : 5+(time : Int) < p.1) :
    evolve (PlanarRaster.rasterRule sixBirth) time (finitePattern (indexedSeed input)) p = false := by
  have empty : ∀ t, evolve (PlanarRaster.rasterRule sixBirth) t emptyConfig = emptyConfig := by
    intro t
    induction t with
    | zero => rfl
    | succ _ prev => rw [evolve,prev,step_empty _ (clears sixBirth)]
  have agrees : agreeWithin time p (finitePattern (indexedSeed input)) emptyConfig := by
    intro site nearby
    apply Bool.eq_false_iff.mpr
    intro live
    have bound := seed_right input site (List.contains_iff_mem.mp live)
    omega
  rw [evolve_local _ _ agrees,empty]
  rfl

theorem throughCut_right (sixBirth : Bool) (input : Fin 8) (distance : Nat) (far : 64 ≤ distance)
    (time : Nat) (early : time ≤ cutTime distance) (p : Point) (away : (distance : Int) < p.1) :
    evolve (PlanarRaster.rasterRule sixBirth) time (finitePattern (indexedSeed input)) p = false := by
  let start := (compiled sixBirth input).1
  let cert := certificate sixBirth input
  have limits := outline_bounds sixBirth input
  by_cases before : time < cert.cut
  · change time < 9+4*start at before
    exact noBeyond sixBirth input time p (by omega)
  · let cycles := (time-cert.cut)/4
    let phase := (time-cert.cut)%4
    have elapsed : time = cert.cut+(cert.period*cycles+phase) := by
      change time = cert.cut+(4*((time-cert.cut)/4)+(time-cert.cut)%4)
      omega
    have phaseBound : phase < cert.period := by change (time-cert.cut)%4 < 4; omega
    rw [elapsed,MovingCutCertificate.evolve_checked_cells (checkedCertificate sixBirth input) cycles phase phaseBound]
    apply Bool.eq_false_iff.mpr
    intro active
    obtain ⟨item,listed,pointAt⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp active)
    obtain ⟨base,part,rfl⟩ := List.mem_map.mp pointAt
    have ⟨direction,baseLimits⟩ := limits.2 item listed
    have x := baseLimits phase phaseBound base part
    have nonneg : 0 ≤ (cycles : Int) := by omega
    have shiftBound : (cycles : Int)*item.piece.drift.1 ≤ cycles := by
      rcases direction with forward | back
      · simp [forward]
      · have neg := Int.mul_nonpos_of_nonneg_of_nonpos nonneg back
        omega
    have cutOrigin : cert.cut = 9+4*start := rfl
    unfold cutTime at early
    simp only [PeriodicPiece.view,PeriodicPiece.displacement,add,Prod.fst,Prod.snd] at away
    change base.1 ≤ (start : Int)+6 at x
    change time = cert.cut+(4*cycles+phase) at elapsed
    omega

private theorem separatedUntil (sixBirth : Bool) (input : Fin 8) (distance : Nat) (enabled : Bool)
    (far : 64 ≤ distance) (time : Nat) (early : time ≤ cutTime distance) :
    evolve (PlanarRaster.rasterRule sixBirth) time
        (configOr (finitePattern (indexedSeed input)) (receiver distance enabled)) =
      configOr (evolve (PlanarRaster.rasterRule sixBirth) time (finitePattern (indexedSeed input)))
        (receiver distance enabled) := by
  induction time with
  | zero => rfl
  | succ n previous =>
    rw [evolve,evolve,previous (by omega)]
    rw [step_configOr_separated (clears sixBirth) (left := distance) (right := (distance : Int)+3) (by omega)
      (throughCut_right sixBirth input distance far n (by omega)) (receiver_left distance enabled),receiver_still]

/-- Pull the forward-traveling tracks at the handoff back to the receiver's coordinates. -/
def localTail (sixBirth : Bool) (input : Fin 8) : List Point :=
  let (settled,pieces) := compiled sixBirth input
  pieces.flatMap fun item =>
    if item.piece.drift == (1,1) then
      (item.phaseCells 0).map fun p => sub p (((settled : Int)+8),((settled : Int)+8))
    else []

private def suffixSeed (sixBirth : Bool) (input : Fin 8) (enabled : Bool) : List Point :=
  localTail sixBirth input ++ receiverCells enabled

private theorem localCut_exact (sixBirth : Bool) (input : Fin 8) (distance : Nat) (enabled : Bool)
    (far : 64 ≤ distance) :
    agreeWithin 34 (receiverProbe distance)
      (evolve (PlanarRaster.rasterRule sixBirth) (cutTime distance)
        (configOr (finitePattern (indexedSeed input)) (receiver distance enabled)))
      (shift ((distance : Int),distance) (finitePattern (suffixSeed sixBirth input enabled))) := by
  rw [separatedUntil sixBirth input distance enabled far _ (by omega)]
  let settled := (compiled sixBirth input).1
  let cert := certificate sixBirth input
  let cycles := distance-8-settled
  have bounds := outline_bounds sixBirth input
  have cutTime_eq : cutTime distance = cert.cut+(cert.period*cycles+0) := by
    change 9+4*(distance-8) = 9+4*settled+(4*(distance-8-settled)+0)
    omega
  rw [cutTime_eq,MovingCutCertificate.evolve_checked_cells (checkedCertificate sixBirth input) cycles 0
    (by change 0 < 4; decide)]
  have parts (site : Point) (near : within 34 (receiverProbe distance) site) :
      site ∈ cert.translatedLayer cycles 0 ↔ sub site (distance,distance) ∈ localTail sixBirth input := by
    have viewShift (item : PeriodicPieceCertificate) (base : Point) (forward : item.piece.drift = (1,1)) :
        sub (PeriodicPiece.view item.piece.drift cycles base) (distance,distance) =
          sub base (((settled : Int)+8),((settled : Int)+8)) := by
      apply Prod.ext <;> simp [PeriodicPiece.view,PeriodicPiece.displacement,cycles,add,sub,forward] <;> omega
    simp only [MovingCutCertificate.translatedLayer,List.mem_flatMap,List.mem_map]
    constructor
    · rintro ⟨item,listed,base,baseHere,rfl⟩
      have ⟨motion,extent⟩ := bounds.2 item listed
      rcases motion with forward | other
      · change sub (PeriodicPiece.view item.piece.drift cycles base) (distance,distance) ∈ cert.pieces.flatMap
            (fun item => if item.piece.drift == (1,1) then (item.phaseCells 0).map
              (fun p => sub p (((settled : Int)+8),((settled : Int)+8))) else [])
        apply List.mem_flatMap.mpr
        refine ⟨item,listed,?_⟩
        simp only [forward,beq_self_eq_true,if_true]
        exact List.mem_map.mpr ⟨base,baseHere,by simpa only [forward] using (viewShift item base forward).symm⟩
      · have x := extent 0 (by decide) base baseHere
        have move := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ (cycles : Int)) other
        simp only [receiverProbe,PeriodicPiece.view,PeriodicPiece.displacement,add,Prod.fst,Prod.snd] at near
        omega
    · intro found
      change sub site (distance,distance) ∈ cert.pieces.flatMap (fun item =>
        if item.piece.drift == (1,1) then (item.phaseCells 0).map (fun p => sub p (((settled : Int)+8),((settled : Int)+8)))
        else []) at found
      obtain ⟨item,listed,member⟩ := List.mem_flatMap.mp found
      by_cases forward : item.piece.drift = (1,1)
      · simp only [forward,beq_self_eq_true,if_true] at member
        obtain ⟨base,fromBase,atSite⟩ := List.mem_map.mp member
        refine ⟨item,listed,base,fromBase,?_⟩
        have same := (viewShift item base forward).trans atSite
        apply Prod.ext
        · have x := congrArg Prod.fst same; simp only [sub,Prod.fst] at x; omega
        · have y := congrArg Prod.snd same; simp only [sub,Prod.snd] at y; omega
      · simp [beq_eq_false_iff_ne.mpr forward] at member
  intro site near
  apply Bool.eq_iff_iff.mpr
  simp only [configOr,Bool.or_eq_true_iff,receiver,shift,suffixSeed,finitePattern,List.contains_iff_mem,List.mem_append]
  rw [parts site near]

private def suffixRaster : PlanarRaster := ⟨(-12,-12),24,24⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem suffix_checked (sixBirth : Bool) (input : Fin 8) (enabled : Bool) :
    suffixRaster.checksReading sixBirth 34 (suffixSeed sixBirth input enabled) (2,3) (flag input && enabled) = true := by
  have all : ∀ (sixBirth : Bool) (input : Fin 8) (enabled : Bool),
      suffixRaster.checksReading sixBirth 34 (suffixSeed sixBirth input enabled) (2,3) (flag input && enabled) = true := by
    decide +kernel
  exact all sixBirth input enabled

private theorem indexed_output (sixBirth : Bool) (input : Fin 8) (distance : Nat) (enabled : Bool)
    (far : 64 ≤ distance) :
    evolve (PlanarRaster.rasterRule sixBirth) (outputTime distance)
      (configOr (finitePattern (indexedSeed input)) (receiver distance enabled)) (receiverProbe distance) =
        (flag input && enabled) := by
  have time : outputTime distance = cutTime distance+34 := by unfold outputTime cutTime; omega
  rw [time,evolve_add,evolve_local _ _ (localCut_exact sixBirth input distance enabled far),evolve_shift]
  have probe : sub (receiverProbe distance) ((distance : Int),distance) = (2,3) := by
    apply Prod.ext <;> simp [receiverProbe,sub] <;> omega
  simpa only [shift,probe] using PlanarRaster.checksReading_sound (suffix_checked sixBirth input enabled)

/-- A physical receiver placed arbitrarily far downstream produces a
    quartic AND at its scheduled readout, with constant-size collision
    checking independent of the separation. -/
theorem distantReceiver_and (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (distance : Nat) (enabled a b c : Bool) (far : 64 ≤ distance) :
    evolve rule (11+4*distance) (withReceiver distance enabled a b c) (receiverProbe distance) =
      (a && b && c && enabled) := by
  have lifeAnswer := indexed_output false (inputIndex a b c) distance enabled far
  have highAnswer := indexed_output true (inputIndex a b c) distance enabled far
  rw [inputIndex_seed,inputIndex_flag] at lifeAnswer highAnswer
  rcases supported with rfl | rfl
  · exact lifeAnswer
  · exact highAnswer

theorem distantReceiver_requires_four (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (distance : Nat) (far : 64 ≤ distance) :
    ¬ SlotDegree (Index := Fin 4) 3 (fun inputs : Fin 4 → Bool =>
      evolve rule (11+4*distance) (withReceiver distance (inputs 3) (inputs 0) (inputs 1) (inputs 2))
        (receiverProbe distance)) := by
  have same : (fun inputs : Fin 4 → Bool => evolve rule (11+4*distance)
      (withReceiver distance (inputs 3) (inputs 0) (inputs 1) (inputs 2)) (receiverProbe distance)) =
        (fun inputs => ([0,1,2,3] : List (Fin 4)).all inputs) := by
    funext bits
    rw [distantReceiver_and rule supported _ _ _ _ _ far]
    simp [Bool.and_assoc]
  rw [same]
  exact slotDegree_all_lower [0,1,2,3] (by decide) 3 (by decide)

private theorem nearBypass (sixBirth : Bool) (cycle : Nat) (late : 2 ≤ cycle) :
    evolve (PlanarRaster.rasterRule sixBirth) (9+4*cycle) (guardedInitial true false false)
      (receiverProbe cycle) = true := by
  let mask := inputIndex true false false
  let cert := certificate sixBirth mask
  have pass := checkedCertificate sixBirth mask
  have nearby : cert.checkedProbe (4,5) (1,1) true = true := by
    cases sixBirth <;> decide +kernel
  have read := cert.checkedProbe_exact pass nearby (cycle-2)
  have elapsed : cert.cut+cert.period*(cycle-2) = 9+4*cycle := by
    have shape : cert.cut = 17 ∧ cert.period = 4 := by cases sixBirth <;> decide +kernel
    rw [shape.1,shape.2]
    omega
  have site : PeriodicPiece.view (1,1) (cycle-2) (4,5) = receiverProbe cycle := by
    apply Prod.ext <;>
      simp only [PeriodicPiece.view,PeriodicPiece.displacement,receiverProbe,add,Prod.fst,Prod.snd,Int.mul_one] <;> omega
  rw [elapsed,site,inputIndex_seed] at read
  exact read

/-- The centered Moore interface is exact. Enlarging its square by one
    can reveal a persistent bypass glider on a false branch. -/
theorem radiusTwo_bypass (rule : Rule) (supported : rule = life ∨ rule = highLife) (cycle : Nat) (late : 2 ≤ cycle) :
    within 2 (marker cycle) (receiverProbe cycle) ∧
      evolve rule (9+4*cycle) (guardedInitial true false false) (receiverProbe cycle) = true := by
  constructor
  · simp only [marker,PeriodicPiece.view,PeriodicPiece.displacement,receiverProbe,add,Prod.fst,Prod.snd,Int.mul_one]
    omega
  · rcases supported with rfl | rfl
    · exact nearBypass false cycle late
    · exact nearBypass true cycle late

end CVLab.GuardedGliderOutput
