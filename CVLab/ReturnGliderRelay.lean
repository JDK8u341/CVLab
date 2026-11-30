import CVLab.DelayedGliderReceiver
import CVLab.Certificates.ReturnGliderData

namespace CVLab.GuardedGliderOutput.ReturnRelay

private def relayRaster : PlanarRaster := ⟨(-11,-13),25,27⟩

private theorem quiet (high : Bool) : PlanarRaster.rasterRule high false 0 = false := by
  cases high <;> decide

private theorem piece_at {high : Bool} {part : PeriodicPieceCertificate}
    (checked : part.checked relayRaster high 4 = true) (cycle phase : Nat) (inside : phase < 4) :
    evolve (PlanarRaster.rasterRule high) (4*cycle+phase) (finitePattern part.piece.cells) =
      shift (PeriodicPiece.displacement part.piece.drift cycle) (finitePattern (part.phaseCells phase)) := by
  rw [← PeriodicPieceCertificate.checked_phase checked inside]
  have isolated := evolve_periodic_overlay (quiet high) 4 [part.piece]
    (fun item h => by simpa only [List.mem_singleton.mp h] using PeriodicPieceCertificate.checked_returns checked)
    (fun _ _ _ => by simp) cycle phase (by omega)
  have singleton (layer : Config) : overlay [layer] = layer := by
    funext site
    simp [overlay,configOr,emptyConfig]
  simpa only [List.map_cons,List.map_nil,singleton,PeriodicPiece.atPhase] using isolated

private theorem receiver_checked (high : Bool) : receiverTravel.checked relayRaster high 4 = true := by
  cases high <;> decide +kernel

private def receiverOffset (distance : Nat) : Int := 2*(distance : Int)-6

def incomingReceiver (distance : Nat) (enabled : Bool) : Config :=
  shift (receiverOffset distance,receiverOffset distance)
    (finitePattern (if enabled then receiverTravel.piece.cells else []))

/-- The fourth input is a freely traveling glider on a crossing spacetime path. -/
def initial (distance : Nat) (enabled a b c : Bool) : Config :=
  configOr (guardedInitial a b c) (incomingReceiver distance enabled)

/-- The fourth input's free flight, by displacement and phase. -/
def receiverFrame (distance : Nat) (enabled : Bool) (time : Nat) : Config :=
  shift (receiverOffset distance-(time/4 : Nat),receiverOffset distance-(time/4 : Nat))
    (finitePattern (if enabled then receiverTravel.phaseCells (time%4) else []))

private theorem receiver_trace (high : Bool) (distance : Nat) (enabled : Bool) (time : Nat) :
    evolve (PlanarRaster.rasterRule high) time (incomingReceiver distance enabled) =
      shift (receiverOffset distance-(time/4 : Nat),receiverOffset distance-(time/4 : Nat))
        (finitePattern (if enabled then receiverTravel.phaseCells (time%4) else [])) := by
  rw [incomingReceiver,evolve_shift]
  cases enabled
  · suffices ∀ t, evolve (PlanarRaster.rasterRule high) t (finitePattern []) = finitePattern [] by
      simp only [Bool.false_eq_true,if_false,this]
      rfl
    intro t
    induction t with
    | zero => rfl
    | succ n prev => rw [evolve,prev]; exact step_empty _ (quiet high)
  · simp only [if_true]
    have timeSplit : time = 4*(time/4)+time%4 := by omega
    have trace := piece_at (receiver_checked high) (time/4) (time%4) (by omega)
    rw [← timeSplit] at trace
    rw [trace,← shift_add,show receiverTravel.piece.drift = (-1,-1) from rfl]
    simp [add,PeriodicPiece.displacement,Int.sub_eq_add_neg]

theorem receiverFrame_exact (high : Bool) (distance : Nat) (enabled : Bool) (time : Nat) :
    evolve (PlanarRaster.rasterRule high) time (incomingReceiver distance enabled) =
      receiverFrame distance enabled time :=
  receiver_trace high distance enabled time

theorem receiver_ahead (high : Bool) (distance : Nat) (enabled : Bool) (time : Nat)
    (far : 64 ≤ distance) (early : time ≤ cutTime distance) (site : Point)
    (alive : evolve (PlanarRaster.rasterRule high) time (incomingReceiver distance enabled) site = true) :
    (distance : Int)+3 ≤ site.1 := by
  have phases : ∀ phase : Fin 4, (receiverTravel.phaseCells phase).all (fun p => decide (7 ≤ p.1)) = true := by
    decide +kernel
  rw [receiver_trace] at alive
  cases enabled
  · simp [shift,finitePattern] at alive
  · let phase : Fin 4 := ⟨time%4,by omega⟩
    have member : sub site (receiverOffset distance-(time/4 : Nat),receiverOffset distance-(time/4 : Nat)) ∈
        receiverTravel.phaseCells phase := List.contains_iff_mem.mp alive
    have lower := of_decide_eq_true (List.all_eq_true.mp (phases phase) _ member)
    simp only [sub,Prod.fst,receiverOffset] at lower
    unfold cutTime at early
    omega

/-- The incoming fourth carrier stays on the positive transverse side. -/
theorem receiver_transverse (high : Bool) (distance : Nat) (enabled : Bool) (time : Nat) (site : Point)
    (alive : evolve (PlanarRaster.rasterRule high) time (incomingReceiver distance enabled) site = true) :
    3 ≤ transverse site := by
  have phases : ∀ phase : Fin 4, (receiverTravel.phaseCells phase).all (fun p => decide (3 ≤ transverse p)) = true := by
    decide +kernel
  rw [receiver_trace] at alive
  cases enabled
  · simp [shift,finitePattern] at alive
  · let phase : Fin 4 := ⟨time%4,by omega⟩
    have member : sub site (receiverOffset distance-(time/4 : Nat),receiverOffset distance-(time/4 : Nat)) ∈
        receiverTravel.phaseCells phase := List.contains_iff_mem.mp alive
    have lower := of_decide_eq_true (List.all_eq_true.mp (phases phase) _ member)
    simp only [transverse,sub,Prod.fst,Prod.snd] at lower ⊢
    omega

/-- An eastward envelope of the fourth input before any contact. -/
theorem receiver_east (high : Bool) (distance : Nat) (enabled : Bool) (time : Nat) (site : Point)
    (alive : evolve (PlanarRaster.rasterRule high) time (incomingReceiver distance enabled) site = true) :
    site.1 ≤ 2*(distance : Int)+6-(time/4 : Nat) := by
  have phases : ∀ phase : Fin 4, (receiverTravel.phaseCells phase).all (fun p => decide (p.1 ≤ 12)) = true := by
    decide +kernel
  rw [receiver_trace] at alive
  cases enabled
  · simp [shift,finitePattern] at alive
  · let phase : Fin 4 := ⟨time%4,by omega⟩
    have member : sub site (receiverOffset distance-(time/4 : Nat),receiverOffset distance-(time/4 : Nat)) ∈
        receiverTravel.phaseCells phase := List.contains_iff_mem.mp alive
    have highX := of_decide_eq_true (List.all_eq_true.mp (phases phase) _ member)
    simp only [sub,Prod.fst,receiverOffset] at highX
    omega

theorem receiver_handoff (high : Bool) (distance : Nat) (enabled : Bool) (far : 64 ≤ distance) :
    evolve (PlanarRaster.rasterRule high) (cutTime distance) (incomingReceiver distance enabled) =
      shift ((distance : Int),distance) (finitePattern (if enabled then receiverAtCut else [])) := by
  have clocks : (cutTime distance)/4 = distance-6 ∧ (cutTime distance)%4 = 1 := by
    unfold cutTime
    omega
  have offset : receiverOffset distance-(↑((cutTime distance)/4) : Int) = distance := by
    rw [clocks.1]
    unfold receiverOffset
    omega
  rw [receiver_trace,offset,clocks.2]
  rfl

private def kind (input : Fin 8) : Fin 3 :=
  if flag input then 2 else if input = 4 ∨ input = 5 then 1 else 0

private def oldPieces (high : Bool) (input : Fin 8) : List PeriodicPieceCertificate :=
  (certificate high input).pieces.filter (fun part => !(part.piece.drift == (1,1)))

private def sourceCycles (high : Bool) (input : Fin 8) (distance : Nat) : Nat :=
  distance-8-(compiled high input).1

private def leftAt (high : Bool) (input : Fin 8) (distance : Nat) : Config :=
  evolve (PlanarRaster.rasterRule high) (4*sourceCycles high input distance)
    (overlay ((oldPieces high input).map fun part => finitePattern part.piece.cells))

private theorem left_evolve (high : Bool) (input : Fin 8) (distance time : Nat) :
    evolve (PlanarRaster.rasterRule high) time (leftAt high input distance) =
      finitePattern ((oldPieces high input).flatMap fun part =>
        (part.phaseCells (time%4)).map (PeriodicPiece.view part.piece.drift (sourceCycles high input distance+time/4))) := by
  rw [leftAt,← evolve_add]
  have elapsed : 4*sourceCycles high input distance+time =
      (certificate high input).period*(sourceCycles high input distance+time/4)+time%4 := by
    change _ = 4*(_+time/4)+time%4
    omega
  rw [elapsed]
  exact MovingCutCertificate.evolve_subtracks_cells (checkedCertificate high input)
    List.filter_sublist _ _ (by change time%4 < 4; omega)

private def leftLimit (stream : Fin 3) : Int := if stream = 0 then 2 else 0

private theorem left_bound (high : Bool) (input : Fin 8) (distance time : Nat) (site : Point)
    (alive : evolve (PlanarRaster.rasterRule high) time (leftAt high input distance) site = true) :
    site.1 ≤ leftLimit (kind input) := by
  have shape : ∀ (high : Bool) (input : Fin 8), (oldPieces high input).all (fun item =>
      (List.range 4).all fun phase => (item.phaseCells phase).all (fun p => decide (p.1 ≤ leftLimit (kind input)))) = true := by
    decide +kernel
  rw [left_evolve] at alive
  obtain ⟨part,listed,points⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp alive)
  obtain ⟨origin,there,rfl⟩ := List.mem_map.mp points
  have kept := List.mem_filter.mp listed
  have bound := outline_bounds high input
  have back : part.piece.drift.1 ≤ 0 := (bound.2 part kept.1).1.resolve_left (fun eq => by simp [eq] at kept)
  have layers := List.all_eq_true.mp (shape high input) part listed
  have pointsIn := List.all_eq_true.mp layers (time%4) (List.mem_range.mpr (by omega : time%4 < 4))
  have base := of_decide_eq_true (List.all_eq_true.mp pointsIn origin there)
  have countNonneg : 0 ≤ ((sourceCycles high input distance+time/4 : Nat) : Int) := by omega
  have movement := Int.mul_nonpos_of_nonneg_of_nonpos countNonneg back
  simp only [PeriodicPiece.view,PeriodicPiece.displacement,add,Prod.fst]
  omega

private theorem source_handoff (high : Bool) (input : Fin 8) (distance : Nat) (far : 64 ≤ distance) :
    evolve (PlanarRaster.rasterRule high) (cutTime distance) (finitePattern (indexedSeed input)) =
      configOr (leftAt high input distance) (shift ((distance : Int),distance) (finitePattern (localTail high input))) := by
  let count := sourceCycles high input distance
  let start := (compiled high input).1
  have clocks : cutTime distance = (certificate high input).cut+(4*count+0) := by
    change 9+4*(distance-8) = 9+4*start+(4*count+0)
    have bound := (outline_bounds high input).1
    change start ≤ 8 at bound
    unfold count sourceCycles
    omega
  have cut := MovingCutCertificate.evolve_checked_cells (checkedCertificate high input) count 0 (by change 0 < 4; decide)
  change evolve _ ((certificate high input).cut+(4*count+0)) _ = _ at cut
  have left := left_evolve high input distance 0
  change leftAt high input distance = _ at left
  rw [clocks,cut,left]
  funext site
  apply Bool.eq_iff_iff.mpr
  simp only [configOr,Bool.or_eq_true_iff,shift,finitePattern,List.contains_iff_mem,
    MovingCutCertificate.translatedLayer,localTail,List.mem_flatMap,Nat.zero_mod,Nat.zero_div,Nat.add_zero]
  have image (part : PeriodicPieceCertificate) (origin : Point) (forward : part.piece.drift = (1,1)) :
      sub (PeriodicPiece.view part.piece.drift count origin) (distance,distance) = sub origin (start+8,start+8) := by
    have bound := (outline_bounds high input).1
    change start ≤ 8 at bound
    simp only [PeriodicPiece.view,PeriodicPiece.displacement,forward,add,sub,Prod.fst,Prod.snd,Int.mul_one]
    have arithmetic : (count : Int)-(distance : Int) = -(start : Int)-8 := by unfold count sourceCycles; omega
    apply Prod.ext <;> simp only [Prod.fst,Prod.snd] <;> omega
  have forwardAt (part : PeriodicPieceCertificate) (forward : part.piece.drift = (1,1)) :
      site ∈ (part.phaseCells 0).map (PeriodicPiece.view part.piece.drift count) ↔
        sub site (distance,distance) ∈ (part.phaseCells 0).map (fun p => sub p (start+8,start+8)) := by
    simp only [List.mem_map]
    constructor
    · rintro ⟨origin,there,rfl⟩
      exact ⟨origin,there,(image part origin forward).symm⟩
    · rintro ⟨origin,there,equal⟩
      refine ⟨origin,there,?_⟩
      have same := (image part origin forward).trans equal
      apply Prod.ext
      · have x := congrArg Prod.fst same; simp only [sub,Prod.fst] at x; omega
      · have y := congrArg Prod.snd same; simp only [sub,Prod.snd] at y; omega
  change (∃ part ∈ (certificate high input).pieces, _) ↔
    (∃ part ∈ oldPieces high input, _) ∨ (∃ part ∈ (certificate high input).pieces,
      sub site (distance,distance) ∈ if part.piece.drift == (1,1) then
        (part.phaseCells 0).map (fun p => sub p (start+8,start+8)) else [])
  constructor
  · rintro ⟨part,listed,active⟩
    by_cases forward : part.piece.drift = (1,1)
    · exact Or.inr ⟨part,listed,by simpa [forward] using (forwardAt part forward).mp active⟩
    · exact Or.inl ⟨part,List.mem_filter.mpr ⟨listed,by simp [forward]⟩,active⟩
  · rintro (⟨part,listed,active⟩ | ⟨part,listed,active⟩)
    · exact ⟨part,(List.mem_filter.mp listed).1,active⟩
    · by_cases forward : part.piece.drift = (1,1)
      · exact ⟨part,listed,(forwardAt part forward).mpr (by simpa [forward] using active)⟩
      · simp [forward] at active

private def carrier : Fin 3 → List Point
  | 0 => []
  | 1 => bypassAtCut
  | _ => mainAtCut

private theorem incoming_kind (high : Bool) (input : Fin 8) : localTail high input = carrier (kind input) := by
  have checked : ∀ (high : Bool) (input : Fin 8), localTail high input = carrier (kind input) := by decide +kernel
  exact checked high input

private def contact (carrierKind : Fin 3) (enabled : Bool) : List Point :=
  carrier carrierKind ++ (if enabled then receiverAtCut else [])

private theorem handoff (high : Bool) (input : Fin 8) (distance : Nat) (enabled : Bool) (far : 64 ≤ distance) :
    evolve (PlanarRaster.rasterRule high) (cutTime distance)
        (configOr (finitePattern (indexedSeed input)) (incomingReceiver distance enabled)) =
      configOr (leftAt high input distance) (shift ((distance : Int),distance) (finitePattern (contact (kind input) enabled))) := by
  rw [evolve_configOr_until (quiet high) _ _ _ (fun tick early a b A B near => by
    have left : a.1 ≤ distance := by
      by_cases beyond : (distance : Int) < a.1
      · have dead := throughCut_right high input distance far tick (by omega) a beyond
        exact Bool.noConfusion (dead.symm.trans A)
      · omega
    have right := receiver_ahead high distance enabled tick far (by omega) b B
    omega),source_handoff high input distance far,receiver_handoff high distance enabled far,incoming_kind]
  funext site
  apply Bool.eq_iff_iff.mpr
  simp only [configOr,Bool.or_eq_true_iff,shift,contact,finitePattern,List.contains_iff_mem,List.mem_append,or_assoc]

private def rightLimit (stream : Fin 3) : Int := if stream = 0 then -5 else -8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 60000000 in
private theorem replay_contact (high : Bool) (stream : Fin 3) (enabled : Bool) :
    relayRaster.checksEvolution high 48 (contact stream enabled) (collisionResult stream enabled).piece.cells = true ∧
    (collisionResult stream enabled).checked relayRaster high 4 = true ∧
    relayRaster.checksContained high 48 (contact stream enabled) (fun p => decide (rightLimit stream ≤ p.1)) = true := by
  have all : ∀ (high : Bool) (stream : Fin 3) (enabled : Bool),
      relayRaster.checksEvolution high 48 (contact stream enabled) (collisionResult stream enabled).piece.cells = true ∧
      (collisionResult stream enabled).checked relayRaster high 4 = true ∧
      relayRaster.checksContained high 48 (contact stream enabled) (fun p => decide (rightLimit stream ≤ p.1)) = true := by decide +kernel
  exact all high stream enabled

private theorem result_bounds (stream : Fin 3) (enabled : Bool) :
    -1 ≤ (collisionResult stream enabled).piece.drift.1 ∧
    ∀ phase : Fin 4, ((collisionResult stream enabled).phaseCells phase).all
      (fun p => decide (rightLimit stream ≤ p.1)) = true := by
  have all : ∀ (stream : Fin 3) (enabled : Bool),
      -1 ≤ (collisionResult stream enabled).piece.drift.1 ∧
      ∀ phase : Fin 4, ((collisionResult stream enabled).phaseCells phase).all
        (fun p => decide (rightLimit stream ≤ p.1)) = true := by decide +kernel
  exact all stream enabled

private theorem after_contact (high : Bool) (stream : Fin 3) (enabled : Bool) (cycle phase : Nat) (inside : phase < 4) :
    evolve (PlanarRaster.rasterRule high) (48+(4*cycle+phase)) (finitePattern (contact stream enabled)) =
      shift (PeriodicPiece.displacement (collisionResult stream enabled).piece.drift cycle)
        (finitePattern ((collisionResult stream enabled).phaseCells phase)) := by
  rw [evolve_add,PlanarRaster.checksEvolution_sound (replay_contact high stream enabled).1]
  exact piece_at (replay_contact high stream enabled).2.1 cycle phase inside

private theorem right_bound (high : Bool) (stream : Fin 3) (enabled : Bool) (time cycle phase : Nat)
    (inside : phase < 4) (early : time < 48+4*cycle+phase) (site : Point)
    (alive : evolve (PlanarRaster.rasterRule high) time (finitePattern (contact stream enabled)) site = true) :
    rightLimit stream ≤ site.1 ∨ rightLimit stream-(cycle : Int)+(if phase = 0 then 1 else 0) ≤ site.1 := by
  by_cases transient : time < 48
  · have bound : rightLimit stream ≤ site.1 := of_decide_eq_true
        (PlanarRaster.checksContained_sound (replay_contact high stream enabled).2.2 time (by omega) site alive)
    exact Or.inl bound
  · let lap := (time-48)/4
    let current : Fin 4 := ⟨(time-48)%4,by omega⟩
    have duration : time = 48+(4*lap+(current : Nat)) := by dsimp [lap,current]; omega
    rw [duration,after_contact high stream enabled lap current current.isLt] at alive
    have member : sub site (PeriodicPiece.displacement (collisionResult stream enabled).piece.drift lap) ∈
        (collisionResult stream enabled).phaseCells current := List.contains_iff_mem.mp alive
    have limits := result_bounds stream enabled
    have low := of_decide_eq_true (List.all_eq_true.mp (limits.2 current) _ member)
    have arithmetic := Int.mul_le_mul_of_nonneg_left limits.1 (by omega : 0 ≤ (lap : Int))
    simp only [PeriodicPiece.displacement,sub,Prod.fst,Int.mul_neg,Int.mul_one] at low arithmetic
    have timing : 4*lap ≤ time-48 := by dsimp [lap]; omega
    apply Or.inr
    by_cases zero : phase = 0 <;> simp only [zero,if_true,if_false] <;> omega

/-- The relative center of the three-by-three window for each glider phase. -/
def center (phase : Fin 4) : Point :=
  if phase = 0 then (-6,-5) else if phase = 3 then (-7,-6) else (-7,-5)

def returnPhase (phase : Fin 4) : List Point := (collisionResult 2 true).phaseCells phase

def returnShape : List Point := returnPhase 0

/-- The phase-specific cut moves back toward the source each period. -/
def phaseCenter (distance cycle : Nat) (phase : Fin 4) : Point :=
  add (((distance : Int)-cycle),((distance : Int)-cycle)) (center phase)

def returnCenter (distance cycle : Nat) : Point := phaseCenter distance cycle 0

theorem returnPhase_fits (phase : Fin 4) : ∀ p ∈ returnPhase phase, within 1 (center phase) p := by
  have checked : ∀ phase : Fin 4, (returnPhase phase).all (fun p => decide (within 1 (center phase) p)) = true := by
    decide +kernel
  exact fun p member => of_decide_eq_true (List.all_eq_true.mp (checked phase) p member)

private theorem port_pattern (stream : Fin 3) (enabled : Bool) (cycle : Nat) (phase : Fin 4) (point : Point)
    (near : within 1 (center phase) point) :
    shift (PeriodicPiece.displacement (collisionResult stream enabled).piece.drift cycle)
        (finitePattern ((collisionResult stream enabled).phaseCells phase))
        (add (PeriodicPiece.displacement (-1,-1) cycle) point) =
      ((stream == 2 && enabled) && finitePattern (returnPhase phase) point) := by
  have sameDrift (eq : (collisionResult stream enabled).piece.drift = (-1,-1)) :
      sub (add (PeriodicPiece.displacement (-1,-1) cycle) point)
        (PeriodicPiece.displacement (collisionResult stream enabled).piece.drift cycle) = point := by
    rw [eq]
    apply Prod.ext <;> simp [add,sub] <;> omega
  have bound : (center phase).1 ≤ -6 := by
    unfold center
    split
    · decide
    · split <;> decide
  have movingAway (part : PeriodicPieceCertificate) (drift : part.piece.drift = (1,1))
      (starts : ∀ ph : Fin 4, (part.phaseCells ph).all (fun p => decide (4 ≤ p.1)) = true) :
      shift (PeriodicPiece.displacement part.piece.drift cycle) (finitePattern (part.phaseCells phase))
        (add (PeriodicPiece.displacement (-1,-1) cycle) point) = false := by
    apply Bool.eq_false_iff.mpr
    intro live
    have member : sub (add (PeriodicPiece.displacement (-1,-1) cycle) point)
        (PeriodicPiece.displacement part.piece.drift cycle) ∈ part.phaseCells phase := List.contains_iff_mem.mp live
    have offset := of_decide_eq_true (List.all_eq_true.mp (starts phase) _ member)
    simp only [drift,PeriodicPiece.displacement,add,sub,Prod.fst,Int.mul_neg,Int.mul_one] at offset
    omega
  rcases stream with ⟨stream,bound⟩
  have cases : stream = 0 ∨ stream = 1 ∨ stream = 2 := by omega
  rcases cases with rfl | rfl | rfl <;> cases enabled
  · change shift _ (finitePattern ((collisionResult 0 false).phaseCells phase)) _ = false
    have none : ∀ ph : Fin 4, (collisionResult 0 false).phaseCells ph = [] := by decide +kernel
    rw [none phase]
    rfl
  · rw [shift,sameDrift rfl]
    change finitePattern ((collisionResult 0 true).phaseCells phase) point = false
    apply Bool.eq_false_iff.mpr
    intro live
    have checked : ∀ ph : Fin 4, ((collisionResult 0 true).phaseCells ph).all
        (fun p => decide ((center ph).1+1 < p.1)) = true := by decide +kernel
    have beyond := of_decide_eq_true (List.all_eq_true.mp (checked phase) _ (List.contains_iff_mem.mp live))
    omega
  · exact movingAway (collisionResult 1 false) rfl (by decide +kernel)
  · change shift _ (finitePattern ((collisionResult 1 true).phaseCells phase)) _ = false
    have none : ∀ ph : Fin 4, (collisionResult 1 true).phaseCells ph = [] := by decide +kernel
    rw [none phase]
    rfl
  · exact movingAway (collisionResult 2 false) rfl (by decide +kernel)
  · rw [shift,sameDrift rfl]
    rfl

private theorem kind_flag (input : Fin 8) : (kind input == 2) = flag input := by
  have all : ∀ n : Fin 8, (kind n == 2) = flag n := by decide +kernel
  exact all input

private theorem indexed_return (high : Bool) (input : Fin 8) (enabled : Bool) (distance cycle : Nat) (phase : Fin 4)
    (far : 64 ≤ distance) (beforeSource : 4*cycle+(phase : Nat) ≤ 4*(distance-10)) :
    agreeWithin 1 (phaseCenter distance cycle phase)
      (evolve (PlanarRaster.rasterRule high) (25+4*distance+4*cycle+phase)
        (configOr (finitePattern (indexedSeed input)) (incomingReceiver distance enabled)))
      (fun p => (flag input && enabled) &&
        shift (((distance : Int)-cycle),((distance : Int)-cycle)) (finitePattern (returnPhase phase)) p) := by
  let r := PlanarRaster.rasterRule high
  let localField := finitePattern (contact (kind input) enabled)
  let origin : Point := (distance,distance)
  have time : 25+4*distance+4*cycle+(phase : Nat) = cutTime distance+(48+(4*cycle+phase)) := by unfold cutTime; omega
  have apart (tick : Nat) (early : tick < 48+(4*cycle+(phase : Nat))) :
      StencilSeparate (evolve r tick (leftAt high input distance))
        (evolve r tick (shift origin localField)) := by
    intro a b liveA liveB close
    have left := left_bound high input distance tick a liveA
    rw [evolve_shift] at liveB
    have right := right_bound high (kind input) enabled tick cycle phase phase.isLt (by omega) (sub b origin) liveB
    simp only [sub,origin,Prod.fst] at right
    by_cases nothing : kind input = 0 <;> by_cases first : (phase : Nat) = 0
    all_goals
      simp only [leftLimit,rightLimit,nothing,first,if_true,if_false] at left right
      omega
  rw [time,evolve_add,handoff high input distance enabled far]
  change agreeWithin _ _ (evolve r _ (configOr _ (shift origin localField))) _
  rw [evolve_configOr_until (quiet high) _ _ _ apart,evolve_shift,after_contact high (kind input) enabled cycle phase phase.isLt]
  intro point near
  have absent : evolve r (48+(4*cycle+(phase : Nat))) (leftAt high input distance) point = false := by
    apply Bool.eq_false_iff.mpr
    intro alive
    have left := left_bound high input distance _ point alive
    have bound : leftLimit (kind input) ≤ 2 := by unfold leftLimit; split <;> omega
    simp only [phaseCenter,add,Prod.fst,Prod.snd] at near
    unfold center at near
    split at near
    · rename_i zero
      have first : (phase : Nat) = 0 := congrArg Fin.val zero
      simp only [Prod.fst,Prod.snd] at near
      omega
    · rename_i notZero
      have positive : 0 < (phase : Nat) := by
        by_cases first : (phase : Nat) = 0
        · exact False.elim (notZero (Fin.ext first))
        · omega
      split at near <;> simp only [Prod.fst,Prod.snd] at near <;> omega
  change evolve (PlanarRaster.rasterRule high) _ _ point = false at absent
  simp only [configOr,absent,Bool.false_or,shift]
  let base := sub point (((distance : Int)-cycle),((distance : Int)-cycle))
  have close : within 1 (center phase) base := by
    simp only [base,phaseCenter,add,sub,Prod.fst,Prod.snd] at near ⊢
    omega
  have coordinate : sub point origin = add (PeriodicPiece.displacement (-1,-1) cycle) base := by
    apply Prod.ext <;> simp [origin,base,add,sub,PeriodicPiece.displacement] <;> omega
  have observed := port_pattern (kind input) enabled cycle phase base close
  rw [kind_flag] at observed
  rw [coordinate]
  exact observed

/-- An arbitrarily remote relay sends back a complete AND carrier.
    The bounds cover every generation through the first debris-free part
    of the return journey. -/
theorem returnWindowAt (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (distance cycle : Nat) (phase : Fin 4) (enabled a b c : Bool) (far : 64 ≤ distance)
    (beforeSource : 4*cycle+(phase : Nat) ≤ 4*(distance-10)) :
    agreeWithin 1 (phaseCenter distance cycle phase) (evolve rule (25+4*distance+4*cycle+phase) (initial distance enabled a b c))
      (fun p => (a && b && c && enabled) &&
        shift (((distance : Int)-cycle),((distance : Int)-cycle)) (finitePattern (returnPhase phase)) p) := by
  have lifeAnswer := indexed_return false (inputIndex a b c) enabled distance cycle phase far beforeSource
  have highAnswer := indexed_return true (inputIndex a b c) enabled distance cycle phase far beforeSource
  rw [inputIndex_seed,inputIndex_flag] at lifeAnswer highAnswer
  rcases supported with rfl | rfl
  · exact lifeAnswer
  · exact highAnswer

theorem returnWindow (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (distance cycle : Nat) (enabled a b c : Bool) (far : 64 ≤ distance) (beforeSource : cycle+10 ≤ distance) :
    agreeWithin 1 (returnCenter distance cycle) (evolve rule (25+4*distance+4*cycle) (initial distance enabled a b c))
      (fun p => (a && b && c && enabled) &&
        shift (((distance : Int)-cycle),((distance : Int)-cycle)) (finitePattern returnShape) p) :=
  returnWindowAt rule supported distance cycle 0 enabled a b c far (by change 4*cycle+0 ≤ _; omega)

def returnMarker (distance cycle : Nat) : Point :=
  add (((distance : Int)-cycle),((distance : Int)-cycle)) (-5,-5)

theorem returnMarker_and (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (distance cycle : Nat) (enabled a b c : Bool) (far : 64 ≤ distance) (beforeSource : cycle+10 ≤ distance) :
    evolve rule (25+4*distance+4*cycle) (initial distance enabled a b c) (returnMarker distance cycle) =
      (a && b && c && enabled) := by
  have near : within 1 (returnCenter distance cycle) (returnMarker distance cycle) := by
    simp [returnCenter,phaseCenter,returnMarker,center,add,within]
    omega
  have sampled := returnWindow rule supported distance cycle enabled a b c far beforeSource _ near
  have base : sub (returnMarker distance cycle) (((distance : Int)-cycle),((distance : Int)-cycle)) = (-5,-5) := by
    apply Prod.ext <;> simp [returnMarker,add,sub] <;> omega
  have live : finitePattern returnShape (-5,-5) = true := by decide +kernel
  simpa only [shift,base,live,Bool.and_true] using sampled

theorem returnMarker_requires_four (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (distance cycle : Nat) (far : 64 ≤ distance) (beforeSource : cycle+10 ≤ distance) :
    ¬ SlotDegree (Index := Fin 4) 3 (fun input : Fin 4 → Bool =>
      evolve rule (25+4*distance+4*cycle) (initial distance (input 3) (input 0) (input 1) (input 2))
        (returnMarker distance cycle)) := by
  have truth : (fun input : Fin 4 → Bool =>
      evolve rule (25+4*distance+4*cycle) (initial distance (input 3) (input 0) (input 1) (input 2))
        (returnMarker distance cycle)) = (fun input => ([0,1,2,3] : List (Fin 4)).all input) := by
    funext input
    rw [returnMarker_and rule supported _ _ _ _ _ _ far beforeSource]
    simp [Bool.and_assoc]
  rw [truth]
  exact slotDegree_all_lower [0,1,2,3] (by decide) 3 (by decide)

private def approachRaster : PlanarRaster := ⟨(-10,-10),9,10⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 60000000 in
private theorem approach_checked : ∀ high, approachRaster.checksEvolution high 10 mainAtCut bypassAtCut = true := by
  decide +kernel

/-- The ordinary bypass reaches the same incoming glider phase ten ticks sooner. -/
theorem bypass_leads_by_ten (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    evolve rule 10 (finitePattern mainAtCut) = finitePattern bypassAtCut := by
  have answer (high : Bool) : evolve (PlanarRaster.rasterRule high) 10 (finitePattern mainAtCut) = finitePattern bypassAtCut :=
    PlanarRaster.checksEvolution_sound (box := approachRaster) (sixBirth := high) (time := 10)
      (input := mainAtCut) (output := bypassAtCut) (approach_checked high)
  rcases supported with rfl | rfl
  · exact answer false
  · exact answer true

private theorem debris_handoff (high : Bool) (distance : Nat) (far : 64 ≤ distance) :
    evolve (PlanarRaster.rasterRule high) (cutTime distance) (initial distance false false true false) =
      leftAt high 2 distance := by
  change evolve _ _ (configOr (finitePattern (indexedSeed 2)) (incomingReceiver distance false)) = _
  rw [handoff high 2 distance false far]
  funext site
  change (leftAt high 2 distance site || (false : Bool)) = leftAt high 2 distance site
  simp

private theorem debris_late (high : Bool) (distance cycle : Nat) (next : Bool) (far : 64 ≤ distance) :
    evolve (PlanarRaster.rasterRule high) (25+4*distance+4*cycle+next.toNat)
      (initial distance false false true false) (2,5) = true := by
  let elapsed := 48+4*cycle+next.toNat
  have total : 25+4*distance+4*cycle+next.toNat = cutTime distance+elapsed := by unfold cutTime elapsed; omega
  rw [total,evolve_add,debris_handoff high distance far,left_evolve]
  have phase : elapsed%4 = next.toNat := by cases next <;> dsimp [elapsed] <;> omega
  rw [phase]
  have residue (flag tick : Bool) (count : Nat) : (oldPieces flag 2).flatMap (fun part => (part.phaseCells tick.toNat).map
      (PeriodicPiece.view part.piece.drift count)) = [(-1,5),(0,4),(0,6),(1,4),(1,7),(2,5),(2,6)] := by
    cases flag <;> cases tick <;>
      change [PeriodicPiece.view (0,0) _ (-1,5),PeriodicPiece.view (0,0) _ (0,4),
        PeriodicPiece.view (0,0) _ (0,6),PeriodicPiece.view (0,0) _ (1,4),PeriodicPiece.view (0,0) _ (1,7),
        PeriodicPiece.view (0,0) _ (2,5),PeriodicPiece.view (0,0) _ (2,6)] = _ <;>
      simp [PeriodicPiece.view,PeriodicPiece.displacement,add]
  rw [residue]
  decide

/-- The very next generation after the uniform interval intersects the source debris. -/
theorem firstTickAfterWindow_fails (rule : Rule) (supported : rule = life ∨ rule = highLife) (distance : Nat)
    (far : 64 ≤ distance) :
    within 1 (phaseCenter distance (distance-10) 1) (2,5) ∧
      evolve rule (25+4*distance+4*(distance-10)+1) (initial distance false false true false) (2,5) = true := by
  constructor
  · have point : phaseCenter distance (distance-10) 1 = (3,5) := by
      have offset : (distance : Int)-↑(distance-10) = 10 := by omega
      rw [phaseCenter,offset]
      decide +kernel
    rw [point]
    decide
  · rcases supported with rfl | rfl
    · exact debris_late false distance (distance-10) true far
    · exact debris_late true distance (distance-10) true far

/-- One sample beyond the uniform guarantee, the window reaches a live
    cell of the source debris on the branch with only the second input. -/
theorem nextWindow_fails (rule : Rule) (supported : rule = life ∨ rule = highLife) (distance : Nat) (far : 64 ≤ distance) :
    within 1 (returnCenter distance (distance-9)) (2,5) ∧
      evolve rule (25+4*distance+4*(distance-9)) (initial distance false false true false) (2,5) = true := by
  constructor
  · simp [returnCenter,phaseCenter,center,add,within]
    omega
  · rcases supported with rfl | rfl
    · exact debris_late false distance (distance-9) false far
    · exact debris_late true distance (distance-9) false far

end CVLab.GuardedGliderOutput.ReturnRelay
